import FourierACVFBounded

/-!
# Axiom audit of the bounded rebuild

Checks that every theorem and definition declared in the libraries `FourierSection2`–
`FourierSection6` imported by `FourierACVFBounded` depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
A `sorry` would show up as the axiom `sorryAx`. The file fails to elaborate if some declaration
uses another axiom.

Run it with `lake env lean verification/AxiomAuditBounded.lean` after `lake build`. It covers the
modules imported by `FourierACVFBounded`; `AxiomAudit.lean` covers those imported by `FourierACVF`.
-/

open Lean Elab Command

elab "#audit_fourier_acvf" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let libraries : List Name :=
    [`FourierSection2, `FourierSection3, `FourierSection4, `FourierSection5, `FourierSection6]
  let mut total : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      if libraries.any (fun l => l.isPrefixOf modName) && !n.isInternal then
        if ci.isTheorem || ci.isDef then
          total := total + 1
          let axs ← liftCoreM (Lean.collectAxioms n)
          let extra := axs.filter (fun a => !allowed.contains a)
          if extra.size > 0 then bad := bad.push (n, extra)
    | none => pure ()
  if bad.size > 0 then
    throwError m!"{bad.size} of {total} declarations depend on other axioms: {bad.toList}"
  logInfo m!"checked {total} declarations of FourierSection2–6; all depend only on \
    propext, Classical.choice and Quot.sound"

#audit_fourier_acvf
