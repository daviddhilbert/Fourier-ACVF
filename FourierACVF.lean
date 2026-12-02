import FourierSection2.KRCZero
import FourierSection2.NormalizedZero

/-!
# Fourier transform of the additive group in algebraically closed valued fields: the first version

A formalization of Yimu Yin's paper (arXiv:0903.1097v3), rederived over the integration
theory of *Integration in algebraically closed valued fields* (arXiv:0809.0473v2), without
a cross-section.

The first version built the coefficient ring `KRC` from the classes of all definable sets with volume
forms valued in `RV`. That ring is the zero ring: `FourierSection2.Setting.subsingleton_KRC`, and in the
normalized ring of integration-in-ACVF the volume of `𝒪` is `0`
(`FourierSection2.Setting.normalize_c0_eq_zero`). Only these two modules, with the Section 2 modules they
use, are kept from the first version. The formalization of the paper is the version over bounded objects,
imported by `FourierACVFBounded`; the two roots cannot be imported together, since some declarations share
names.
-/
