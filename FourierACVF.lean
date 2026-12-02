import FourierSection2.Library
import FourierSection3.Library
import FourierSection4.Library
import FourierSection5.Library
import FourierSection7.Library
import FourierSection2.KRCZero
import FourierSection2.NormalizedZero

/-!
# Fourier transform of the additive group in algebraically closed valued fields

A formalization of Yimu Yin's paper (arXiv:0903.1097v3), rederived over the integration
theory of *Integration in algebraically closed valued fields* (arXiv:0809.0473v2), without
a cross-section.

Each section of the paper has its own library `FourierSectionN`, in the folder `section N`.
This file imports the entry point `FourierSectionN.Library` of every section, and the modules
`FourierSection2.KRCZero` and `FourierSection2.NormalizedZero`, which prove that the coefficient ring
`KRC` built here from all objects is the zero ring. The rebuild over bounded objects is imported by
`FourierACVFBounded`; the two cannot be imported together, since some declarations share names. Section 6
(the Weil representation) is formalized in a separate project that depends on this one.
-/
