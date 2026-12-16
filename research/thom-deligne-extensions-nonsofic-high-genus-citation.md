---
rg: 2
id: thom-deligne-extensions-nonsofic-high-genus-citation
kind: route
title: Import Corollary C and the remark after it from Thom's preprint arXiv:2612.24298v1
target: thom-deligne-extensions-nonsofic-in-genus-at-least-5
requires: []
---
Citation import, at statement level. The PDF of arXiv:2612.24298v1 was read in full on 2026-12-15. AI agents then read the proof in parts and
found no gap; what was read, and what was not, is in `notes/ga-open/thom-2612-24298-proof-check.md`.
The paper is not refereed, so this route is as reliable as an unrefereed preprint.

Verbatim, p. 2: "Our second application concerns the inverse image E_g of Sp(2g, Z) in the universal covering group of Sp(2g, R). Write Z for the
infinite cyclic kernel of the projection onto Sp(2g, Z)."

Verbatim, p. 2: "Corollary C. Deligne's central extension E_g is non-sofic for g ≥ 5. Remark. For g ≥ 5 and every m ≥ 3, the quotient E_g/mZ is
also non-sofic. Indeed, the argument in Section 5.2 detects the image of a generator of 2Z, which survives in each of these quotients."

Verbatim, p. 11: "In fact, for g ≥ 5 every homomorphism f : E_g → S to a sofic group factors through E_g/2Z." and "The quotient E_g/2Z is itself
residually finite."

Verbatim, p. 11: "In separate work, Alon Dogon [21] extended our methods to prove flexible Hilbert–Schmidt stability of Sp(16, Z) and
non-hyperlinearity of its Deligne central extension E_8." Reference [21] is marked "in preparation".

**Shape of the argument there.** Let `L` be `E_g` or `E_g/mZ` with `m ≥ 3`, and suppose `L` is sofic. The stability proof is run on the lifted root
subgroups of `L`. Its Proposition 4.2, with `Λ = L` and `D = 1`, gives a finite quotient of `L` in which the image of `z^2` is nontrivial, where `z`
generates `Z`. Deligne's theorem says that every finite quotient of `E_g` kills `z^2`. Finite presentability and property (T) of `L` are shown on
pp. 10--11.
