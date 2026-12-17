---
rg: 2
id: torsion-free-kazhdan-mf-nonsofic-group-proof
kind: route
title: "Take the fading-twist models for MF, Thom's Corollary C for nonsoficity, and pass to the level-3 subgroup to lose the torsion"
target: torsion-free-kazhdan-mf-nonsofic-group
requires:
  - deligne-universal-cover-lattice-is-mf
  - thom-deligne-extensions-nonsofic-in-genus-at-least-5
  - deligne-universal-cover-lattice-is-non-rf-kazhdan
  - elek-szabo-sofic-permanence
---

Let `g >= 5`, let `p: E_g -> Sp(2g,Z)` be the projection, with infinite cyclic central kernel `<z>`, and `C(3)` the kernel of `Sp(2g,Z) -> Sp(2g,Z/3)`. So `E_g(3) = p^-1(C(3))` is a normal subgroup of finite index in `E_g`.

**1. MF.** `E_g` is MF by `deligne-universal-cover-lattice-is-mf`, for every `g >= 1`. Subgroups of MF groups are MF: restrict the models.

**2. Not sofic.** `E_g` is not sofic by Corollary C of Thom's preprint, for `g >= 5` (`thom-deligne-extensions-nonsofic-in-genus-at-least-5`, item 1). If `E_g(3)` were sofic, then `E_g` would be an extension of a sofic normal subgroup by a finite, hence amenable, quotient, and so sofic (Elek-Szabo, `elek-szabo-sofic-permanence`). So `E_g(3)` isn't sofic.

**3. Property (T) and finite presentation.** `E_g` has property (T) (`deligne-universal-cover-lattice-is-non-rf-kazhdan`). It is an extension of the finitely presented group `Sp(2g,Z)` by an infinite cyclic group, so it is finitely presented. Both properties pass to subgroups of finite index.

**4. No torsion.** `C(3)` is torsion-free (Minkowski: the kernel of `GL(n,Z) -> GL(n,Z/m)` is torsion-free for `m >= 3`). Let `x` in `E_g(3)` have finite order. Then `p(x)` has finite order in `C(3)`, so `p(x) = 1`, so `x` is a power of `z`. As `z` has infinite order, `x = 1`. QED
