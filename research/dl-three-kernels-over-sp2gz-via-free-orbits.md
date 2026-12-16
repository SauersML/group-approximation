---
rg: 2
id: dl-three-kernels-over-sp2gz-via-free-orbits
kind: route
title: Apply the embedding of abelian extensions to Deligne's central extensions
target: dl-three-kernels-over-sp2gz-contain-deligne
requires:
  - abelian-extensions-embed-with-fg-solvable-kernel
  - thom-deligne-extensions-nonsofic-in-genus-at-least-5
---
**Item 1.** `Sp(2g,Z)` is a finitely generated subgroup of `GL_(2g)(Z)`, and `E_(g,m)` is a countable group with a cyclic central subgroup and quotient `Sp(2g,Z)`. So the first premise applies, in the case of integer matrices: `E_(g,m)` embeds in `N x| Sp(2g,Z)` for a finitely generated center-by-metabelian group `N`, and `N x| Sp(2g,Z)` is finitely generated.

**A remark on residual finiteness.** Let `N` be a finitely generated solvable group of derived length at most 2 on which `Sp(2g,Z)` acts. By a theorem of P. Hall `N` is residually finite. As `Sp(2g,Z)` is residually finite too, so is `N x| Sp(2g,Z)`, by a theorem of Mal'cev on split extensions with finitely generated residually finite kernel.
So all subgroups of `N x| Sp(2g,Z)` are residually finite, hence hyperlinear.

**Item 2.** By a theorem of Deligne (*Extensions centrales non residuellement finies de groupes arithmetiques*, C. R. Acad. Sci. Paris 287 (1978), A203--A208), for `g >= 2` every subgroup of finite index in `E_g` contains `2Z`. If `m = 0` or `m >= 3`, then `2Z` is not contained in `mZ`, so `E_(g,m)` is not residually finite. Let `N` and the action be
as in item 1. By the remark the derived length of `N` is not at most 2, so it is 3. If moreover `g >= 5`, then `E_(g,m)` is not sofic by the second premise. Subgroups of sofic groups are sofic, so `N x| Sp(2g,Z)` is not sofic.

**Item 3.** Suppose `E_(g,m)` is not hyperlinear, and take `N` as in item 1. Then `N x| Sp(2g,Z)` is not hyperlinear, because hyperlinearity passes to subgroups. By the remark the derived length of `N` is not at most 2, so it is 3. The quotient `Sp(2g,Z)` is residually finite, hence hyperlinear. So this is a split extension with
finitely generated solvable kernel of derived length 3 and residually finite quotient that does not preserve hyperlinearity. The second sentence of item 3 is the contrapositive of the first. QED
