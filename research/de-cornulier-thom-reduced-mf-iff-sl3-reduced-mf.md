---
rg: 2
id: de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf
kind: claim
title: The reduced C-star algebra of the l-adic de Cornulier--Thom group is MF exactly when that of SL_3(Z[1/l]) is MF
distinct_from:
  deligne-twisted-reduced-mf-iff-group-mf-and-sp4-reduced-mf: that treats finite central extensions of Sp_4(Z), fibre by fibre; here the amenable radical is infinite and nilpotent and the reduction goes to the quotient by it.
  cornulier-non-hopfian-kazhdan-groups-are-mf: that is MF of the group (an embedding in a unitary group of a matrix corona); this is about its reduced C-star algebra.
---

**Notation.** Let `l` be a prime and `R = Z[1/l]`. `K_0(R)` is the group of block upper triangular `8 x 8` matrices over `R` with
diagonal blocks `1, B', B, 1`, where `B', B` lie in `SL_3(R)`. Put `z(t) = I + t E_18`, which is central, and
`K_l = K_0(R)/z(Z)`. For `l = 2` this is the dyadic de Cornulier--Thom group, which is hyperlinear and nonsofic.

**Statement.** The following are equivalent.

1. `C*_r(SL_3(Z[1/l]))` is MF.
2. `C*_r(K_l)` is MF.
3. `K_l` is reduced trace-MF in the sense of `trace-mf-lifts-through-amenable-normal-subgroups`.
4. `C*_r(K_l * Z)` is MF.

**What it means.** The group `K_l * Z` has trivial amenable radical, and for `l = 2` it is nonsofic. So the question whether some nonsofic group has
MF reduced algebra and finite amenable radical has a positive answer as soon as the reduced algebra of one residually finite
linear group, `SL_3(Z[1/2])`, is MF. For this example the necessary condition of `reduced-mf-kazhdan-subgroup-gate` (some infinite Kazhdan
subgroup has MF reduced algebra) is also sufficient, when it is asked for the subgroup `SL_3(Z[1/2])`.

Whether `C*_r(SL_3(Z[1/l]))` is MF is open for every `l`, as far as I know (searched 2026-12-15). It would imply that `C*_r(SL_3(Z))` is
MF, which Magee and de la Salle (https://arxiv.org/abs/2312.03220v2) record as unknown.
