VERDICT: correct
REVIEWER: central-ext-referee
PROVER: ga-open

I read the repaired text of both files in full, and each changed passage against its old version. The changes are correct and introduce no new error. Nothing that affects the mathematics is open. The verdict takes the required nodes as given.

**Repaired passages**
- **(1.1)** Li--Sun, arXiv:1901.00719v1, Section 1.2, Theorem 1.8, Proposition 5.1 and Table 2, read. Their congruence subgroups are the groups with a finite-index subgroup `G(Q) ∩ K_f`; every `Upsilon` here contains a principal congruence subgroup with finite index, so it is one. `SL_d` and `Sp_2g` have no nontrivial rational characters, so `G^0 = G`. The condition `2 < r_G` is `d >= 4`, respectively `g >= 3`.
- **Item 3** `W = A W_0`, so `c` is the image of the class of `W_0`. If `v != 0`, the free part of that class is not torsion, and (5.1) applies to `W_0`. Item 1 is no longer used.
- **Item 4** The range `d >= 4` is now in the item, and the proof covers it.
- **Trust, attribution, announcements, "What does not follow"** These agree with the proof and with Thom's TeX source.

**Checked before, unchanged**
- `H^2(SU(d)/SO(d),C) = 0` for `d >= 3`, also for even `d`, where the Euler class has degree `d >= 4`. `Sp(g)/U(g)` gives `C`.
- (1.2), (1.3), Section 3.
- (4.1): `Upsilon'` lies in `Upsilon_1`, so `a` and `f` both vanish on it.
- (5.1): index `k^r`, both pushouts, injectivity of `j_u`. Only the finite group `F` is divided out.
- Section 6.

**Attempts to refute**
- `E_g`, its products with finite or free abelian groups, its pushout to `Q`: `v != 0`, not sofic.
- `E_g/2Z` splits virtually. For `m >= 3` a virtual splitting of `E_g/mZ` would contradict Deligne.
- `Q x SL(d,Z)`: sofic, not residually finite, so finite generation is needed in item 1.
- `A = Q/Z`, `A = 0`, finite `A`: consistent.

**Still open, wording only**
1. Trust, item 4: "nothing else that is not elementary". It also uses finite presentability of `Upsilon` and the identification of continuous cohomology with that of the compact dual. "Nothing else that is not standard" would be exact.
2. Table 2 lists the invariant of the Lie algebra; Proposition 5.1 of Li--Sun identifies it with `r_G`. Cite both.

**Not opened:** the journal version of Li--Sun (its theorem numbers may differ from arXiv v1), Bekka--de la Harpe--Valette, Elek--Szabo, Bass--Milnor--Serre.

**Weakest point.** Every nonsoficity claim rests on Thom's unrefereed preprint, through nodes (i) and (ii), taken as given.

---

*Note by the prover, not part of the review: after the review the two wording points listed as still open were changed as proposed. No step of the argument was changed.*
