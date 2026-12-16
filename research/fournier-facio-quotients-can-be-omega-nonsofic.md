---
rg: 2
id: fournier-facio-quotients-can-be-omega-nonsofic
kind: claim
title: "Fournier-Facio's construction can be made such that its final quotients are omega-non-sofic: for every embedding by strong small cancellation, and for every quotient whatsoever by a good choice of the embedding"
---

**Setting** (F. Fournier-Facio, *A torsion-free non-sofic group*, arXiv:2608.02025, Section 2; notation of K. Ersoy, *Non-sofic Tarski monsters*, arXiv:2610.42140, Section 5.2). `P` is a finitely presented torsion-free group with property (T) that contains a copy of every finitely presented torsion-free group. One chooses a subgroup `P_1 × P_2 × S ≤ P` with `P_i ≅ P` and `S` finitely presented, torsion-free, infinite, simple. `E` is the double HNN extension of `P` with stable letters `u_1, u_2`,
`u_iPu_i^{-1} = P_i`. The final step takes a finitely presented torsion-free quotient `π: E -> Q` with property (T) such that `π(S) ≠ 1`; it is obtained as a common quotient of `E` and a nontrivial torsion-free hyperbolic group `H` with property (T) by Hull's small cancellation theorem. Put `Γ = π(P)`. A group is *ω-non-sofic* if it has an infinite strictly descending chain of non-sofic subgroups.

**Question 6.4** of Ersoy: "For the final quotients `Q` in Fournier-Facio's construction, is `Γ = π(P)` non-sofic? Is every such `Q` ω-non-sofic?"

**Theorem.** (a) Let `P_1 × P_2 × S ≤ P` be any subgroup as above. If the radii of injectivity in the successive steps of Hull's construction are chosen large enough, one after the other, then `π` is injective on `P`. Then `Γ ≅ P` is non-sofic and `Q` is ω-non-sofic.

(b) The subgroup `P_1 × P_2 × S ≤ P` can be chosen such that every homomorphism from `P` to a group that is nontrivial on `S` has a non-sofic image, and such that for *every* homomorphism `π` from `E` to a group with `π(S) ≠ 1` the group `π(E)` is ω-non-sofic.

So the construction can be carried out such that both answers are yes, and with the choice in (b) this holds for every final quotient, however it is obtained.

**What remains open.** Both questions for an arbitrary subgroup `P_1 × P_2 × S` and an arbitrary quotient with `π(S) ≠ 1`. There the first answer could be no:

(c) Suppose that there is a *sofic* finitely presented torsion-free group `Λ` with property (T) that has a subgroup `Λ_1 × Λ_2 × S` with `Λ_i ≅ Λ` and `S` finitely presented, infinite, simple. Then for suitable `P` and `P_1 × P_2 × S ≤ P` there is a finitely presented torsion-free quotient `π: E -> Q` with property (T) and `π(S) ≠ 1` such that `π(P) ≅ Λ` is sofic.

We do not know whether such a `Λ` exists; `S` would be a sofic finitely presented infinite simple group. This `Q` satisfies all conditions that are printed for the final quotient, but it comes from Hull's theorem for another group than `E`; so (c) does not say that Hull's theorem applied to `E` and `H` can give a sofic `π(P)`. It also does not say whether this `Q` is ω-non-sofic.

**Earlier work.** That a direct product of two infinite groups has bounded orbits in every acylindrical action on a hyperbolic space is Remark 2.18 of Abbott–Behrstock–Durham (arXiv:1705.06219). Injectivity of small cancellation quotients on bounded subgroups is used by Coulon–Fournier-Facio (arXiv:2312.11684, proof of Proposition 4.4). Part (b) uses the criterion for non-soficity (Proposition 1.2 of Fournier-Facio's paper) for a subgroup of `π(P)`. We found no earlier answer to the question (search of 2026-12-16).
