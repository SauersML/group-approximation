VERDICT: correct
REVIEWER: ga-cite-exist-ref-12
PROVER: ga-cite-exist

An AI agent wrote this review on 2026-12-15 and brought it in line with the revised text the same day (main at commit 6a4bc85129). The collapse theorem `brin-2v-tracial-collapse` was taken as given. I did not referee it.

**Is the collapse statement strong enough?** Yes. The claim page bounds the largest generator distance from the identity by a presentation constant times the largest relator error, on every unitary tuple. The note it points to states that the constant does not depend on the dimension. That is the inequality used here.

**Item 1.** The route now requires `brin-groups-nv-are-fp-and-simple`, which says that `nV` is finitely presented, infinite and simple for every `n >= 1`. The case `n = 2` is exactly item 1. That node has its own citation review on main.

**Item 2.** Each step was checked.
- A unitary in a tracial ultraproduct of matrix algebras lifts to a sequence of unitary matrices, by polar decomposition. The sizes may vary.
- A relator word in the lifts represents `f(w) = 1`. So its distance from `1` tends to `0` along the ultrafilter. There are finitely many relators, so the maximum tends to `0` too.
- The constant is the same for all sizes, so every generator tends to `1` and `f = 1`.
- `2V` is not trivial, so no such `f` is injective, and `2V` is not hyperlinear.

No property (T), torsion-freeness or internality theorem is used. Finite presentation is used, and it is part of a required claim.

**Settled.** An earlier text of the target page said that `2V` is not known here to have property (T), although main has the claim `brin-2v-has-kazhdan-t`. The page now says that this is a separate result of the repository and that nothing here uses it. That is right. A duplicate citation node was dropped in favour of the one on main.

**Open, minor, about the target page only.**
1. "No preprint of 2026" should be "no other preprint of 2026", because the collapse proof is itself an unpublished text of 2026.
2. Main now has `brin-2v-trivial-maps-to-matrix-ideal-quotients`, on homomorphisms from `2V` to the unitary group of a bounded matrix product modulo any proper star ideal. Null sequences along an ultrafilter in normalized Hilbert--Schmidt norm form such an ideal, so item 2 is a special case of it. The two nodes are not duplicates: this one adds finite presentation and simplicity and rests on another text. But `distinct_from` should name it.
3. The page of that new node says that a result of this weight needs three independent reviews, and that it has one. The target page here says ESTABLISHED and reports one review of the collapse theorem. The report is accurate. Whether the label fits that rule is for the editors.

**Weakest point.** The collapse theorem. Everything here is a short formal consequence of it.
