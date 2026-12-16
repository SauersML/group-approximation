VERDICT: correct
REVIEWER: ga-trees-ref-9
PROVER: ga-trees

Read by hand, every step of quad.md and quad-proof.md, with Steps 1 and 3 of the cited page and the picture.

**Step 1.** Both citations are used this way on p. 15 of MacManus and Mineh; I did not open the two sources themselves. (∗) holds: the isometry coarsely preserves the axis, keeps its two ends apart and moves a point near it (the centre) by a bounded amount, so it moves two far apart axis points by at most C, and acylindricity applies. In Lemma 1, h^j O contains Λ minus any given neighbourhood of h⁺ for large j, so b_j = b_k for some j < k, b commutes with h^l, and b fixes Λ∖{h⁺}, hence Λ. No countability is used.

**Step 2.** The p_i exist because finite unions of closed sets with empty interior have empty interior and Λ has no isolated points. FF⁻¹ is symmetric, so excluding bp_i for i < j is enough; i = j is the fixed point condition. M is chosen before n. The z_i are distinct and outside F.

**Step 3.** Recomputed (2), (3), (4) and the three cases of Lemma 2 from the definition. All margins hold with ℓ > 10(M + δ), M ≥ 1.

**Step 4.** A translate added at stage x meets the coset over x only in u, so a stage does not disturb itself. The set of good i depends on x only. For fixed (u, i) a conflicting v is u z_i⁻¹ k z_i with k one of Δ elements, so the degree is at most Δ although the relation changes with i: edges join equal colours only. Haxell's theorem is quoted correctly; Δ = 0 is covered by "at least one". Compactness works for any number of finite classes (Tychonoff), each finite subfamily being a finite graph.

**Step 5.** The cases are complete, also for c = c' with u ≠ u', for equal c̄ with i ≠ i', and for one F-part against one z_j-part. |x| > |x'| + 1 does give a strictly smaller floor, so stage x' is earlier.

**Counts.** m = 2 gives 7. Z x F_2 with F = {0,1,3}: Δ = 6, L = 13, 16 elements, exactly 2m² − m + 1. Free group, K = 1: Δ = 0, L = 2, m + 2. Statement 2 needs no enlargement of K, so |K| is the right number. m = 1 is trivial.

**Step 6.** Lemma 3 checked for m = 1, 2, 3, for 2 ≤ m < 2p, and at j = n² − 1. E⁻¹E ⊆ F⁻¹F uses that B is abelian. ν_t is left-invariant because A is normal; only a mean on A is used, and G need not be amenable. Left and right tiles have the same f_G by inversion.

**Machine test** (ref9/sim.py, one run): part of the construction in Z/31 ⋊ F_2 with F of 4 elements, 13 long words, M = 5, ℓ = 51. 45310 translates over 1586 cosets, 1316 of them partly covered beforehand: no overlap. This supports Steps 3 to 5 and proves nothing by itself.

**Weakest point.** Fact (A) and the reduction in Step 1 rest on the literature. The reduction can be made direct: a finite normal subgroup moves all points of an orbit by a bounded amount, so it acts trivially on Λ; so by (∗) the largest one is the kernel of the action on Λ.

**Wording only.** quad.md line 8: "sharp up to a constant" is true for the class, not for each group in it (statement 2 is linear). quad.md line 34: "twice as many colours" leaves out the one spare colour for the bad direction (L − 1 ≥ 2Δ).
