VERDICT: correct
REVIEWER: open-dynamics
PROVER: wiki-infinite

Reviewed: the proofs printed on `research/howson-for-z2-by-f-iff-no-unipotents.md` (Lemma A, Theorem 2, Theorem 1 with Lemma B), as they stood on 16 December 2026. The reader had no part in the work and read them line by line, by hand.

## The proof

**Lemma A.** Since `F` is free on `X`, reduced words in the stabilizer are the closed paths without backtracking in the orbit graph. Their union `D` is connected and carries the whole fundamental group. It has at most `|P|` vertices, and each starts at most `|X|` edges. Correct.

**Theorem 2.** With `v_i = A_i v_(i-1) + e_i` both identities were recomputed. The shrinking part uses `T_i A_i = A_i T_(i-1)`, the growing part uses `(A_m...A_(i+1))^(-1) A_m...A_(l+1) = (A_l...A_(i+1))^(-1)`. Both sums are geometric, so all points stay in a ball whose radius is linear in `|v|`. The projections may depend on the word; only `K` and `q` have to be the same for all words. Correct.

**Preparation: torsion, and `F` not free.** A matrix in `GL(2,Z)` that is 1 modulo 3 has determinant 1, and such matrices form a torsion-free group (Minkowski). A torsion-free subgroup of `SL(2,Z)` acts freely on the tree of the amalgam `Z/4 *_(Z/2) Z/6`, so it is free, also when it is not finitely generated. The cube of a unipotent `u != 1` is 1 modulo 3 and is not 1. The property passes to subgroups, and up from a subgroup of finite index. So replacing `F` by `F_1` loses nothing in either direction. A matrix with both eigenvalues -1 has a unipotent square, so it needs no separate case. Correct.

**Step 2, the cocycle modulo `N`.** From `(a,g)(b,h) = (a + g b, g h)` the coset `a_H(g) + H_0` satisfies `a_H(gh) = a_H(g) + g a_H(h)` modulo `H_0`, and the same holds for `K`. `N = H_0 + K_0` is invariant under `L`. So `d` is well defined modulo `N` and is a cocycle, `g -> (v -> g v + d(g))` is an action of `L` on `Z^2/N`, and `p(H ∩ K)` is the stabilizer of 0. Correct.

**Steps 4 to 6.** If `N` has rank 2, the stabilizer has finite index. If `N` has rank 1, each `g` in `L` has eigenvalues both 1 or both -1, so `g^2` is unipotent, hence 1, and `L` is trivial. If `N = 0`, Lemma B and Theorem 2 apply. The kernel `H_0 ∩ K_0` is finitely generated. Correct.

**Lemma B.** `L` is discrete, finitely generated, torsion-free and has no parabolic element, so it is convex cocompact and orbit maps are quasi-isometric embeddings. With `d(i, g i) = 2 log |g|` the norms grow exponentially in the word length, uniformly. The quoted theorem is right, and it covers this case. It is Proposition 2.1 of Avila, Bochi and Yoccoz (arXiv:0808.0133, taken from Yoccoz): for *any* homeomorphism of a compact space and any continuous map to `SL(2,R)`, uniform exponential growth of the norms is equivalent to uniform hyperbolicity. The full shift is not needed; the space of reduced words with the shift is allowed. (Section 3.3 of the same paper treats just this subshift.) Finite words are pieces of infinite ones. Correct.

*A direct proof, without the quotation.* For a reduced word that is infinite in both directions put `g_i = s_1 ... s_i`. The points `g_i o` form a quasi-geodesic with constants that do not depend on the word, so they stay within a distance `R` of a geodesic with ends `x+` and `x-`. For a vector `v` the number `2 log |g^(-1) v|` depends only on `g o`, and as a function of `g o` it is a Busemann function centred at the line of `v`. So on the line `x+` the products `A_j...A_(i+1) = g_j^(-1) g_i` shrink vectors by the factor `e^(-d(g_i o, g_j o)/2)` up to a constant, and on the line `x-` they stretch them in the same way. Let `T_i` be the projection to `g_i^(-1) x+` along `g_i^(-1) x-`. The geodesic between these two ends passes `o` within the distance `R`, so the pairs of ends stay in a compact set of pairs of different points, and the `T_i` are bounded.

**The unipotent case.** `P f = f + 2md e` and `Q e = e - 2md f` were recomputed, also the sign of `M'`. The translation part of `x` is `md e + f`, an integer vector. The formula for `x^i` holds for all integers `i`. The circle through `t_k` closes, and its points are different: along `x` the second coordinate is strictly monotone, and where it is 0 the first one is `k - D k^2`, not `k`. The points `t_j` and `t_(j - D j^2)` are in one orbit, and the absolute values grow. So infinitely many points lie on circles, and the stabilizer is not finitely generated. It is the intersection of two groups with two generators each. An example by hand with `m = d = 1`, so `x(a,b) = (a+2b+1, b+1)`, `y(a,b) = (a, b-2a)`: `(1,-2) -> (1,0) -> (1,2) -> (-2,1) -> (-3,0) -> (-2,-1) -> (1,-2)`. Correct.

## The sources

- J. Delgado's thesis, Proposition 5.10.10 (page 158) says what the page says, and the end of Section 5.10.2 (page 159) leaves the question open for nontrivial actions.
- E. Ventura's slides contain the question "What about `G_A`?" after the theorem on `F_n x Z^m`.
- arXiv:2605.25080 treats Sanov's group with the affine maps `(x+2y, y+1)` and `(x+1, 2x+y)`. It does not discuss other subgroups `F` or a positive result.

## Points outside the proof

1. Lemma B can now quote Proposition 2.1 of arXiv:0808.0133 exactly, in place of "quoted from memory".
2. "For `n >= 3` we have not treated them": the quotients cause no trouble. An invariant subspace splits along the two parts, so the quotient is again hyperbolic along reduced words. A proof was sent to the author. It is not part of this review and needs its own reader.

## Not checked

Whether the criterion is new. One more web search on the day of the review found nothing. J. Bamberger's thesis was not read.
