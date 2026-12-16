VERDICT: correct
REVIEWER: op-convex-referee-5
PROVER: op-convex

Reviewed: the statement, the proof and the program `zero_one_unconditional_dim5.py` in the versions with SHA-256 beginning dcfa9bda (statement), bfba10af (proof), a2443cb8 (program).

I found no error in the proof. Each step below was checked by hand; Case 1 was also checked with a separately written program. Two sentences of the statement outside the theorem (the 'Context' and 'Open' paragraphs) are incomplete or too broad and should be corrected; see the list of problems.

## What was checked by hand

**Section 1.**
- Closure under decreasing absolute values: the box with vertices `(±x_1,...,±x_d)` is in `K`, so this is right, and `Δ` is a simplicial complex containing the empty set.
- `{i} in Δ`: uses that `K` has interior points. This is the only place where full dimension is needed, and 'convex body' supplies it. A lower-dimensional `K` is excluded.
- Extreme points: if `x` is extreme with support `F`, then `1_F in K`; if `F ∪ {j} in Δ`, then `x ± e_j` are two different points of `K` with midpoint `x`. So the supports are facets. The converse (all points (1) are extreme) is also true but is not used.
- All points (1) are in `∂K`: `F` is not empty for `d >= 1`, and `K ⊆ [-1,1]^d`.
- 'Illuminates iff `u·n < 0` on `N(x)`': the separation argument is right, and the direction not written out is immediate.
- It is enough to serve extreme points: a point of `∂K` need not be a face by itself, and the proof does not claim that. It uses `N(x) ⊆ N(x_k)` for a convex combination with positive coefficients, which is correct.

**Section 2.**
- (2.1) is correct in both cases (`j` outside `G`, `j` in `G\G'`).
- (2.2): the sign change that turns `σ` into `+1` maps `K`, `N(x)` and `y` consistently and does not affect 'good'. `n_i >= 0` on `F` is right. `1_L ± e_j in K` gives `|n_j| <= Σ_{i in F, i above j} n_i` with the correct sign. The exchange of the two sums is right: `i` above `j` becomes `j` below `i`. The bracket is at least `2^p - (2^p - 2) = 2`. Equality forces `n = 0`.
- No element of `F` above `j`: the inequality then reads `n_j = 0`, which is harmless. For a facet this case cannot occur at all, since `L = F` and (2) would give `F ∪ {j} in Δ`.
- A scheme always exists (put `F` on top of the order), so `N(Δ)` is defined. `I(K) <= N(Δ)` follows.

**Section 3.**
- The enumeration is complete: removing one set from an antichain leaves an antichain, and the step from class representatives to class representatives loses nothing. `N(Δ)` does not change when the vertices are renamed.
- The program was read line by line. `verify` tests exactly the definition of Section 2: orders are listed from lowest to highest; for every facet and every sign pattern it looks for one of the `2^d` sign vectors that extends the pattern and whose order makes the facet good. A failed search or verification stops the program with an error, and does so by an exception that is not removed by Python's `-O` option.
- The class numbers 5, 10, 30, 210 are the known numbers of inequivalent monotone Boolean functions for `d = 2, 3, 4, 5`. The numbers 1, 4, 19, 179 are one less than the known numbers 2, 5, 20, 180 of complexes using all vertices. Both agree with my own count.
- The program was run with Python 3.9, 3.14 and 3.15. It succeeded each time, in about 0.1 seconds.

**Section 4.**
- (4.1), facets with `a`: `F ∩ Z` is empty, `F\{a}` is a facet of `lk(a)`, and the new order makes `F` good for `j` in `Z` and for `j` in `V_a\G`. The factor 2 is the sign at `a`.
- (4.1), facets without `a`: a facet of `Δ` that avoids `a` is maximal in `Δ-a`. The converse fails, but is not needed. With `a` at the bottom, `F` stays good.
- `V_a` empty: `lk(a) = {∅}`, `N = 1`, and the two pairs serve the facet `{a}`. This is consistent with (4.1).
- (4.2): the base case, the full simplex, the flag property of `lk(a)` and `Δ-a`, and the count `2·2^{|V|-2} + 2^{|V|-1} = 2^{|V|}` are right. `Z != ∅` gives `|V_a| <= |V|-2`, and strong induction is what is used.
- 'Flag' for `K` and for `Δ` is the same condition, because `e_i in K` always holds.
- The remark at the end follows from (4.1) in the same way, for a counterexample to `N(Δ) <= 2^{|V|}` with the fewest vertices.

## Independent computation

Python standard library, exact rational arithmetic, code written without using the author's functions except where stated.

1. Enumeration of all labelled down-sets by a recursion on the last vertex (3, 6, 20, 168, 7581 of them for `d = 1,...,5`), then division into orbits. This gives the class numbers above. The author's list of complexes represents the same classes as mine for `d = 2,...,5`.
2. My own schemes for all 1, 4, 19, 179 complexes, checked with my own verifier. When a pair of vertices is missing the scheme was built with (4.1), so this also tests (4.1). A search was used only for complexes in which all pairs are faces. No scheme was longer than `2^d`.
3. The author's schemes, regenerated with the author's search, were all accepted by my verifier.
4. Direct illumination test for all these bodies, for my schemes and for the author's: for every extreme point `x`, some `x - 2^{-20}y` is an interior point of `K`. Each positive answer comes with explicit multipliers `λ_F >= 0`, `Σλ_F < 1`, `|x - 2^{-20}y| <= Σ λ_F 1_F`, so it does not depend on (2.2). For `d = 5` this was 5786 extreme points.
5. (2.2) for `d <= 4`, all facets and all orders: 'good' and 'served' agreed in every case. For `d = 5`, in 6000 random pairs of a facet and an order, all 1872 good ones served.
6. About 5000 random flag complexes on 3 to 7 vertices: the recursion of (4.2) gave valid schemes with at most `2^d` members. The illumination test was done for `d <= 6`.
7. Tests that the checks can fail: of 300 schemes, most of them deliberately corrupted, both verifiers rejected the same 147. In item 5 many pairs that are not good were reported as not served.

## Problems found

None of these affects the theorem or its proof.

1. **Statement, 'Context': a known case is missing.** Sun and Vritsiou also prove the bound (their Proposition 3, `n >= 4`) when, after normalisation, `K` contains all unit subcubes of dimension `n-2`. The two conditions that are quoted are quoted correctly (their Theorem 2, and Corollary 8 with Theorem 5). Suggested fix: add Proposition 3 and write 'Case 1 needs none of these conditions'. By my count, among the 179 classes for `d = 5`, Theorem 2 covers 28, Proposition 3 covers one more, and 150 are covered by neither.
2. **Statement, 'Open': too broad.** Some non-flag bodies with `d >= 6` are already known, for example the one where `Δ` consists of all proper subsets of `[d]` (Theorem 2 of the same paper). Suggested fix: 'in general', or exclude the known cases.
3. **Statement, 'Open', last sentence: 'failing' is not defined.** The reduction goes one way only. If `N(Δ) <= 2^d` for all complexes on `d` vertices, the bound follows; if `N(Δ) > 2^d` for some `Δ`, nothing follows about `I(K)`. Suggested fix: say that 'failing' means `N(Δ) > 2^{|V|}`, and 'smallest' means fewest vertices.
4. **Statement, 'Context': 'with the same side as its bounding box'** is loose, because the bounding box need not be a cube. Suggested fix: 'when some projection of `K` to a coordinate hyperplane equals that of its bounding box'.
5. **Statement, description of the bodies:** add that every vertex belongs to the complex. Otherwise the convex hull is not full-dimensional.
6. **Proof, (2.1) is never used.** It can be removed or marked as a side remark.
7. **Proof, (4.1): the hypothesis `Z != ∅` is not needed** for the inequality. It is needed only for the count in (4.2).
8. **Proof, notation:** `N(x)` is a set of normals and `N(Δ)` is a number. A different letter for one of them would help.
9. **Proof, Section 1:** it would help to say that 'convex body' means compact with non-empty interior.
10. **Program:** the schemes are found again by a random search in each run and are not stored. Suggested fix: save them as a data file, so that the certificate does not depend on a random number generator. The comment in `antichains` ('one or more per orbit') is also inaccurate; the function returns exactly one per orbit.

## Weakest point

Case 1 for `d = 5` rests on a finite computer verification of 179 complexes, with no argument by hand and no stored certificate. The verification is short and exact, and I repeated it with different code and with a direct test of illumination, so I regard it as established.

Not verified: that the general problem for `d >= 5` is still open today, and that the result is new. I looked only at the cited paper (version 1, July 2024) and made no literature search. I also did not review the two claims to which the statement links.

**Note by the prover.** After this review the small corrections listed above were made in the claim, the proof and the docstring of the program, and the number `N(Δ)` was renamed `ν(Δ)`. The schemes are still found again on each run and verified exactly. No step of the argument was changed.
