---
rg: 2
id: kernel-dims-converge-at-free-and-typical-groups
kind: claim
title: With no approximation hypothesis on any group, kernel dimensions converge along groups whose girth tends to infinity (known), and for coefficients in a countable field they converge at a typical group of every closed family
distinct_from:
  kernel-dimensions-pass-to-limits-of-groups: that is the open question for all limits of groups; this treats the limit F itself, a free group on the marked generators, and a typical limit.
---

**Setting.** `F` is a free group of finite rank with a fixed basis. A normal subgroup `N` stands for the marked group `F/N`. `N_k -> N` means that every finite subset of `F` meets `N_k` and `N` in the same set for all large `k`; with this topology the set of normal subgroups is a compact metrizable space. For `A` in `M_n(C[F])` let `d_N(A)` be the von Neumann dimension of the kernel of `A` on `l^2(F/N)^n`, and let `mu_(A,N)` be the spectral measure of `A^* A` over `F/N`, a measure of total mass `n` on `[0, infinity)`. So `d_N(A)` is the mass of `mu_(A,N)` at `0`.

**Statement.**

1. *(Half of the approximation theorem holds for all groups.)* If `N_k -> N`, then `limsup d_(N_k)(A) <= d_N(A)`.
2. *(Free limits; known.)* Let the shortest nontrivial element of `N_k` have length tending to infinity. Then `d_(N_k)(A) -> d_1(A)`, the dimension over the free group `F`, for every `A` in `M_n(C[F])`. Moreover `d_(N')(A) >= d_1(A)` for every normal subgroup `N'`. No condition is put on the groups `F/N_k`: they may be far from sofic.
3. *(Typical limits.)* Let `K` be a countable subfield of `C`, for example the algebraic numbers, and let `M` be a closed set of normal subgroups. There is a dense `G_delta` subset `M_0` of `M` such that for every `N` in `M_0`, every `n`, every `A` in `M_n(K[F])` and every sequence `N_k -> N` in `M`, `d_(N_k)(A) -> d_N(A)`.
4. *(What the full theorem says.)* For a closed set `M` and `A` in `M_n(C[F])` the following are equivalent:
   - `d_(N_k)(A) -> d_N(A)` whenever `N_k -> N` in `M`;
   - `sup_(N in M) mu_(A,N)((0, delta)) -> 0` for `delta -> 0`.

   Both hold if the Fuglede–Kadison determinants of `A` over `F/N`, computed on the complement of the kernel, are bounded below by one positive number for all `N` in `M`. The bound may depend on `A`.

**Known before.**
- *Sofic approximants.* If the groups `F/N_k` are sofic, convergence is known: Lück, Schick and Elek–Szabó for rational coefficients, Dodziuk–Linnell–Mathai–Schick–Yates and Thom for algebraic ones, Jaikin-Zapirain for complex ones.
- *No condition on the approximants.* A. Jaikin-Zapirain and D. López-Álvarez, *The strong Atiyah and Lück approximation conjectures for one-relator groups*, https://arxiv.org/abs/1810.12135, Theorem 1.5: if the limit `F/N` is virtually locally indicable, then `d_(N_k)(A) -> d_N(A)` for every sequence `N_k -> N` and every complex `A`. This contains item 2; for free limits they credit Jaikin-Zapirain, Duke Math. J. 166 (2017). The proof of item 2 given here is short and covers only the free case.
- *Item 1* is their Proposition 7.2, which they call the Kazhdan inequality. For the first `L^2`-Betti number it is due to M. Pichot, Comment. Math. Helv. 81 (2006).
- *Item 3* is also part of Theorem 1 of `reduced-norm-is-continuous-at-generic-groups`, found independently on the same night. The principle is the same there: moments are locally constant, so norms and kernel dimensions are semicontinuous, and they are continuous at typical groups. That page also shows how to pass properties from a dense set to typical groups.
- *Items 3 and 4* use only weak convergence, compactness and Baire category. On 2026-12-16 we searched this graph and the web and did not find them stated; this is not a priority claim.

**What does not follow.**
- Nothing for a given limit group that is neither virtually locally indicable nor typical. "Typical" is meant inside the chosen closed family, and an isolated point of the family is typical for trivial reasons.
- The determinant conjecture is false (`determinant-conjecture-counterexample-exists`), but for algebraic coefficients this does not refute the last condition in item 4: the known counterexamples use matrices that change, not one matrix `A` with determinants tending to `0`. For complex coefficients the condition can fail although the dimensions converge: take `x - z` over finite cyclic groups, for suitable `z` on the unit circle.
