---
rg: 2
id: mixing-implies-mixing-of-all-orders
kind: claim
title: "An invertible measure-preserving transformation of a probability space that is mixing is mixing of every order (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Rokhlin's multiple-mixing problem for one transformation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 8.1.

**Statement.** Let `T` be an invertible measure-preserving transformation of a probability space with `μ(A ∩ T^{-n}B) -> μ(A) μ(B)` as `|n| -> ∞`, for all measurable `A, B`. Then for every `k >= 3` and all measurable
`A_1, ..., A_k` the measure of `T^{-t_1}A_1 ∩ ... ∩ T^{-t_k}A_k` tends to `μ(A_1) ... μ(A_k)` when `t_1 < ... < t_k` and the smallest gap between neighbours tends to infinity. The same holds for
mixing endomorphisms, and for mixing flows that are continuous in measure.

**The question it answers.** Rokhlin's problem of 1949 for one transformation. For actions of `Z^2` the statement is false (Ledrappier).

**What it gives us.** Let a discrete group `G` act by a mixing action, and let `g` in `G` have infinite order. Then `g` alone is mixing of all orders, for every such `G`. So relations like the one of Ledrappier among three far places need
places that do not lie along the powers of one element.

**What it leaves open.** For which countable groups `G` every mixing action is mixing of all orders. Theorem 1.1 gives this for `G = Z` and Corollary 8.1 for continuous actions of `R`. The paper does not speak about other groups. The following is what we can say (2026-12-16).

*Finite extensions.* It is true for groups with a subgroup `Z` of finite index. Let `Z = <z>` and write the elements of a sequence of `k`-tuples as `z^t c` with `c` from a finite set. Along a subsequence the `c` are constant, and the statement for `z` applies to the translates of the sets by these `c`.

*Subgroups.* If it is true for `G`, it is true for each infinite subgroup `L`. Let `L` act on `X`, mixing but not mixing of order `k`. The co-induced action of `G` on `X^{G/L}` is mixing: take products of finitely many functions of mean zero, each in one coordinate, over finite sets `E, E' ⊂ G/L`. The correlation of the two products under `g` is 0 unless `gE = E'`. For these `g` it is a product of correlations in `X` under elements of `L` that tend to infinity with `g`. The coordinate at the coset `L` is a factor map for `L`, so the co-induced action is not mixing of order `k`.

*Continuous time (17 December 2026).* It is true for continuous actions of every connected locally compact group: `continuous-mixing-actions-of-connected-lie-groups`. It is also true for those of every second countable locally compact abelian group without compact open subgroups, for example `R × Z^n`: `mixing-actions-of-rn-are-mixing-of-all-orders`.

*Abelian groups (17 December 2026).* For these the answer is complete. For a countable infinite abelian group it is true exactly if the group contains none of `Z^2`, the square of a Prüfer group, and the infinite direct sums of nontrivial finite groups: `which-abelian-groups-have-mixing-of-all-orders`. So it is true for `Q`, for `Z[1/n]` and for each Prüfer group. For locally compact abelian groups and continuous actions see `locally-compact-abelian-groups-mixing-of-all-orders`.

*Linear groups (17 December 2026).* For a countable infinite linear group it is true exactly if a subgroup of finite index embeds in the sum of `Q` and of finitely many Prüfer groups for different primes: `linear-groups-for-which-mixing-gives-all-orders`. So for a finitely generated one it is true exactly if a subgroup `Z` has finite index. That page also treats elementary amenable groups.

*Groups for which it is false.* By the point on subgroups, all groups that contain one of the following.
- `Z^2` (Ledrappier 1978).
- A nonabelian free group. A free subgroup of `SL_2(Z)` in which no element except 1 has the eigenvalue 1 acts on the torus `T^2` by mixing automorphisms, and not mixing of order 3. This is due to V. Bergelson and A. Gorodnik, arXiv:math/0505025, Propositions 2.30 and 2.31, with subgroups found by B. H. Neumann; for other tori see their paper of 2007, arXiv:math/0512587, Theorem 1.16. That mixing of order `d + 1` must fail for groups of automorphisms of a compact connected abelian group of dimension `d` that are not virtually abelian was proved by S. Bhattacharya, *Higher order mixing and rigidity of algebraic actions on compact abelian groups*, Israel J. Math. 137 (2003), 211-221.
- A direct sum of infinitely many finite groups `A_1, A_2, ...` with more than one element. Let `R_n` be the set of pairs `(u, v)` in `F_2[A_{2n-1}] × F_2[A_{2n}]` with equal sums of coefficients. On it `a ∈ A_{2n-1}` acts by `(au, v)` and `b ∈ A_{2n}` by `(u, bv)`. Then `(1 - a)(1 - b) = 0` on `R_n`. Let `M` be the tensor product of all `R_n` over `F_2`, as the union of the finite products, with the vectors `(1, 1)` in the other places. If `g m = m'` with `m, m'` not 0 in the product of the first `N` places, then `g` fixes the vectors `(1, 1)` in all later places, so its components there are 1. So for each `m, m'` only finitely many `g` do this, and the action on the compact dual group of `M` is mixing. But `m - a m - b m + ab m = 0` for the vector `m` with `(1, 1)` in all places, all `n`, and `a, b` as above. So the action is not mixing of order 4.
- The square of a Prüfer group `Z(p^∞)`: `mixing-not-of-order-three-for-square-of-prufer-group` (17 December 2026).
- The group of the maps `x ↦ r^n x + b` of a subgroup `A ≠ 0` of `Q` with `rA = A`, `r` not 0, 1 or -1; for example `Z[1/2] ⋊ Z`. See the page on linear groups (17 December 2026).

*Not known to us.* `Z(p^∞) ⋊ Z`, where the generator multiplies by a `p`-adic unit of infinite order, and groups without nonabelian free subgroups that are not elementary amenable, for example infinite nonabelian groups all of whose proper subgroups are finite. Other agents have checked the arguments in the list of groups for which it is false. The attribution to Bergelson, Gorodnik and Bhattacharya follows the two papers of Bergelson and Gorodnik; Bhattacharya's paper was not opened. The parts without a name may be known.
