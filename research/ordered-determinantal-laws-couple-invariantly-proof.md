---
rg: 2
id: ordered-determinantal-laws-couple-invariantly-proof
kind: route
title: "Many tiny steps, each at far apart finite spots, coupled in a random order"
target: ordered-determinantal-laws-couple-invariantly
requires: []
---

Notation is as in the claim. `|T|` is the operator norm, `1_A` the projection of `l^2(W)` onto `l^2(A)`, and `T_(AB) = 1_A T 1_B`, also written `T_A` if `A = B`. A probability measure on subsets of `W` is determined by the numbers `P(A subset S)`, `A` finite. "Coupling" always means a coupling of two laws of random subsets.

**Outside facts.** (a) For a *finite* set and `0 <= Q <= Q' <= 1`, `P^Q` is stochastically dominated by `P^(Q')`. (R. Lyons 2003 for projections and for commuting operators; in general Borcea, Branden and Liggett, or from the case of projections by dilation, see R. Lyons, arXiv:1406.2707.) So by Strassen's theorem there is a monotone coupling. (b) The commutation theorem: for a locally compact group `H`, the operators on `L^2(H)` that commute with left translations are the strong closure of the span of the right translations (made unitary with the modular function). (c) Kaplansky's density theorem.

**The idea.** Write `Q_2 - Q_1` as a sum of positive operators of rank one, one for each point of `W`, each living near its point. Adding a small multiple of all of them has the same effect on the law as adding a larger multiple of a *random sparse* selection. For a sparse selection the changes happen in finite blocks far from each other. Given the configuration outside the blocks, the blocks are almost independent.
For independent blocks one can use Strassen's theorem block by block. The errors are small compared with the number of selected points, so they stay small when all steps are added.

## 0. Reductions

**Signs.** Let `W' = W x {1,-1}` with `g(w,e) = (gw, s(g,w)e)`. This is an action by permutations whose stabilizers have finite orbits. `pi` is the restriction of the permutation representation to the odd functions of `e`, and the projection onto the odd functions commutes with `G` and connects `(w,e)` only with `(w,1)` and `(w,-1)`. We use this only in the density statement below. Everywhere else signs do no harm: conjugation of a kernel with a diagonal matrix of signs does not change its determinantal measure.

**Finitely many orbits.** The restriction of `P^Q` to a `G`-invariant set `U` is `P^(Q_U)`. Let `W` be the increasing union of invariant sets `W_n`, each with finitely many orbits. If `m_n` are invariant monotone couplings for `(Q_1)_(W_n)` and `(Q_2)_(W_n)`, regard them as measures on pairs of subsets of `W`. A weak limit point of the `m_n` is invariant, monotone, and has the right marginals, since each finite set of points lies in `W_n` for large `n`. So assume that `W` has finitely many orbits.

**Finite range.** Let `M` be the algebra of bounded operators that commute with `pi(G)`. Say that `T` in `M` has *finite range* if every row and every column of its matrix has finitely many nonzero entries. These operators form a unital *-algebra `M_0`.

*`M_0` is strongly dense in `M`.* By the remark on signs we may assume that `pi` is the permutation representation: compress with the projection onto the odd functions. Let `H` be the closure of the image of `G` in the group of all permutations of `W`, with the topology of pointwise convergence. Because point stabilizers have finite orbits, `H` is locally compact and the stabilizers `K_i` in `H` of representatives of the orbits are compact and open. `H` commutes with the same operators as `G`.
Now `l^2(W)` is the sum of the `l^2(H/K_i)`, which is the image of a projection `p = (p_1, ..., p_r)` in a sum of `r` copies of `L^2(H)`; here `p_i` is the mean of the right translations by elements of `K_i`. By (b), the commutant `M` is `p Mat_r(V) p`, where `V` is the strong closure of the span of the right translations `r(h)`. So the operators with entries in the span of the `p_i r(h) p_j` are strongly dense in `M`. Each `p_i r(h) p_j` has finite range: it maps the indicator function of a coset `xK_j` to a function with support in `xK_j h^(-1) K_i`, which is compact and so meets finitely many cosets of the open group `K_i`, and its adjoint has the same form.

*Approximation.* Let `a = Q_1^(1/2)`, `b = (Q_2 - Q_1)^(1/2)`. The matrix in `Mat_2(M)` with first column `(a, b)` and second column `0` is a contraction, since `a*a + b*b = Q_2 <= 1`. By (c) for `Mat_2(M_0)` there are `a_n, b_n` in `M_0` with `a_n* a_n + b_n* b_n <= 1`, `a_n -> a` and `b_n -> b` strongly. For `d_n -> 0`, `0 < d_n < 1/2`, put

    Q_1^n = (1 - 2 d_n) a_n* a_n + d_n,     Q_2^n = (1 - 2 d_n)(a_n* a_n + b_n* b_n) + d_n.

Their matrix entries converge to those of `Q_1` and `Q_2`, so the probabilities of all events that depend on finitely many points converge. As before, a weak limit point of invariant monotone couplings for `Q_1^n, Q_2^n` is one for `Q_1, Q_2`. So from now on we assume:

> `W` has finitely many orbits; `d <= Q_1 <= Q_2 <= 1 - d` with `0 < d < 1/2`; `D := Q_2 - Q_1 = b* b`; `Q_1` and `b` commute with `pi(G)` and have finite range.

**Distance.** Join `x` and `y` if one of the entries of `Q_1`, `b`, at `(x,y)` or at `(y,x)` is not `0`. This is a `G`-invariant graph on `W`. Its degrees are finite, and bounded because there are finitely many orbits. `dist` is its path metric (possibly infinite), `B_r(w)` a ball, and `beta(r)` the largest size of a ball of radius `r`. An operator has *range at most* `r` if its entries at `(x,y)` vanish for `dist(x,y) > r`. Ranges add under products. For `0 <= t <= 1` let `R_t := Q_1 + tD` (so `R_0 = Q_1` and `R_1 = Q_2`). It has range at most `2`, and `d <= R_t <= 1 - d`.

Let `v_w := b* delta_w`. It is supported in `B_1(w)`, `pi(g) v_w = s(g,w) v_(gw)`, and `D = sum_w v_w v_w*`. For `N` contained in `W` let `D_N := sum_(w in N) v_w v_w* = b* 1_N b`. So `0 <= D_N <= D <= 1`. Put `k := d/2`.

## 1. A small push is a sparse random push

Let `0 <= t`, `0 < e < k`, `t + e <= 1`. Let `N` be a random subset of `W` that contains each point independently with probability `p := e/k`. Then

    P^(R_t + e D) = E_N P^(R_t + k D_N).                                   (1)

Indeed `det((R_t + sum_w c_w v_w v_w*)_A)` involves only finitely many `c_w` when `A` is finite, and it is of degree at most one in each `c_w`, because `v_w v_w*` has rank one. So for independent random `c_w` its mean is its value at the means of the `c_w`. Take `c_w = k` if `w` is in `N` and `0` otherwise; the mean is `e`. Note that `d <= R_t + k D_N <= 1 - d + k = 1 - k`. So all kernels in (1) lie between `k` and `1 - k`.

## 2. Conditioning

**Lemma 1.** Let `k <= K <= 1 - k` on `l^2(W)`, let `J` be a subset of `W`, `O = W \ J`, and let `S` have law `P^K`. For a subset `z` of `O` ("`S` on `O` is `z`") put `F_z := K_O - 1_(O \ z)` on `l^2(O)`. Then `F_z` is invertible with `|F_z^(-1)| <= 1/k`, and

    K(z) := K_J - K_(JO) F_z^(-1) K_(OJ)     satisfies     k <= K(z) <= 1 - k,

and `P^(K(z))` is a version of the conditional law of `S` in `J`, given that `S` in `O` is `z`.

*Proof.* For `f` in `l^2(O)` let `f_1` be its restriction to `z` and `f_0` its restriction to `O \ z`. Then

    Re <F_z f, f_1 - f_0> = <K f_1, f_1> + <(1-K) f_0, f_0> >= k |f|^2,       (2)

since the mixed terms `<K f_0, f_1> - <K f_1, f_0>` are purely imaginary. As `|f_1 - f_0| = |f|`, we get `|F_z f| >= k |f|`, and `F_z` is self-adjoint. This gives the first statement.

For `h` in `l^2(J)` let `f := - F_z^(-1) K_(OJ) h` and `u := h + f`. The vector `(K - 1_(O \ z)) u` vanishes on `O` and equals `K(z) h` on `J`. So `<K(z)h, h> = <(K - 1_(O \ z)) u, h + f_1 - f_0>`, and the computation in (2), with `h + f_1` in place of `f_1`, shows that the real part of this number is at least `k |u|^2 >= k |h|^2`. The number is real. This is the lower bound. For the upper bound apply it to `1 - K` and to the set `O \ z`: `(1-K)(O \ z) = 1 - K(z)`.

If `W` is finite, then for `A` contained in `J`

    P(A subset S, S in O is z) = (-1)^(|O \ z|) det (K - 1_(O \ z))_(A u O)
                               = (-1)^(|O \ z|) det(F_z) det(K(z)_A),

by inclusion and exclusion and by the Schur complement. The case of empty `A` gives the probability of `z`, which is not `0`. So the conditional law is `P^(K(z))`. For infinite `J` and finite `O` the same holds, because only finitely many points of `J` matter at a time.

If `O` is infinite, let `O_n` be finite sets increasing to `O`, and let `F_n`, `K_n(z)` be the operators for `O_n` in place of `O`. For `g = K_(OJ) delta_y` let `f = F_z^(-1) g` and `f_n = F_n^(-1) 1_(O_n) g`. Then `F_n(f_n - 1_(O_n) f) = 1_(O_n) F_z (f - 1_(O_n) f)`, so `|f_n - 1_(O_n) f| <= (1/k) |f - 1_(O_n) f| -> 0`, as `|F_z| <= 1`. Hence the matrix entries of `K_n(z)` converge to those of `K(z)`, for every `z`. By martingale convergence the conditional probability of `A subset S` given `S` in `O_n` converges almost surely to the one given `S` in `O`. So the latter is `det(K(z)_A)`. QED

(`|F_z| <= 1` because `-1 <= -1_(O \ z) <= F_z <= K_O <= 1`.)

**Lemma 2 (the outside separates).** Suppose in Lemma 1 that `K` has range at most `2`, that `J` is the union of blocks `J_c`, and that different blocks are at distance more than `4m + 2`, where `m >= 1`. Then for every `z` and every block `c`, the part `K(z)_(J_c, J \ J_c)` has norm at most `q_m := (1 - k^2)^m / k^2`.

*Proof.* Since `k^2 <= F_z^2 <= 1`, `F_z^(-1) = F_z sum_(j >= 0) (1 - F_z^2)^j`. The sum over `j < m` is a polynomial of degree `2m - 1` in `F_z`, so it has range at most `4m - 2`, and the rest has norm at most `(1 - k^2)^m / k^2`. In `K(z)`, the term `K_J` and the contribution of the first sum have range at most `4m + 2`. So they have no entries between different blocks. Only the contribution of the rest remains. QED

**Lemma 3 (total variation).** In Lemma 2 let `J_c` have at most `n` points. The conditional law of `S` in `J_c`, given `S` in `O` and given `S` in any set of other blocks, differs from `P^(K(z)_(J_c))` in total variation by at most `h_n(m) := n 2^n q_m^2 / k`.

*Proof.* Apply Lemma 1 to the kernel `K(z)` on `l^2(J')`, where `J'` is `J_c` together with the other blocks in question. The conditional law has a kernel that differs from `K(z)_(J_c)` by an operator of norm at most `q_m^2 / k`. For a kernel `L` on `n` points the probability of each of the `2^n` configurations is, up to sign, the determinant of `L - 1_Y` for a set `Y`, and `|L - 1_Y| <= 1`. A determinant of size `n` changes by at most `n |L - L'|` when both matrices have norm at most `1`. QED

## 3. One step

**Proposition.** Let `m >= 1`, `s := 4m + 2`, and let `e > 0` be small, `t + e <= 1`. There is an invariant coupling `(A, B)` of `P^(R_t)` and `P^(R_t + eD)` such that for every `x` in `W`

    P(x in A, x not in B) <= 2 beta(1) p h(m) + beta(1) beta(s+2) p^2,     p = e/k,     (3)

where `h(m) := h_n(m)` for `n = beta(1)`. So `h(m) -> 0` as `m -> infinity`, and neither `h` nor `beta` depends on `e` or `t`.

*Proof.* **The blocks.** Choose `N` as in Section 1. Join two points of `N` if their distance is at most `s + 2`; the classes `c` are the *clusters*. For small `e` (`p beta(s+2) < 1`) all clusters are finite almost surely, since the expected number of paths of length `l` without repeated points in `N` from a given point is at most `(p beta(s+2))^l`. Let `J_c` be the union of the `B_1(w)`, `w` in `c`. The sets `J_c` are finite, and different ones are at distance more than `s`. Let `J` be their union and `O = W \ J`. The operator `D_N` is the sum of the `D_c = sum_(w in c) v_w v_w*`, and `D_c` lives on `J_c x J_c`.

Fix `N`. Write `K = R_t` and `K' = R_t + k D_N`. Both have range at most `2` and lie between `k` and `1 - k`. They agree outside `J x J`. So `P^K` and `P^(K')` have the same law on `O`, and by the formula of Lemma 1

    K'(z) = K(z) + k D_N      for every subset z of O.                      (4)

Choose `z` from this common law. Now we need a coupling of `A` with law `P^(K(z))` and `B` with law `P^(K'(z))` on subsets of `J`. Let `u_c = P^(K(z)_(J_c))` and `u'_c = P^(K(z)_(J_c) + k D_c)`: these are the marginals of the two laws on the block `J_c`.

**Making the blocks independent, in a random order.** Give each cluster an independent label `U_c`, uniform in `[0,1]`. Let `A` have law `P^(K(z))`, independent of the labels. Let `p_c` be the conditional law of `A` in `J_c`, given `z`, the labels, and `A` in all blocks with smaller labels. By Lemma 3, `p_c` and `u_c` differ by at most `h_n(m)` if `J_c` has at most `n` points. Given all this, change `A_c := A` in `J_c` into a random set `A'_c` as follows, with new independent randomness for each block: keep `A_c = a` with probability `min(p_c(a), u_c(a)) / p_c(a)`; otherwise choose a set from the
normalized positive part of `u_c - p_c`. Then `A'_c` has law `u_c`, and `P(A'_c differs from A_c) = ` the distance of `p_c` and `u_c`.

*Given `N`, `z` and the labels, the sets `A'_c` are independent with laws `u_c`.* Take finitely many blocks, in the order of their labels `U_(c_1) < ... < U_(c_j)`. Condition on `z`, the labels, and on `A` and the new randomness in all blocks with label less than `U_(c_j)`. This determines `A'_(c_i)` for `i < j`, because `A'_(c_i)` depends only on `A` in blocks with label at most `U_(c_i)` and on the randomness at `c_i`. The conditional law of `A_(c_j)` is `p_(c_j)`, so that of `A'_(c_j)` is `u_(c_j)`, which depends only on `N` and `z`. So `A'_(c_j)` is independent of the others, and the statement follows by induction. No first block is needed: the order of the labels may be dense.

In the same way, with the same labels and new randomness, one gets from `B` with law `P^(K'(z))` independent sets `B'_c` with laws `u'_c`. Lemma 3 gives the same bounds.

**Coupling block by block.** By (a), `u_c` is dominated by `u'_c`. The monotone couplings of `u_c` and `u'_c` form a nonempty compact convex set of vectors; let `j_c` be the one with the largest entropy. It is unique, since entropy is strictly concave. It depends measurably on `(u_c, u'_c)` and does not depend on names of points. Given `N`, `z` and the labels, let the pairs `(A'_c, B'_c)` be independent with laws `j_c`.

**Gluing.** We have three joint laws: of `(N, U, z, A, A')`, of `(N, U, z, A', B')`, and of `(N, U, z, B', B)`. The first two have the same marginal on `(N, U, z, A')`, the last two on `(N, U, z, B')`. Glue them by making `A` and `B` conditionally independent given the rest, with the conditional laws of the first and the third one. The union of `z` with `A`, and of `z` with `B`, are the random sets that we want. Given `N`, the first has law `P^(R_t)` and the second `P^(R_t + k D_N)`. By (1) the second has law `P^(R_t + eD)`.

**Invariance.** `N` is invariant in law, and every other step was defined by the kernels and by the metric without any choice. An element `g` of `G` moves the data for `(N, z)` to the data for `(gN, gz)`; the kernels change by `g` and by signs, which do not change the laws. So the law of all data is invariant, and so is the law of the pair.

**Error.** If `x` is in the first set and not in the second, then `x` lies in some `J_c`, and `A_c` is not contained in `B_c`. As `A'_c` is contained in `B'_c`, we have `A'_c` different from `A_c` or `B'_c` different from `B_c`. If `c` is a single point `w`, then `x` is in `B_1(w)`, `J_c` has at most `beta(1)` points, and given `N, z` and the labels this has probability at most `2 h(m)`. The probability that `x` lies in such a block is at most `beta(1) p`. If `c` has more points, then `x` is in `B_1(w)` for some `w` in `N` for which `N` has a second point within distance `s + 2` of `w`. This has probability at most `beta(1) p * beta(s+2) p`. QED

## 4. All steps

Fix `m`. Let `e = 1/l` for a large integer `l`. The Proposition gives invariant couplings of `P^(R_0)` and `P^(R_e)`, of `P^(R_e)` and `P^(R_(2e))`, and so on up to `P^(R_1)`. Glue them to an invariant law of a chain of random sets `S_0, S_1, ..., S_l`, each conditionally independent of the earlier ones given the last. If `x` is in `S_0` and not in `S_l`, there is an `i` with `x` in `S_i` and not in `S_(i+1)`. So

    P(x in S_0, x not in S_l) <= (1/e) ( 2 beta(1) (e/k) h(m) + beta(1) beta(s+2) (e/k)^2 )
                               = 2 beta(1) h(m) / k + beta(1) beta(s+2) e / k^2.

Choose first `m` large and then `e` small: there are invariant couplings of `P^(Q_1)` and `P^(Q_2)` for which this probability is as small as we like, for all `x` at once. A weak limit point is an invariant coupling with `P(x in A, x not in B) = 0` for every `x`. This proves the theorem.

## 5. The corollary on forests

Let `X` be a connected locally finite graph, `W` its set of edges, each with a fixed orientation, and `G` its automorphism group. Stabilizers of edges have finite orbits, as `X` is connected and locally finite. `G` acts on antisymmetric functions of oriented edges, that is, on `l^2(W)` with signs. The wired and the free uniform spanning forest are the determinantal measures of the orthogonal projections onto the closed span of the stars and onto the orthogonal complement of the finite cycles (Burton and Pemantle; Benjamini, Lyons, Peres and Schramm). Both projections commute with `G`, and the first
is at most the second, because stars are orthogonal to cycles. Now apply the theorem. QED

## What was used, and what was not

No finite models, no trace, no mass transport and no unimodularity. The property of determinantal measures that carries the proof is multi-affinity (1), together with the fact that conditioning on the outside leaves the inside determinantal, with the *same* added operator (4).
