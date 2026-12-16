---
rg: 2
id: one-inequality-behind-both-copying-borders-proof
kind: route
title: "Project the displacement of the product to one copy after the other, and let a limit of scaled actions make the averages uniform"
target: one-inequality-behind-both-copying-borders
requires: [geometry-forces-a-price-for-copying-groups, one-mirrored-cheap-copy-excludes-matrix-models, cheap-symmetric-copies-kill-matrix-models, leaving-one-room-out-forces-commuting, every-rational-copying-exponent-in-0-1-occurs]
---

Complex Banach spaces are regarded as real ones. A `(q,K)`-convex space is uniformly convex, hence reflexive and strictly convex, and `(q,K)`-convexity passes to ultraproducts. By the parallelogram law the `(2,1)`-convex spaces are exactly the Hilbert spaces. For `L^p` and `S_p` the inequalities are those of Clarkson and McCarthy (`p >= 2`) and of Ball, Carlen and Lieb (`1 < p <= 2`).

## 1. Projections

Let `A_0, ..., A_N` be the commuting groups of a copying map. Each is a quotient of `A`, so it is finitely generated and has finite abelianization. Let `pi` be a representation of `A` by linear isometries on a `(q,K)`-convex space `E`. For each `j` let `m_j` be the mean over a finite symmetric generating set of `A_j` and `t_j = (1 + m_j)/2`, a convex combination of elements of `A_j`.

**Lemma 1.** `t_j^n` converges strongly to a projection `R_j` of norm at most 1 onto the vectors fixed by `A_j`, and `R_j pi(a) = R_j` for `a` in `A_j`. The `R_j` commute with each other, and `R_j` commutes with `pi(a)` for `a` in `A_i`, `i != j`.

*Proof.* A vector `x` with `t_j x = x` is a mean of vectors of norm `||x||`, so by strict convexity it is fixed by `A_j`. By the mean ergodic theorem `E` is the sum of the fixed vectors of `t_j` and the closure of the image of `1 - t_j`. On the fixed vectors `t_j^n` is the identity. Further `||t_j^n (1 - t_j)|| -> 0`, because `t_j = (1+m_j)/2` and `(1+m_j)^n (1-m_j) 2^(-n)` has norm at most the sum of the differences of neighbouring binomial coefficients, divided by `2^n`. So `t_j^n -> R_j` strongly.
Let `a` be in `A_j`, `x` in `E`, and suppose that `v = R_j pi(a) x - R_j x` is not 0. The functionals `f` of norm 1 with `f(v) = ||v||` form a nonempty weakly compact convex set, on which `A_j` acts by isometries, since `v` is fixed by `A_j`. By the theorem of Ryll-Nardzewski it contains a functional fixed by `A_j`. For this `f` we have `f(t_j^n y) = f(y)`, so `f(R_j y) = f(y)` for all `y`, and `f(v) = f(pi(a)x) - f(x) = 0`. This is a contradiction. The last statement holds for the `t_j^n`. []

For a set `J` of indices let `R_J` be the product of the `R_j`, `j` in `J`. It is a projection of norm at most 1 onto the vectors fixed by all `A_j`, `j` in `J`, and `R_J pi(a) = R_J` for `a` in these `A_j`. If `J` is contained in `J'`, then `R_J R_(J') = R_(J')`. So `P_i = R_J` for `J = {0,...,N} - {i}`. Let `Q = R_J` for `J = {0,...,N}`.

## 2. The budget

Let `A` act by affine isometries with linear part `pi`, fix `z`, and put `b(a) = az - z`. Then `b(aa') = b(a) + pi(a) b(a')`.

**Lemma 2.** `Q b(a) = 0` for `a` in any `A_j`, and `P_i b(a) = 0` for `a` in `A_j`, `j != i`.

*Proof.* Let `R` be `Q` or `P_i`. For `a, a'` in the group `A_j` in question `R pi(a) = R`, so `R b(aa') = R b(a) + R b(a')`. So `a -> R b(a)` is a homomorphism from a group with finite abelianization to a vector space, and it is 0. []

*Proof of part 1.* Let `x = b(D(h))`. Write `D(h) = h_i r` with `r` a product of elements of the `A_j`, `j != i`. By the rule for `b` and Lemma 2, `P_i b(r) = 0`. So `P_i x = P_i b(h_i) + pi(h_i) P_i b(r) = P_i b(h_i)`. In the same way `Q x = 0`.

For `0 <= k <= N` let `F_k = R_J` with `J = {0, k+1, ..., N}`. So `F_0 = Q`, and `F_(k-1) F_k = F_(k-1)`. Let `d_k = F_k x - F_(k-1) x`. Then `P_i F_i = P_i` and `P_i F_(i-1) = Q`, so `P_i d_i = P_i x - Q x = P_i b(h_i)`, and

    || P_i b(h_i) || <= || d_i ||.                                        (1)

*Hilbert spaces.* The `F_k` are an increasing sequence of orthogonal projections, so the `d_k` are orthogonal and `sum ||d_k||^2 <= ||x||^2`.

*The general case.* Let `y = F_k x` and `y' = F_(k-1) x = F_(k-1) y`. Then `F_(k-1) (y+y')/2 = y'`, so `||(y+y')/2|| >= ||y'||`. By `(q,K)`-convexity `||y'||^q + K^(-q) 2^(-q) ||y-y'||^q <= (||y||^q + ||y'||^q)/2`, that is

    || F_(k-1) x ||^q + K_1^(-q) || d_k ||^q <= || F_k x ||^q,     K_1^q = 2^(q-1) K^q.

Add this for `k = 1, ..., N`: `sum ||d_k||^q <= K_1^q ||x||^q`. With (1) this is part 1. []

## 3. Smoothing

Let a copying map with `N` copies and cost `c` be given, and let `V_(i,n)` be the product of the `t_j^n`, `j != i`. This is a finite convex combination of elements of `A` that commute with `A_i`. In a representation, `V_(i,n) -> P_i` strongly, and `||V_(i,n) x||` does not increase with `n`.

**Lemma 3.** For every `eps > 0` there is an `n` such that for all affine isometric actions of `A` on `(q,K)`-convex spaces, all points `z` and all `s` in `S`

    ( sum_(i=1..N) || V_(i,n) (s_i z - z) ||^q )^(1/q)  <=  K_1 || D(s) z - z || + eps E_A(z),

where `V_(i,n)` acts linearly, through `pi`.

*Proof.* If `E_A(z) = 0`, both sides are 0. Otherwise replace `z` as origin and scale the norm, so that `z = 0` and `E_A(z) = 1`. Suppose that the statement is false for some `eps`. Then for one `s` there are, for infinitely many `n`, actions on spaces `E_n` with `b_n(a) = a0`, `max_(s in S) ||b_n(s)|| = 1`, and left side larger than `K_1 ||b_n(D(s))|| + eps`. Since `||b_n(a)|| <= |a|_S`, the group `A` acts by affine isometries on an ultraproduct `E'` of the `E_n`, with `b(a)` the class of `(b_n(a))`. The space `E'` is `(q,K)`-convex. For fixed `m` and all `n >= m` we have `||V_(i,m) b_n(s_i)|| >= ||V_(i,n) b_n(s_i)||`. So in `E'`

    ( sum_i || V_(i,m) b(s_i) ||^q )^(1/q) >= K_1 || b(D(s)) || + eps    for all m.

For `m -> infinity` this contradicts part 1. []

*Proof of part 2.* Take `n` from Lemma 3 for `eps`, and let `L z = N^(-1) sum_i g_i^(-1) V_(i,n) z`, where now `V_(i,n) z` is the convex combination of points of the orbit of `z`. For `s` in `S`, `s g_i^(-1) = g_i^(-1) s_i`, and `s_i` commutes with the elements in `V_(i,n)`. So

    s Lz - Lz = N^(-1) sum_i pi(g_i^(-1)) V_(i,n) (s_i z - z).

By Hölder's inequality its norm is at most `N^(-1/q) (sum_i ||V_(i,n)(s_i z - z)||^q)^(1/q)`, and by Lemma 3 at most `N^(-1/q) (K_1 ||D(s)z - z|| + eps E_A(z))`. Finally `||D(s)z - z|| <= c E_A(z)`. []

*Proof of part 3.* Let `D` be a copying map with `N` copies and cost `c < N^(1/q)`. By Section 0 of the route of `geometry-forces-a-price-for-copying-groups` its `l`-fold composition has `N^l` copies and cost at most `c^l`. For large `l`, `K_1 (c/N^(1/q))^l <= 1/4`. With `eps = 1/4` part 2 gives an `L` with `E_A(Lz) <= E_A(z)/2` for all `z`. Iterate. []

## 4. The two cases

*Geometry.* `tau(h) <= ||hz - z|| <= |h|_S E_A(z)` for all `z`. So if `tau(h) > 0`, then `inf E_A > 0`, and part 3 gives `p(N) >= N^(1/q)`. For the remark on `P_i`: `beta(h_i) = lim (h_i^n z - z)/n` is fixed by the centralizer of `h_i` (proof of Lemma 1 of the route just cited, which for this step needs only the mean ergodic theorem in a reflexive space), so `P_i beta(h_i) = beta(h_i)`.

*Finite models.* We prove the consequence on `one-mirrored-cheap-copy-excludes-matrix-models` and use its notation. Let `S` be any finite set, let the group `A` generated by `S` have finite abelianization, and keep the other hypotheses (1), (2), (3). In the proof the finite order of the letters is used only in Section 3, for the smoothing lemma. Section 1 there composes copying maps and uses that `A` is not abelian. Section 2 fixes lifts. Section 4 lists the facts that it uses; it relies on Section 3 of the route of `cheap-symmetric-copies-kill-matrix-models` and on `leaving-one-room-out-forces-commuting`, neither of which uses orders of elements. The same holds for the second part of the theorem and for the remark on when rooms are automatic. So it is enough to prove the lemma of Section 3:

*for every `q_0 > 0` there are `u` in `G` with `u^(-1) A u` in `A` and `m u m = u^(-1)`, a finite convex combination `L` of elements of `G` and a constant `C` with `E(LZ) <= q_0 E(Z) + o(1)` and `|LZ - uZ| <= C E(Z) + o(1)` on bounded lists, and the mirror image holds with the same `u`.*

By (1.1) there, take a copying map of the form (3) with `g_i^(-1) = u w_i` and cost at most `e sqrt(N)`, where `e < q_0/(2 sqrt(|S|))`. Let `L = N^(-1) sum_i u w_i V_(i,n)` be the combination of part 2 for Hilbert spaces, `q = 2`, `K_1 = 1` and `eps = e`.
- *First inequality.* Suppose it fails. Then for some `delta > 0` and almost all models `k` there are bounded lists `Z_k` with `E(L Z_k) > q_0 E(Z_k) + delta`. In the ultraproduct of the Hilbert spaces of lists let `H` be the closed linear span of the classes of all sequences of bounded lists. Conjugation by the lifts maps bounded lists to bounded lists, and two words that are equal in `G` act on bounded lists in the same way up to `o(1)`. So `G` acts on `H` by linear isometries. The class `z` of `(Z_k)` satisfies `E(Lz) >= q_0 E(z) + delta`. But `E` is at most `sqrt(|S|)` times `E_A` and at least `E_A`, so part 2 gives `E(Lz) <= 2 sqrt(|S|) e E(z) <= q_0 E(z)`. This is a contradiction.
- *Second inequality.* `L - u = N^(-1) sum_i u (w_i V_(i,n) - 1)`, and `w_i V_(i,n)` is a convex combination of fixed elements of `A`.
- *Mirror image.* Conjugate the copying map and `L` with `m`. This replaces `A` by `A'` and `u` by `u^(-1)`. []

*The border is sharp.* By `every-rational-copying-exponent-in-0-1-occurs`, for rational `q > 1` the group `A_q` has finite abelianization and `p(N) <= C N^(1/q)`, and it contains a translation of length 1 of `L^q`. This translation has drift 1, so there are no almost fixed points. For the generating set used there, `q = a/b` and `N = 2^k` with `a | k`, the function generator is copied for exactly `N^(1/q)` letters or fewer, and the other generators for `O(k)`. So `p(N) = N^(1/q)` for all large `k` of this kind. []
