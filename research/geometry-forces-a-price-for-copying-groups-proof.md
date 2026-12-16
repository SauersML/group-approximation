---
rg: 2
id: geometry-forces-a-price-for-copying-groups-proof
kind: route
title: "A group with finite abelianization does not move in a direction that it commutes with"
target: geometry-forces-a-price-for-copying-groups
requires: [drift-bounds-the-price-of-separate-copies, cheap-symmetric-copies-kill-matrix-models, brin-groups-nv-are-fp-and-simple]
---

The drift `tau(h)` exists by subadditivity, does not depend on `y`, is at most `d(y,hy)`, is invariant under conjugation in `G`, and `tau(h^k) = |k| tau(h)`. If `g` and `h` commute, `tau(gh) <= tau(g) + tau(h)`. A CAT(0) space may be replaced by its completion.

For a cube complex we use the combinatorial distance `d` of vertices, that is, the number of hyperplanes between them. The CAT(0) distance is at most `d`, and `d` is bounded on a set of vertices if the CAT(0) distance is, because the latter is at least `sqrt(d)`: for the hyperplanes `H_1, ..., H_d` between two vertices let `f_i` be the coordinate across `H_i` on the cubes that `H_i` crosses, and 0 or 1 on the other cubes, according to the side. On each cube the map `(f_1, ..., f_d)` to `[0,1]^d` is a projection to some of the coordinates, up to isometry, so it does not increase lengths, and it sends the two vertices to opposite corners. So positive drift in the CAT(0) metric gives an unbounded orbit for `d`, and "bounded orbit" means the same for both. Let `H` be the set of half-spaces that contain a fixed vertex `y`, and `l(g) = |gH - H| + |H - gH| = 2 d(y,gy)`. In the case of cube complexes `tau` is the drift computed with `l`, and `l(g)` replaces `d(y,gy)` everywhere, also in Section 0.

Fix a copying map `(g_i, T, D)` with `N` copies and `h` in `A` with `t = tau(h) > 0`. Put `h_i = g_i h g_i^(-1)` for `1 <= i <= N`, `h_0 = T(h)` and `A_0 = T(A)`. So `D(h) = h_1 ... h_N h_0`, the `h_i` commute, `tau(h_i) = t` for `i >= 1`, and each of `A_0, ..., A_N` is a quotient of `A`, so it has finite abelianization.

## 0. From drift to price

**Prices multiply.** `p(MN) <= p(M) p(N)`. Let `D` and `E` be copying maps with elements `g_i` and `h_j` and corrections `T` and `U`. Then `D(E(a))` is the product of the `(g_i h_j) a (g_i h_j)^(-1)` over all `i, j` and of `T'(a) = prod_i g_i U(a) g_i^(-1) . T(E(a))`. The groups `g_i h_j A h_j^(-1) g_i^(-1)` lie in `g_i A g_i^(-1)`. They commute for different `i`, and for equal `i` and different `j`; `T'` is a homomorphism whose image commutes with all of them. So `D E` is a copying map with `MN` copies, and `|D(E(s))|_S <= max_(s') |D(s')|_S . |E(s)|_S`.
Also `p(N) <= p(N+1)`: put the last copy into the correction.

**No constants.** Suppose that there are `c > 0` and `r > 0` with `tau(D(h)) >= c N^r` for all copying maps, with `N` copies, for all `N`. Let `L = max d(y,sy)` over `s` in `S`. Then `c N^r <= L |D(h)|_S <= L |h|_S p(N)`, so `p(N) >= c' N^r` with `c'` independent of `N`. Hence `p(N)^k >= p(N^k) >= c' N^(rk)` for all `k`, and `k -> infinity` gives `p(N) >= N^r`.

So it remains to bound `tau(D(h))` from below.

## 1. The homomorphism of a moving element

**Lemma 1.** Let `w` be in `G` with `tau(w) > 0`, and let `C(w)` be its centralizer. In each of the cases 1, 2 and 4 there is a homomorphism `chi : C(w) -> R` with `chi(w) = tau(w)` and `chi(c) <= tau(c)` for all `c` in `C(w)`.

*Proof.* It is enough to have `chi(c) <= d(y,cy)`: apply this to `c^n` and divide by `n`.

*CAT(0) spaces.* By the theorem of Karlsson and Margulis (*A multiplicative ergodic theorem and nonpositively curved spaces*, Comm. Math. Phys. 208 (1999), 107-123) there is a geodesic ray `gamma` from `y` with `d(w^n y, gamma(tau(w) n)) = o(n)`. Let `c` be in `C(w)`. Since `w^n c y = c w^n y`, the rays `gamma` and `c gamma` satisfy `d(gamma(s), c gamma(s)) <= d(y,cy) + o(s)`. This distance is a convex function of `s`, so it is bounded. So `c` fixes the end point of `gamma`. Let `b(z) = lim (d(z,gamma(s)) - s)` be the Busemann function. Then `b(cz) - b(cz') = b(z) - b(z')` for `c` in `C(w)`, so `chi(c) = b(y) - b(cy)` is a homomorphism, and it is at most `d(y,cy)`. Since `b(gamma(s)) = -s`, we get `chi(w) = chi(w^n)/n = -b(w^n y)/n -> tau(w)`.

*`L^q`.* Regard the space as a real Banach space, and let functionals be real. Let `c` act by `xi -> pi(c) xi + b(c)`. As in Lemma 3 of the route of `drift-bounds-the-price-of-separate-copies`, `beta(w) = lim b(w^n)/n` exists by the mean ergodic theorem, `||beta(w)|| = tau(w)`, and `pi(c) beta(w) = beta(w)` for `c` in `C(w)`: divide `b(w^n) + pi(w^n) b(c) = b(c) + pi(c) b(w^n)` by `n`. Let `f` be the functional of norm 1 with `f(beta(w)) = ||beta(w)||`. It is unique, because the dual space is strictly convex. So `f(pi(c) xi) = f(xi)` for `c` in `C(w)`. Hence `chi(c) = f(b(c))` is a homomorphism with `chi(c) <= ||b(c)||`, and `chi(w) = f(b(w^n))/n -> f(beta(w)) = tau(w)`.

*Cube complexes.* Let `O` be an infinite orbit of `<w>` on the set of half-spaces. As `wH` and `H` differ by a finite set, `{k : w^k x in H}`, for `x` in `O`, is up to a finite set empty, everything, or a half-line. Call `O` an *end orbit* of `w` in the last case; put `e(O) = -1` if the half-line goes to `+infinity`, and `e(O) = 1` otherwise. Let `E(w)` be the set of end orbits. It is finite, since each of them meets the difference of `wH` and `H`. All orbits together contribute to `l(w^n)` the number `n |E(w)|` up to a bounded error:
only finitely many orbits contribute at all, and those that are not end orbits contribute a bounded amount. So `tau(w) = |E(w)|`, and `w` has bounded orbits if and only if `tau(w) = 0`.
Elements of `C(w)` permute the orbits of `w`. Since `cH` and `H` differ by a finite set, they permute `E(w)` and preserve `e`. Put `chi(c) = sum_(O in E(w)) e(O) (|O ∩ (cH - H)| - |O ∩ (H - cH)|)`. For sets `P, P'` that differ from `H` by finite sets the number `|O ∩ (P - P')| - |O ∩ (P' - P)|` is additive along chains `P, P', P''`, and applying `c` to `P`, `P'` and `O` does not change it. So `chi` is a homomorphism. It is at most `l(c)`. For `c = w` every end orbit contributes 1. []

**Lemma 2 (leaving out copies).** Let `J` be a subset of `{0,...,N}`, `n_i` integers, `u = prod_(i in J) h_i^(n_i)` and `u' = prod_(i=0..N) h_i^(n_i)`. Then `tau(u) <= tau(u')`.

*Proof.* By induction it is enough to add one factor: let `j` be outside `J`; we show `tau(u) <= tau(u h_j^n)`. Suppose `tau(u) > 0`. The group `A_j` commutes with `u`, so it lies in `C(u)`. It has finite abelianization, so the homomorphism `chi` of Lemma 1 for `w = u` vanishes on `A_j`. Hence `tau(u h_j^n) >= chi(u h_j^n) = chi(u) = tau(u)`. []

## 2. CAT(0) spaces

By Lemma 2 of the route of `drift-bounds-the-price-of-separate-copies`, `tau^2` is a quadratic form on the abelian group generated by the `h_i`. Let `B` be its bilinear form, and let `i != j`. By Lemma 2, `tau(h_i^m h_j^n)^2 >= tau(h_i^m)^2`, so `2 m n B(h_i,h_j) + n^2 tau(h_j)^2 >= 0` for all integers `m, n`. Take `n = 1` and `n = -1` and let `m` be large. So `B(h_i,h_j) = 0`, and

    tau(D(h))^2 = N t^2 + tau(T(h))^2 >= N t^2.

With Section 0 this proves 2.

**Finite rank.** By the same computation `tau(h_1^(m_1) ... h_N^(m_N)) = t |m|` for `m` in `Z^N`, with the Euclidean norm. Consider the asymptotic cone of `Y` with base point `y` and scales `k -> infinity`. For `v` in `R^N` let `k v` be rounded to an integer vector, and let `P(v)` be the point of the cone given by the sequence `h^([kv]) y`, where `h^m = h_1^(m_1) ... h_N^(m_N)`. The distance of `P(v)` and `P(v')` is the limit of `d(y, h^(m) y)/k` with `m = [kv'] - [kv]`. We have `d(y,h^m y) >= t |m|`.
On the other hand, for a rational vector `v = m_0/r` the numbers `d(y,h^(j m_0) y)/j` converge to `t |m_0|`, and `d(y,h^m y)` changes by at most a constant times the change of `m`. Every direction is close to one of finitely many rational ones, so `d(y,h^m y) <= t |m| + o(|m|)`. Hence `P` is an isometric embedding of a Euclidean space of dimension `N`, up to the factor `t`. By the definition of Caprace and Lytchak (arXiv:0810.2895) every asymptotic cone of a space of telescopic dimension `n` has geometric dimension at most `n`. The geometric dimension is at least the topological dimension of every compact subset (B. Kleiner, *The local structure of length spaces with curvature bounded above*, Math. Z. 231 (1999), 409-456), so `N <= n`. If `p(2)` were finite, Section 0 would give `p(2^m) <= p(2)^m` for all `m`, a contradiction. For this part `A` need not be finitely generated: composing copying maps is enough.

## 3. `L^q`

Let `v_i = beta(h_i)`. By Lemma 3 of the cited route `beta` is a homomorphism on the group generated by the `h_i`, and `tau = ||beta||` there. Let `eps_i = ±1`. By Lemma 2, leaving out all copies with `eps_i = -1`, or all with `eps_i = 1`, and `h_0`, does not increase `tau(D(h))`. So

    || sum_(i>=1) eps_i v_i ||  <=  || sum_(eps_i = 1) v_i || + || sum_(eps_i = -1) v_i ||  <=  2 tau(D(h)).

Take the mean over all signs. `L^q` has cotype `r = max(2,q)`, so the mean of the left side is at least `c (sum_(i>=1) ||v_i||^r)^(1/r) = c t N^(1/r)`. With Section 0 this proves 4.

## 4. Cube complexes

Now `t = |E(h)|` is a positive integer. For `i >= 1` let `Y_i` be the union of the `t` end orbits of `h_i`. It is invariant under `C(h_i)`, so all `A_j`, `j != i`, act on it, and they commute with `h_i`. The set `Y_i` consists of `t` copies of `Z`, shifted by `h_i`. The permutations of `Y_i` that commute with `h_i` form the group `Z^t ⋊ Sym(t)`, which is a group of `t x t` matrices over the field `Q(x)`: permutation matrices whose entries 1 are replaced by powers of `x`.

**Few copies disturb a given one.** *For each `i >= 1` there are at most `t^2` indices `j != i`, `j >= 1`, such that `h_j` has infinite order on `Y_i`.* For such a `j` the image of `A_j` in the matrix group is infinite. If it were abelian, it would be finite, as a quotient of `A_j`. So it is not abelian. The images for different `j` commute with each other. But a matrix group of size `t` contains at most `t^2` nonabelian subgroups that commute with each other: let `R_k` be the algebra spanned by the group that the first `k` of them generate. If `R_(k+1) = R_k`, the subgroup number `k+1` lies in `R_k`, whose elements commute with it, so it is abelian. So the dimensions of the `R_k` increase strictly.

Draw an arrow from `i` to each such `j`. The graph on `{1,...,N}` has at most `t^2` arrows from each vertex. So every set of vertices contains one with at most `2 t^2` neighbours, and the graph can be coloured with `2 t^2 + 1` colours. Let `I` be the largest colour class; it has at least `N/(2t^2+1)` elements and no arrows inside.

**The copies in `I` add up.** Let `m >= 1` be such that `h_j^m` is the identity on `Y_i` for all different `i, j` in `I`. The sets `Y_i`, `i` in `I`, are disjoint, since `h_j` has only infinite orbits on `Y_j` and only finite ones on `Y_i`. Let `u` be the product of the `h_i`, `i` in `I`. On `Y_i` the element `u^m` is `h_i^m`, for which each end orbit of `h_i` splits into `m` end orbits. So `m tau(u) = |E(u^m)| >= |I| m t`. By Lemma 2, `tau(D(h)) >= tau(u) >= |I| t >= N t/(2t^2+1)`. With Section 0 this proves 1.

## 5. The examples

- *`V`.* Farley's action is proper (*Actions of picture groups on CAT(0) cubical complexes*, Geom. Dedicata 110 (2005), 221-242), so elements of infinite order have unbounded orbits. The group `A` is isomorphic to `V`, which is finitely generated and simple. For the upper bound let `R` be the cylinder of the word `r`. Let `c` in `A` map `r1x` to `r11x`, `r01x` to `r10x` and `r00x` to `r0x`, and let `g` in `V` map `R` onto the cylinder of `r10`. Then the sets `c^i g R`, `i >= 0`, are the cylinders of `r 1^(i+1) 0`, which are disjoint subsets of `R`. With `s_0 = g s g^(-1)` and `g_i = c^(i-1) g`, `D(s) = (s_0 c)^N c^(-N)`, which has length `O(N)`.
- *`2V`.* The group `A` is isomorphic to `2V`, which is finitely generated and simple, so its abelianization is trivial. Since `C k < 2^(k/2)` for large `k`, the certificates apply. Drift and boundedness of orbits do not change under conjugation.
- *`Z x B`.* Let `(g_i, T, D)` be a copying map for `B` in `2V`. For `A = Z x B` use the elements `(0,g_i)` and the correction `(z,b) -> ((1-N) z, T(b))`. The conditions hold because `Z` is central. The copying map is `(z,b) -> (z, D(b))`.

**The certificates.** They are the contrapositives of 1, 2 and 3. In the third, the two conjugates give a copying map with `T = 1`, so `p(2)` is finite; if some element of `A` had positive drift, this would contradict 3. []
