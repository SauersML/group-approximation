---
rg: 2
id: loch-ness-monster-group-has-index-two-subgroups-proof
kind: route
title: "Count k patterns in the k-th ring modulo 2; every product spoils at most six of them"
target: loch-ness-monster-group-has-index-two-subgroups
requires: []
---

`L` is the surface of infinite genus with one end and without boundary, `p` a point of `L`, `L* = L - {p}`, and `H = Map(L*)`. For every surface `S` in this proof `Map(S)` is the group of the homeomorphisms of `S` that preserve the orientation, up to isotopy. `F_2` is the field with two elements. For a vector `w` over `F_2` let `|w|` be the number of its nonzero coordinates. Subsurfaces and curves are taken up to isotopy.

**Plan.** In `L*` we choose disjoint rings `B_1, B_2, ...` around `p` that go to the end. For each `k` we construct a map `Q^k : H -> F_2^k` with `|Q^k(ab) - Q^k(a) - Q^k(b)| <= 6` for all `a, b`, and an element `f_k` supported in `B_k` with `Q^k(f_k) = (1,...,1)`. Modulo vectors of bounded support the `Q^k` together are a homomorphism, and the infinite product of the `f_k` is not in its kernel.

## 1. The rings

Choose compact subsurfaces `D_1 < D_2 < ...` of `L` with union `L`, each with one boundary circle and in the interior of the next, with `p` in the interior of `D_1`, with `D_1` of positive genus, and with strictly increasing genus. Let `B_k` be `D_(2k)` minus the interior of `D_(2k-1)`. It is compact, has positive genus and two boundary circles. The `B_k` are disjoint and leave every compact set.

Fix `k` and write `B = B_k`. Let `YY` be the set of all `gB`, `g in H`. For `Y = gB` let `Y_-` and `Y_+` be the compact subsurfaces `g D_(2k-1)` and `g D_(2k)` of `L`. They contain `p`, and their genera are numbers `a < b` that do not depend on `g`.

**Lemma 1.** *If `Y` and `Y'` in `YY` are different, then `dY'` cannot be moved by an isotopy of `L*` out of the interior of `Y`.*

*Proof.* Otherwise `Y` lies, after an isotopy, in one of the three parts into which `dY'` cuts `L*`: the inside of `Y'_-`, or `Y'`, or the outside of `Y'_+`. In the first case `Y_+` is contained in `Y'_-` (the complement of `Y'_-` is connected, not compact and disjoint from `dY_+`), so `b <= a`, a contradiction. In the third case `Y'_+` is connected, contains `p` and is disjoint from `dY_-`, so `Y'_+` is contained in `Y_-`, and again `b <= a`. In the second case `Y'_-` is contained in `Y_-` in the same way; both have genus `a` and one boundary circle, and `p` lies in both, so between them is an annulus without `p`, and `dY_-` is isotopic to `dY'_-`. In the same way `dY_+` is isotopic to `dY'_+`. So `Y = Y'`. QED

## 2. Quasi-lines and their projections

Let `C(Y)` be the curve graph of `Y`; it is hyperbolic (Masur and Minsky). Let `Gamma` be the group of mapping classes of the interior of `B` that preserve each of the two ends. An element of `H` that maps `B` to itself induces an element of `Gamma`, since `a` is different from `b`. `Gamma` acts acylindrically on `C(B)` (Bowditch), and pseudo-Anosov elements are loxodromic.

Put `n = k`. Choose pseudo-Anosov elements `phi_0, ..., phi_n` of `Map(B)`, boundary fixed pointwise, such that for `i != j` no nontrivial power of `phi_i` is conjugate in `Gamma` to a power of `phi_j`. This is possible, since an acylindrically hyperbolic group has infinitely many loxodromic elements that are pairwise not commensurable in this sense. Let `E_i` be the largest virtually cyclic subgroup of `Gamma` that contains `phi_i`. Fix a vertex `v` of `C(B)`, and let `A_i = E_i v`. This is a quasi-line in `C(B)`, preserved by `phi_i`.

Let `AA` be the set of all `h A_i`, `h in H`, `0 <= i <= n`; here `h A_i` is a subset of `C(hB)`, and we regard it as a pair (surface, subset). For `W in AA` let `s(W) in YY` be the surface with `W` in `C(s(W))`. The group `H` acts on `AA`.

*The orbits `H A_0, ..., H A_n` are disjoint.* If `h A_j = A_i`, then `h` induces an element of `Gamma` that carries `A_j` to `A_i`. The elements of `Gamma` that preserve `A_i` form a virtually cyclic group, by acylindricity. It contains `phi_i` and a conjugate of `phi_j`. So `i = j`.

**Projections.** For `W != X` in `AA` define a subset `pi_W(X)` of `W`: the set of points of `W` that are nearest to a point of `X`, if `s(X) = s(W)`; and the set of points of `W` nearest to a point of the subsurface projection of `ds(X)` to `C(s(W))`, if `s(X) != s(W)`. The second is not empty by Lemma 1. These definitions are equivariant under `H`. Let `d_W(X,Z)` be the diameter of `pi_W(X) u pi_W(Z)`.

**Lemma 2.** *For some constant `theta` (which depends on `k`) and all pairwise different `X, Y, Z in AA`:*
- *(P0) `d_Y(X,X) <= theta`;*
- *(P1) if `d_Y(X,Z) > theta` then `d_X(Y,Z) <= theta`;*
- *(P2) only finitely many `W` satisfy `d_W(X,Z) > theta`.*

This is the standard example of the projection axioms of Bestvina, Bromberg and Fujiwara. We recall why it holds.

*(P0).* If `s(X) != s(Y)`, the subsurface projection has bounded diameter, and the nearest point projection to a quasi-line is coarsely Lipschitz. If `s(X) = s(Y)`, then `X` and `Y` are translates of the finitely many quasi-lines `A_i` under `Gamma`. If their projections were not bounded by a common constant, then two different translates would run close to each other for an arbitrarily long time. By acylindricity they would have the same virtually cyclic stabilizer, so they would be `gA_i` and `gg'A_i` with `g'` in the normalizer of `E_i`, which is `E_i`. But then they are equal. (Dahmani, Guirardel and Osin, [arXiv:1111.7048](https://arxiv.org/abs/1111.7048), Lemma 6.5 to Theorem 6.8.)

*(P1).* If `s(X) = s(Y) = s(Z)`, this is the standard property of quasi-lines with bounded projections in a hyperbolic space: if `Z` and `X` have distant projections to `Y`, then every geodesic from `Z` to `X` passes near `pi_Y(X)`, so `pi_X(Z)` is near `pi_X(Y)`. The same argument works if `s(X) = s(Y) != s(Z)`, with the bounded projection of `ds(Z)` in place of `Z`. If `s(Y) = s(Z) != s(X)`, then `pi_X(Y) = pi_X(Z)` and the conclusion holds by (P0). If `s(X) = s(Z) != s(Y)`, then `pi_Y(X) = pi_Y(Z)` and the assumption does not hold. If all three surfaces are different, this is Behrstock's inequality for the overlapping surfaces `s(X), s(Y), s(Z)` (Lemma 1), and nearest point projections are coarsely Lipschitz.

*(P2).* First, only finitely many surfaces `s(W)` occur. The surfaces `s(X)` and `s(Z)` themselves are only two. If `s(X) = s(Z)`, then `s(W) = s(X)` by (P0). Otherwise let `x = ds(X)` and `z = ds(Z)`, and let `Y = s(W)` be different from `s(X)` and `s(Z)`. Suppose that the projections of `x` and `z` to `C(Y)` have a distance larger than a certain universal constant. Put `x`, `z` and `dY` in minimal position. Then `i(x,dY) <= 2 i(x,z)`: otherwise `x` has more arcs in `Y` than points on `z`, one of these arcs misses `z`, and the two projections are close to each other. In the same way `i(z,dY) <= 2 i(x,z)`. Let `K` be the compact surface that is filled by `x u z`. (If a complementary piece is a disc around `p`, then `dK` has a circle around `p`; it can be moved out of `Y`, and nothing changes.) If `dK` cannot be moved out of the interior of `Y`, then the projections of `x` and `z` are both close to that of `dK`, a contradiction. So `Y` lies in `K`, because `x` cannot be moved out of `Y`. And in `K` only finitely many multicurves `dY` have bounded intersection numbers with `x` and `z`. The constant is universal; so it does not depend on `X` and `Z`, as it must be. (In print: Bestvina, Bromberg and Fujiwara, *Constructing group actions on quasi-trees*, [arXiv:1006.1939](https://arxiv.org/abs/1006.1939), Lemma 5.3, for surfaces of finite type; Domat, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929), Lemma 3.8, for infinite type.) Second, for a fixed surface `Y` only finitely many translates `W` in `C(Y)` satisfy `d_W(X,Z) > theta`. Take points `q` and `q'` in `X` and `Z` (or in the projections of their boundaries). Then each such `W` runs near a long subsegment of a fixed geodesic from `q` to `q'`. If there were infinitely many, then infinitely many of them would be `g_m A_i` with one `i` and run near the same subsegment. After changing `g_m` by elements of `E_i`, all `g_m^-1` would carry the first end of this subsegment near `v` and the second end near a point of `A_i` in bounded distance from `v`. There are only finitely many such points, because `phi_i` has finite index in `E_i` and so `A_i` is a finite union of orbits of `phi_i`; so we may assume that it is always the same point. So infinitely many elements `g_m g_1^-1` would move both ends of a long segment by a bounded amount. This contradicts acylindricity. QED

**Exact projections.** By Bestvina, Bromberg, Fujiwara and Sisto, *Acylindrical actions on projection complexes*, [arXiv:1711.08722](https://arxiv.org/abs/1711.08722), Theorem 4.1 and Lemma 4.13, one can change the sets `pi_W(X)` by a bounded amount, equivariantly under `H`, such that with a larger constant (11 times the old one), again called `theta`, and `d_W(X,Z)` the diameter of the union of the new sets, we have for pairwise different `W, X, Z` (the axioms (P3) and (P4) of that paper, symmetry and the triangle inequality, hold because `d_W` is the diameter of a union of nonempty sets):

- (S1) if `d_W(X,Z) > theta`, then `pi_Z(X) = pi_Z(W)`, as sets;
- (S2) `d_W(X,X) <= theta`;
- (S3) for given `X, Z` only finitely many `W` satisfy `d_W(X,Z) > theta`.

From now on `pi_W` and `d_W` are the new ones.

## 3. At most six bad places in a triangle

**Order.** Let `X, Y in AA`, and let `W != W'` be different from `X` and `Y`, with `d_W(X,Y) > 2 theta` and `d_(W')(X,Y) > 2 theta`. By the triangle inequality `d_W(X,W') > theta` or `d_W(W',Y) > theta`.

- In the first case `pi_(W')(X) = pi_(W')(W)` by (S1). Hence `d_(W')(W,Y) = d_(W')(X,Y) > theta`, and by (S1) `pi_W(W') = pi_W(Y)`. We write `W -> W'`.
- In the second case, in the same way, `pi_(W')(Y) = pi_(W')(W)` and `pi_W(W') = pi_W(X)`. This is `W' -> W`.

So for each two such `W, W'` at least one of `W -> W'`, `W' -> W` holds (with respect to the pair `X, Y`).

**Lemma 3.** *Let `X, Y, Z in AA`. Call `W`, different from `X, Y, Z`, bad if the sets `pi_W(X), pi_W(Y), pi_W(Z)` are pairwise different and at least one of `d_W(X,Y), d_W(Y,Z), d_W(X,Z)` is larger than `2 theta`. There are at most 6 bad `W`.*

*Proof.* It is enough to show that at most 2 bad `W` satisfy `d_W(X,Y) > 2 theta`. Let `W` be one of them.

- Suppose `d_W(Z,Y) > theta`. If `W -> W'`, then `pi_W(W') = pi_W(Y)`, so `d_W(Z,W') > theta`, and by (S1) `pi_(W')(Z) = pi_(W')(W) = pi_(W')(X)`. So `W'` is not bad.
- Otherwise `d_W(Z,X) > theta`. If `W' -> W`, then `pi_W(W') = pi_W(X)`, so `d_W(Z,W') > theta`, and `pi_(W')(Z) = pi_(W')(W) = pi_(W')(Y)`. So `W'` is not bad.

So for each bad `W` of this kind there is no bad `W'` with `W -> W'`, or there is no bad `W'` with `W' -> W`. Three bad ones are impossible: among three points, with an arrow between each two, some point has an arrow that goes out and an arrow that comes in. QED

## 4. Counting patterns

Put `A_(n+1) = A_0`. Let `R >= 2 theta` be a number that is at least as large as all `d_W(A_(i-1), A_i)` for `1 <= i <= n+1` and `W` in `AA` different from both; it exists by (S3). For `1 <= i <= n` choose `m_i > 0` such that

    l_i = d_(A_i)(A_(i-1), phi_i^(m_i) A_(i+1)) > R.

This is possible, because `phi_i` preserves `A_i` and `pi_(A_i)(phi_i^m A_(i+1)) = phi_i^m pi_(A_i)(A_(i+1))` goes to infinity with `m`. Let

    S_i = pi_(A_i)(A_(i-1)),   T_i = pi_(A_i)(phi_i^(m_i) A_(i+1)),   f = phi_1^(m_1) phi_2^(m_2) ... phi_n^(m_n).

`f` is in `Map(B)`, and we extend it by the identity to `L*`.

**The pattern.** For `W in H A_i`, `1 <= i <= n`, and subsets `S, T` of `W` let `r_W(S,T) = 1 in F_2` if there is `g in H` with `W = g A_i` and `{S,T} = {g S_i, g T_i}`, and `r_W(S,T) = 0` otherwise. Then

- `r_W(S,T) = r_W(T,S)`, and `r_(gW)(gS,gT) = r_W(S,T)` for `g in H`;
- if `r_W(S,T) = 1`, then the diameter of `S u T` is `l_i > R`; so `r_W(pi_W(X), pi_W(X)) = 0` for all `X`, by (S2).

Define `Q = (Q_1, ..., Q_n) : H -> F_2^n` by

    Q_i(h) = sum over W in H A_i of r_W( pi_W(A_0), pi_W(h A_0) ).

`W` is never `A_0` or `h A_0`, since the orbits are disjoint. The sum is finite by (S3).

**Lemma 4.** *`|Q(ab) - Q(a) - Q(b)| <= 6` for all `a, b in H`.*

*Proof.* Let `X = A_0`, `Y = a A_0`, `Z = ab A_0`. By equivariance `Q_i(b)` is the sum over `W in H A_i` of `r_W(pi_W(Y), pi_W(Z))`. So the `i`-th coordinate of `Q(ab) - Q(a) - Q(b)` is the sum over `W in H A_i` of

    r_W(pi_W(X), pi_W(Z)) + r_W(pi_W(X), pi_W(Y)) + r_W(pi_W(Y), pi_W(Z)).

If two of the three sets are equal, one term is 0 and the other two are equal, so this is 0 in `F_2`. If it is not 0, then the sets are pairwise different, and one of the three distances is larger than `R >= 2 theta`; so `W` is bad. By Lemma 3 this happens for at most 6 elements `W`, for all `i` together. QED

**Lemma 5.** *`Q(f) = (1, 1, ..., 1)`.*

*Proof.* Let `u_j = phi_1^(m_1) ... phi_j^(m_j)`, `u_0 = 1`. Put `X_j = u_j A_j` for `0 <= j <= n` and `X_(n+1) = u_n A_0 = f A_0`. Since `phi_j A_j = A_j`, also `X_j = u_(j-1) A_j` for `j >= 1`. So

- (i) `(X_j, X_(j+1)) = u_j (A_j, A_(j+1))` for `0 <= j <= n`;
- (ii) `(X_(j-1), X_j, X_(j+1)) = u_(j-1) (A_(j-1), A_j, phi_j^(m_j) A_(j+1))` for `1 <= j <= n`. So `pi_(X_j)(X_(j-1)) = u_(j-1) S_j`, `pi_(X_j)(X_(j+1)) = u_(j-1) T_j`, and `d_(X_j)(X_(j-1), X_(j+1)) = l_j > R`.

*Claim: for `1 <= j <= n` and `0 <= i < j` we have `X_i != X_j` and `pi_(X_j)(X_i) = pi_(X_j)(X_(j-1))`.* Induction on `j - i`. For `j - i = 1` there is nothing to prove. Let `j - i >= 2`. By induction `X_i != X_(j-1)` and `pi_(X_(j-1))(X_i) = pi_(X_(j-1))(X_(j-2))`. So `d_(X_(j-1))(X_i, X_j) = l_(j-1) > theta`. Hence `X_i != X_j` by (S2), and `pi_(X_j)(X_i) = pi_(X_j)(X_(j-1))` by (S1). In the same way `X_i != X_j` and `pi_(X_j)(X_i) = pi_(X_j)(X_(j+1))` for `j < i <= n+1`.

So for `1 <= j <= n` we have `pi_(X_j)(A_0) = u_(j-1) S_j` and `pi_(X_j)(f A_0) = u_(j-1) T_j`, and the term of `W = X_j` in `Q_j(f)` is 1.

It remains to show that no other `W in H A_i` contributes to `Q_i(f)`. Suppose `W != X_i` does. Then `d_W(X_0, X_(n+1)) = l_i > R >= 2 theta`, and `W` is none of the `X_j`, since the other `X_j` are in other orbits. Also `d_(X_j)(X_0, X_(n+1)) = l_j > 2 theta` for `1 <= j <= n`. So section 3 applies with `X = X_0` and `Y = X_(n+1)`, to `W` and each `X_j`. If `X_j -> W`, then `pi_W(X_0) = pi_W(X_j)`. If `W -> X_j`, then `pi_W(X_(n+1)) = pi_W(X_j)`. Let `j` be the largest index in `{1, ..., n}` with `X_j -> W`, and `j = 0` if there is none. Then `pi_W(X_0) = pi_W(X_j)`. And `pi_W(X_(n+1)) = pi_W(X_(j+1))`: for `j = n` this is trivial, and for `j < n` we have `W -> X_(j+1)`. By (i) and the choice of `R`

    l_i = d_W(X_0, X_(n+1)) = d_W(X_j, X_(j+1)) = d_(u_j^-1 W)(A_j, A_(j+1)) <= R,

a contradiction. QED

## 5. All rings together

For every `k >= 1` we now have `Q^k : H -> F_2^k` and `f_k in Map(B_k)`. Let `P` be the product of all `F_2^k`, `k >= 1`, and `N` the subspace of all `(w_k)` for which `|w_k|` is bounded. By Lemma 4

    q : H -> V = P/N,   q(h) = (Q^k(h))_k mod N,

is a homomorphism. The number 6 does not depend on `k`, and this is what makes it work.

For a set `I` of positive integers let `f_I` be the product of all `f_k`, `k in I`. The `B_k` are disjoint and leave every compact set, so this is a homeomorphism of `L*`. For fixed `k` the element `f_I` is `f_k g` or `g`, according to whether `k in I` or not, where `g` is the identity on `B_k`. So `g` acts trivially on `C(B_k)`, and `g A_0 = A_0` for the quasi-line `A_0` of level `k`. Hence `f_I A_0` is `f_k A_0` or `A_0`, and

    Q^k(f_I) = (1, ..., 1) for k in I,   Q^k(f_I) = 0 for k not in I.

If `I` is infinite, then `q(f_I) != 0`. So there is a linear map `lambda : V -> F_2` with `lambda(q(f_I)) = 1`, and `chi = lambda q : H -> F_2` is a surjective homomorphism.

**How many.** There are `2^(aleph_0)` infinite sets `I` of integers such that any two have finite intersection. The vectors `q(f_I)` for these sets are linearly independent: in a finite sum, the coordinates with `k` in one of the sets and outside the others are not of bounded support. So `q(H)` has dimension at least `2^(aleph_0)`, and there are at least `2^(2^(aleph_0))` different homomorphisms `lambda q`. There are not more, because `H` has `2^(aleph_0)` elements.

## 6. From `L*` to `L`

By the Birman exact sequence the kernel of `H = Map(L*) -> Map(L)`, which forgets `p`, is `pi_1(L,p)`, acting by pushing `p` around loops. We show that every homomorphism `chi : H -> F_2` is trivial on it. The group `pi_1(L,p)` is generated by simple loops that do not separate `L`, since every loop lies in a compact subsurface of positive genus with one boundary circle, and there the standard generators are of this kind. The push along such a loop is `T_c T_(c')^-1`, where `c` and `c'` are the two boundary curves of an annulus around the loop. Both do not separate `L*`. So some homeomorphism `u` of `L*` that preserves the orientation maps `c` to `c'`. Indeed, cut `L*` along `c`, and cut it along `c'`. Both times the result is a connected orientable surface of infinite genus with one end that is not planar, one puncture and two boundary circles. By the classification of surfaces there is a homeomorphism between the two. It can be chosen to preserve the orientation, since such a surface has a homeomorphism to itself that reverses the orientation and maps each boundary circle to itself. After an isotopy near the boundary it fits together along the circles and gives `u`. So `u` is in `H`, and it conjugates `T_c` to `T_(c')`, and `chi(T_c) = chi(T_(c'))`. So `chi` is trivial on the push.

Hence every `chi` from section 5 induces a surjective homomorphism `Map(L) -> F_2`, and its kernel has index 2. Different `chi` give different kernels. QED

**Compact support.** If `h in H` has compact support, then it is the identity on `B_k` for large `k`, so `Q^k(h) = 0` for large `k`, and `q(h) = 0`. Mapping classes with compact support are dense in `Map(L)` (Patel and Vlamis, [arXiv:1703.02665](https://arxiv.org/abs/1703.02665), Theorem 4). So the subgroups of index 2 found here are dense, and none of them is open or closed.
