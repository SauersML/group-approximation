---
rg: 2
id: central-extensions-qi-iff-classes-agree-up-to-scale-proof
kind: route
title: "A map between two extensions must follow the lattices, the lattices keep the central direction, and what is left is one number"
target: central-extensions-qi-iff-classes-agree-up-to-scale
requires: []
---

The geometric part follows `every-fg-group-embeds-in-a-qi-rigid-group-proof`; everything is written out again, because here all spaces have one more direction, the lattice is chosen with more care, and the conclusion is sharper. Section 6, the comparison of two extensions by a map over the identity of `G`, is a theorem of K. Whyte, *Coarse bundles*, https://arxiv.org/abs/1006.3347 (2010), Theorem 0.3, for finitely presented groups; it is proved here again for all finitely generated `G`.

**Conventions.** Finitely generated groups carry word metrics. A *coarse embedding* `f` satisfies `r_-(d(x,y)) <= d(f(x),f(y)) <= r_+(d(x,y))` with `r_-(s) -> infinity`; the pair `(r_-, r_+)` is its *control*. A finitely generated subgroup is coarsely embedded, and so are all its cosets, with one common control. "Bounded" means: by a constant that depends on the groups and the controls only. `N_r(Y)` is the `r`-neighbourhood. QI means quasi-isometry.

**External inputs.** (E1) Pansu, Ann. of Math. 129 (1989): for `m >= 2` every QI of the quaternionic hyperbolic space `HH^m` is at finite distance from an isometry. (E2) Borel, Selberg: `Isom(HH^m)` has a torsion-free uniform lattice. (E3) Borel's density theorem. (E4) `asdim(R^n x tree) = n+1` for an unbounded tree with branching everywhere, `asdim(X x R) = dim X + 1` for `X = HH^m`; asdim does not grow under coarse embeddings, and `asdim(A u B) = max`. (E5) Kleiner and Leeb, Publ. IHES 86 (1997), Theorem 1.1.2: for `L, C` there are `L', C', D'` such that for each `(L,C)`-QI `Phi : X x R -> X x R`, `X = HH^m`, there is an `(L',C')`-QI `phi : X -> X` with `d(pr Phi(z), phi(pr z)) <= D'` for all `z`; here `pr` is the projection to `X`. (E6) Kazhdan and Margulis: the covolumes of the lattices in a semisimple Lie group without compact factors have a positive lower bound.

## 0. Holonomy, and two reductions

Let `S` be a finite generating set of `K`, `E_c` the central extension with class `c`, `t` the generator of its central subgroup `Z`, and `s^` in `E_c` a lift of `s`, for each `s` in `S`. A *loop* is a word `w` in `S` and inverses with `w = 1` in `K`. The same word in the lifts is `w^ = t^(h_c(w))`. Conjugate loops, and loops that differ by free reduction, have the same `h_c`, and `h_c(ww') = h_c(w) + h_c(w')`. With other lifts `h_c(w)` changes by `O(|w|)`. If `S'` is another generating set, then rewriting loops in `S'` as loops in `S` changes lengths by a bounded factor and `h_c` by `O(|w|)`. So the relation

`c ~ c'`: there is a real `lambda != 0` with `h_c'(w) - lambda h_c(w) = O(|w|)` for all loops `w`

does not depend on the choices.

*Pulling back.* Let `rho : G -> K` be a homomorphism of finitely generated groups with `K < G` and `rho = id` on `K`. For the extensions `G_c = rho^*E_c` of `G` we have `h_(G_c)(w) = h_c(rho(w))` with the obvious lifts, `rho` does not make words longer if generators of `G` are sent to generators of `K` or to 1, and loops of `K` are loops of `G`. So `c ~ c'` holds over `K` if and only if it holds for the pulled back classes over `G`.

*Reduction.* `K` is a retract of `K x F_2`, and a retract of a retract is a retract. So we may replace `K` by `K x F_2` and assume that `K` is not commutative.

## 1. The lattice and a good free subgroup

Let `X = HH^2`, of dimension 8, `I = Isom(X) = PSp(2,1)`, a connected simple Lie group, and `Gamma < I` a torsion-free uniform lattice. Two isometries of `X` at finite distance are equal, because they agree on the boundary `dX`, a sphere of dimension 7. Fix a point `o` in `X`.

*(1.1) General position.* Call `Z` in `dX` *general* if it does not lie in the boundary of a totally geodesic subspace other than `X`. An isometry that fixes a general set `Z` pointwise is trivial: `Z` has at least 3 points, so the isometry does not translate along a geodesic between two of them and fixes it pointwise; so its fixed set is a totally geodesic subspace that contains these geodesics, and it is `X`. For a suitable number `T >= 2` the set `U_T` of general `T`-tuples in `(dX)^T` is open and not empty. (Not empty: add a point outside the boundary of the smallest totally geodesic subspace spanned so far, until it is `X`. Open: if tuples with proper subspaces `Y_k` converge to a tuple with two different points, the `Y_k` meet a compact set and a subsequence converges to a proper totally geodesic subspace, whose boundary contains the limit.)

*(1.2) Four points.* Let `O` be the set of all `(p,q,r,s)` in `(dX)^4`, pairwise different, such that only the trivial isometry fixes all four. `O` is open: otherwise tuples with nontrivial stabilizers `H_k` converge to a tuple in `O`; the `H_k` are compact and stay in a compact set, because they fix three points; a neighbourhood of 1 in `I` contains no nontrivial subgroup, so there are `g_k` in `H_k` outside this neighbourhood, and a limit of them is not 1 and fixes the limit tuple. `O` is not empty: let `p = infinity`, `q = 0` in the Heisenberg model `dX = {infinity} u (H x Im H)`. The stabilizer of `p, q` consists of the maps `(zeta, v) -> (e^s alpha zeta beta^(-1), e^(2s) beta v beta^(-1))` with unit quaternions `alpha, beta`. Let `r = (zeta, v)`, `s = (zeta', v')` with `zeta != 0` and `v v' != v' v`. If all four are fixed, then `s = 0`, `beta` commutes with `v` and `v'`, so `beta = 1` or `-1`, and `alpha = zeta beta zeta^(-1) = beta`. This is the trivial isometry. Finally `I` is transitive on `dX`, so for each `x` in `dX` there are points of `O` with second coordinate `x`.

*(1.3) Finitely many larger lattices.* There are only finitely many discrete subgroups `Lambda_1 = Gamma, Lambda_2, ..., Lambda_q` of `I` that contain `Gamma`. By (E6) the index `[Lambda : Gamma]` is bounded, so `Gamma` contains a normal subgroup `Delta` of `Lambda` of bounded index. The finitely generated group `Gamma` has only finitely many subgroups `Delta` of bounded index. The normalizer of `Delta` in `I` is closed, its identity component centralizes the discrete group `Delta`, and by (E3) it is trivial. So the normalizer is discrete and contains `Delta` with finite index, and there are finitely many groups between them.

*(1.4) Lemma.* Let `r >= 0` and `s = T(r+1)`. The group `Gamma` has a free subgroup `M` with basis `u_1, ..., u_s`, cut into `r+1` blocks of `T` letters that generate subgroups `A_0, ..., A_r`, such that

- (a) `M` is quasi-convex and malnormal in `Gamma`;
- (b) each limit set `Lim(A_i)` is general;
- (c) if `lambda` lies in a discrete subgroup `Lambda` of `I` that contains `Gamma`, and `lambda Lim(A_0) = Lim(A_j)` for some `j`, then `j = 0` and `lambda` is in `A_0`.

*Proof. The choice.* For a hyperbolic isometry `g` let `g^-, g^+` be its fixed points and `axis(g)` its axis. The pairs `(g^-, g^+)`, `g` in `Gamma`, are dense in `dX x dX`. For one axis `L` and one `Lambda_i` the pairs of ends of the axes `lambda L`, `lambda` in `Lambda_i`, are discrete in the space of pairs of different points. So each open set of pairs contains pairs from infinitely many classes, and we can choose one after another elements `a_1, b_1, ..., a_s, b_s` of `Gamma` such that

- each generates a maximal cyclic subgroup of `Gamma`; as `Gamma` is torsion-free, this is the stabilizer of its axis in `Gamma`;
- if `c, c'` are two different ones of them, then no element of any `Lambda_i` maps `axis(c)` to `axis(c')`: they have different *types*;
- for each block the tuple of the `a_j^+` is in `U_T`, and `(a_1^-, a_1^+, b_1^-, b_1^+)` is in `O`.

Put `u_j = a_j^N b_j^N` with a large `N`.

*Paths.* A reduced word in the `u_j` gives a path in `X` made of geodesic segments `[ho, h a_j^N o]`, `[h a_j^N o, h a_j^N b_j^N o]` and, for inverse letters, the same backwards. Each segment has length between `c_1 N` and `c_2 N`, and it lies in the `R_0`-neighbourhood of an axis, `h axis(a_j)` or `h a_j^N axis(b_j)`; `c_1, c_2, R_0` do not depend on `N`. For fixed `Lambda_i` and `R` the `R`-neighbourhoods of two different axes `lambda axis(c)`, `lambda' axis(c')`, with `lambda, lambda'` in `Lambda_i`, meet in a set of diameter at most `B(R)`: up to `Lambda_i` there are finitely many pairs at distance at most `2R`, and different axes of elements of a discrete group have no common end. Two consecutive segments always belong to axes of different types: `a_j, b_j` inside a letter, `b_j, a_k` for `u_j u_k`, `b_j, b_k` for `u_j u_k^(-1)`, `a_j, a_k` for `u_j^(-1) u_k` with `j != k`, `a_j, b_k` for `u_j^(-1) u_k^(-1)`. So the angles are bounded (the Gromov products at the corners are bounded independently of `N`), and for large `N` all these paths are quasi-geodesics with constants that do not depend on `N`. So `M` is free on the `u_j` and quasi-convex, and `u_j^+ -> a_j^+` as `N -> infinity`. This gives (b), as `U_T` is open.

*Same ends, same axes.* Let `y, y'` in `M` be cyclically reduced, `l(y), l(y')` their periodic paths, `lambda, lambda'` in one `Lambda_i`, and suppose that `lambda l(y)` and `lambda' l(y')` have the same ends in the same order. *Then for large `N` (independent of `y, y', lambda, lambda'`) both paths run along the same axes in the same order and direction.* Each path lies in the `R`-neighbourhood of the other, with `R` independent of `N`. A segment of the first is covered by the `R`-neighbourhoods of boundedly many segments of the second, so one of these covers a part of length proportional to `N`, more than `B(R + R_0)`. So the two segments belong to the same axis. No axis occurs twice on one path: between two visits the path would stay close to it, and the next segment would run along it for more than `B(R + R_0)`; but consecutive axes are different. Two quasi-geodesics with the same ends follow each other monotonically up to a bounded error, and the overlaps have length proportional to `N`. So the order and the direction are the same.

*(a)* Let `x = g y g^(-1)` with `x, y != 1` in `M`, `g` in `Gamma`. Write `x = w x_0 w^(-1)`, `y = v y_0 v^(-1)` with `x_0, y_0` cyclically reduced. The paths `w l(x_0)` and `g v l(y_0)` have the same ends in the same order. Take an axis of some type `a_j` on them. On the first path it is `h axis(a_j)` with `h` in `M`, and `h a_j^N axis(b_j)` is the axis after it if the letter is `u_j`, and the one before it if the letter is `u_j^(-1)`. On the second path it is `h' axis(a_j)` with `h'` in `gM`. The element `h^(-1) h'` of `Gamma` stabilizes `axis(a_j)`, so it is a power of `a_j` and keeps the direction; so the letter has the same sign on both paths, and `h a_j^N axis(b_j) = h' a_j^N axis(b_j)`. So `h^(-1)h'` lies in two maximal cyclic subgroups with different axes, and `h = h'`. So `g` is in `M`.

*(c)* Let `lambda` be in `Lambda = Lambda_i`. The groups `A_0` and `lambda^(-1) A_j lambda` are quasi-convex with the same limit set `Lim(A_0)`, and both lie in its stabilizer in `Lambda`. This stabilizer is discrete and acts on the convex hull of the limit set, on which both groups act cocompactly. So both have finite index in it. Let `y = u_1 u_2`; both letters are in block 0, because `T >= 2`. There is `m >= 1` such that `lambda y^m lambda^(-1)` is in `A_j`, say `= w y_0 w^(-1)` with `w, y_0` in `A_j`, `y_0` cyclically reduced. The paths `lambda l(y)` and `w l(y_0)` have the same ends in the same order. The first runs along `lambda axis(a_1)`, `lambda a_1^N axis(b_1)`, `lambda u_1 axis(a_2)`, `lambda u_1 a_2^N axis(b_2)`, `lambda y axis(a_1)`, .... So on the second there is an axis `lambda axis(a_1) = h axis(a_1)`, with `h` in `A_j`, and its letter is `u_1` or `u_1^(-1)`. In the second case the axis before it has type `b_1`. But on the first path the axis before it has type `b_2`. So the letter is `u_1`. So `u_1` is in block `j`, and `j = 0`. The next axis is `lambda a_1^N axis(b_1) = h a_1^N axis(b_1)`. The directions agree, so `h^(-1) lambda` fixes `a_1^-, a_1^+` and `a_1^N b_1^-, a_1^N b_1^+`, and `a_1^(-N) h^(-1) lambda a_1^N` fixes `a_1^-, a_1^+, b_1^-, b_1^+`. By (1.2) it is trivial, and `lambda = h` is in `A_0`. QED

*(1.5)* In the free group `M = A_0 * ... * A_r` we have: if `A_i n w A_j w^(-1) != 1` with `w` in `M`, then `i = j` and `w` is in `A_i`. As `M` is malnormal, the same is true for all `w` in `Gamma`.

## 2. The group G

Choose different nontrivial elements `k_1, ..., k_r` that generate `K`, such that `k_1 k_2 != k_2 k_1` and `k_3 = k_1 k_2`, and put `k_0 = 1`. Apply (1.4) with this `r`. Let `P`, `Q` be two copies of `Gamma`, and `V = K * P`. The subgroups `k_i P k_i^(-1)` generate their free product in `V`. So `F := <k_i A_i k_i^(-1) : i = 0..r>`, with `A_i < P`, is the free product of these groups. Identify it with `M < Q` by `k_i a k_i^(-1) -> a`, and put

`G := V *_F Q`.

For `a` in `Gamma` we write `a_P`, `a_Q` for the two copies, so `k_i a_P k_i^(-1) = a_Q` for `a` in `A_i`.

`G` is generated by `K, P, Q`. The homomorphism `rho : G -> K` that is the identity on `K` and trivial on `P` and `Q` is well defined, because it is trivial on `F` and on `M`. If `K` is finitely presented, or torsion-free, or has a finite classifying space, then so does `G`, since `F` is free of finite rank.

Let `T_G` be the Bass-Serre tree of `V *_F Q`, with vertices `v0, q0` with stabilizers `V, Q` and the edge `e0` between them, with stabilizer `F`. Let `T_V` be the tree of `K * P`; its vertices are the cosets `vK`, `vP`, and its edges have trivial stabilizers. Let `CC` be the set of all cosets `gP`, `gQ`, `g` in `G`, and `Stab(gP) = gPg^(-1)`, `Stab(gQ) = gQg^(-1)`.

*(2.1)* An element of `F` that fixes a vertex of `T_V` is conjugate in `F` into some `k_j A_j k_j^(-1)`: a cyclically reduced word of length `m >= 2` in the free product `F` is conjugate to a cyclically reduced word of length `2m` in `K * P`. In particular `F n K = 1`. Also `F n k_j P k_j^(-1) = k_j A_j k_j^(-1)`: if `h k_l a k_l^(-1) h^(-1)`, `h` in `F`, `1 != a` in `A_l`, lies in `k_j P k_j^(-1)`, then `k_j^(-1) h k_l` is in `P`, and the normal form of `h` in `K * P` shows `l = j` and that `h` is in `k_j A_j k_j^(-1)`.

*(2.2) `F` is malnormal in `V`.* Let `1 != x` be in `F n vFv^(-1)`, `v` in `V`.

If `x` fixes a vertex of `T_V`, then `x = h k_i a k_i^(-1) h^(-1) = v h' k_j a' k_j^(-1) h'^(-1) v^(-1)` with `h, h'` in `F`, `a` in `A_i`, `a'` in `A_j`. Put `p = k_i^(-1) h^(-1) v h' k_j`. Then `a = p a' p^(-1)`, so `p` is in `P`, by (1.5) `i = j` and `p` is in `A_i`. So `h^(-1) v h' = k_i p k_i^(-1)` is in `F`, and `v` is in `F`.

If `x` fixes no vertex, it has an axis. Let `T_F` be the union of all edges from `fK` to `f k_i P`, `f` in `F`, `i = 0..r`. In `T_F` the neighbours of `fK` are the `f k_i P`, because `F n K = 1`, and the neighbours of `f k_i P` are the `f k_i a k_i^(-1) K`, `a` in `A_i`: if `f' k_l P = f k_i P` with `f'` in `F`, then `h = f^(-1) f'` maps the vertex `k_l P` to `k_i P`, so `h k_l A_l k_l^(-1) h^(-1)` lies in `k_i P k_i^(-1)`, and by the proof of (2.1) `l = i` and `h` is in `k_i A_i k_i^(-1)`. `T_F` is connected, because each generator of `F` in `k_i A_i k_i^(-1)` maps the star of `K` to a star that shares the vertex `k_i P` with it. `F` preserves `T_F`, so this subtree contains the axis of `x`. In the same way `v T_F` contains this axis. Let `f_0K, f_0k_iP, f_0 k_i a k_i^(-1) K` be three consecutive vertices on it, `f_0` in `F`, `1 != a` in `A_i`. In `v T_F` they are `v f'K, v f' k_j P, v f' k_j a' k_j^(-1) K` with `f'` in `F`, `1 != a'` in `A_j`. So `z := f_0^(-1) v f'` is in `K`, and `z k_j P = k_i P` gives `k_i^(-1) z k_j` in `K n P = 1`, so `z k_j = k_i`. The third vertices give `k_i a K = z k_j a' K = k_i a' K`, so `a^(-1) a'` is in `P n K = 1` and `a = a'`. This element is in `A_i n A_j`, so `i = j`, `z = 1`, and `v = f_0 f'^(-1)` is in `F`.

*(2.3)* So `F` is malnormal in `V` and in `Q`, and **a nontrivial element of `G` fixes at most one edge of `T_G`**: if it fixed two, it would fix two edges at one vertex.

*(2.4) Common stabilizers.* Let `C != C'` be in `CC` and `Stab(C) n Stab(C') != 1`. Then one of them is a coset of `P`, the other one of `Q`, and there are `g` in `G` and `j` in `{0..r}` with

`{C, C'} = {g k_j P, g Q}`,  `Stab(C) n Stab(C') = g k_j A_j k_j^(-1) g^(-1)`.

If `C = P`, then `C' = p k_j^(-1) Q` with `p` in `P`, and the intersection is `p (A_j)_P p^(-1)`. If `C = Q`, then `C' = q k_j P` with `q` in `Q`, and the intersection is `q (A_j)_Q q^(-1)`.

*Proof.* Let `x != 1` be in the intersection. If `C = gQ`, `C' = g'Q`, then `x` fixes two vertices at distance at least 2, against (2.3). If `C = gP`, `C' = g'P`, then by (2.3) `gv0 = g'v0`, so `g^(-1)g'` is in `V`, and `P n g^(-1)g'P(g^(-1)g')^(-1) != 1` in the free product `V` gives `C = C'`. So let one of them be a coset of `P` and the other one of `Q`. By (2.3) the two vertices of `T_G` that belong to them are the ends of an edge `g e0`. So the two cosets are `g v P`, with some `v` in `V`, and `gQ`. The element `g^(-1) x g` is in `F n vPv^(-1)`. By (2.1) it is `h k_j a k_j^(-1) h^(-1)` with `h` in `F`, `a` in `A_j`. So `vP = h k_j P`. Replace `g` by `gh`; as `h` is in `Q`, `C' = gQ` stays. So `{C,C'} = {g k_j P, gQ}`, and the intersection is `g (Q n k_j P k_j^(-1)) g^(-1) = g (F n k_j P k_j^(-1)) g^(-1)`, because `Q n V = F`. Use (2.1). If `C = P = g k_j P`, then `g = p k_j^(-1)`, and `k_j^(-1) (k_j A_j k_j^(-1)) k_j = A_j`. If `C = Q = gQ`, then `g = q` is in `Q`. QED

*(2.5)* If `1 != x` is in `g k_j A_j k_j^(-1) g^(-1)`, then `g k_j P` and `gQ` are the only members of `CC` whose stabilizer contains `x`. For any two of them would be as in (2.4), so one is a coset of `P` and one of `Q`, and there are not three.

*(2.6) The cosets of `K`.* For `g` in `G` put `Stab(gK) = gKg^(-1)`. Then `Stab(gK) n Stab(C) = 1` for every `C` in `CC`, and for every coset `C != gK` of `K`. We may assume `g = 1`. Let `1 != x` in `K`. If `x` fixes an edge `v e0`, `v` in `V`, then `v^(-1) x v` is in `F` and fixes a vertex of `T_V`, so `x` is conjugate in `K * P` into `P`, which is impossible. So `v0` is the only vertex of `T_G` that `x` fixes. So `x` is in no `gQg^(-1)`, and if it is in `gPg^(-1)` or `gKg^(-1)`, then `g` is in `V`, and in the free product `V` this is possible only for `gK = K`.

*(2.7) Standard fact.* Let `A, B` be subgroups of a finitely generated group `H`, and `aA, bB` cosets. The group `J = aAa^(-1) n bBb^(-1)` acts on `N_r(aA) n N_r(bB)` from the left with finitely many orbits. (For `x` in this set `x^(-1)aA` and `x^(-1)bB` are cosets that meet the ball of radius `r`; there are finitely many such pairs; if `x, y` have the same pair, then `yx^(-1)` is in `J`.)

## 3. Copies of X x R in an extension of G

Let `c` be in `H^2(K;Z)`, `E = G_c = rho^* E_c`, `pi : E -> G` the projection and `<t> = Z` its kernel. For a subset `Y` of `G` let `Y^` be its preimage in `E`. As `rho` is trivial on `P, Q, F`, we have `P^ = P x Z`, `Q^ = Q x Z`, `F^ = F x Z`; further `K^ = E_c`. These groups, `V^` and `E` are finitely generated. `E` acts on `T_G` and `V^` acts on `T_V` through `pi`; edge stabilizers are conjugates of `F^`, and `Z`. Stabilizers of cosets in `E` are the preimages of those in `G`.

Fix a triangulation of `X^ := X x R` that is invariant under a cocompact group `Gamma x Z`. Its dimension is 9. Chains have coefficients in `Z/2`; *lf* means locally finite. `X^` is uniformly contractible: a cycle of bounded diameter bounds a chain of bounded diameter. An lf 9-cycle is `0` or the sum `[X^]` of all 9-simplices.

*(3.1) `tree x R` does not cut `X^`.* Let `Y` be a set of vertices of `X^` with a coarse embedding `y` into `tree x R`, where the tree has bounded degree. Let the vertices of `X^` be divided into two sets `W+, W-` such that an edge from `W+` to `W-` has both ends in `Y`. Then `W+` or `W-` lies in `N_D(Y)`, where `D` depends only on the control of `y`.

*Proof.* Let `c_0` be the sum of all 9-simplices with a vertex in `W+`, and `S = d c_0`. An 8-simplex of `S` is a face of a simplex with a vertex in `W+` and of one with all vertices in `W-`. So its vertices are in `W-` and have a neighbour in `W+`, so they are in `Y`. Let `X^[Y]` be the full subcomplex on `Y`. The complex `tree x R` is contractible of dimension 2, uniformly. So there is a chain map of bounded control from `C_*(X^[Y])` to `C_*(tree x R)` that is near `y` on vertices, and is `0` in dimensions at least 3; it is a chain map, because the boundary of a 3-simplex goes to a finite 2-cycle of `tree x R`, which is 0. Go back to `X^`: a vertex near `y(Y)` goes to a point of `Y` with image near it, edges and squares follow by uniform contractibility. The composition `theta : C_*(X^[Y]) -> C_*(X^)` moves everything by a bounded amount and is 0 in dimensions at least 3. There is a chain homotopy `h` from the inclusion to `theta` that moves everything by at most `D_2`. As `dS = 0` and `8 >= 3`, `S = d h(S)`, where `h(S)` is an lf 9-chain in `N_(D_2)(Y)`. So `c_0 - h(S)` is an lf 9-cycle, that is `0` or `[X^]`. In the first case `W+` lies in a bounded neighbourhood of `Y`. In the second case every simplex with all vertices in `W-` is in `h(S)`; a vertex in `W-` either has a neighbour in `W+` and is in `Y`, or lies in such a simplex. So `W-` lies in a bounded neighbourhood of `Y`. QED

*(3.2) Copies are full.* A coarse embedding `f : X^ -> X^` is coarsely onto, with a constant that depends only on the control. *Proof.* `f` induces a proper chain map `f_#` with bounded control, and `f_#[X^]` is an lf 9-cycle in a bounded neighbourhood of `f(X^)`. If it is `[X^]`, we are done. If it is 0, take a coarse inverse `g` of `f`, defined on a bounded neighbourhood of `f(X^)`, and a bounded chain homotopy `h` from the identity to `g_# f_#`. Then `[X^] = g_# f_# [X^] + d h[X^] = 0`, because `h[X^]` is a 10-chain. Contradiction. QED

*(3.3) Different members of `CC` have preimages at infinite Hausdorff distance.* Otherwise by (2.7) their stabilizers in `E` would be commensurable, and so would be their images in `G`. By (2.4) the intersection of these is trivial or free, and `Gamma` is not virtually free.

*(3.4) Proposition.* For each control there is `D` such that for every coarse embedding `f : X^ -> E` with this control one of the following holds:

- there is exactly one `C` in `CC` with finite Hausdorff distance between `f(X^)` and `C^`, and this distance is at most `D`;
- `f(X^)` lies in `N_D((gK)^)` for some coset `gK`.

*Proof.* The cosets of `F^, V^, Q^, P^, K^` in `E` are coarsely embedded with one control. Take generators of `E` in `V^ u Q^`. For an edge `e = g e0` of `T_G` the two halves of `T_G` without `e` divide `E` into two sets, by the position of `x v0`, `x` in `E`. If `x` and `xs`, `s` a generator, lie in different sets, then `s` is in `Q^`, and `e` is `x e0` or `xs e0`, so `x` or `xs` is in `(gF)^`. So every path in `E` from one set to the other passes `(gF)^` within distance 1. Let `Y_e` be the set of vertices `x` of `X^` with `d(f(x), (gF)^) <= r_+(1) + 1`. Then (3.1) applies to `Y_e` and the two preimages, because `(gF)^` is coarsely `tree x R`. So the preimage of at least one side of `e` lies in `N_D(Y_e)`. It is not both, because `asdim Y_e <= 2 < 9`. Call the other side *deep*, and let `e` point to its deep side.

At each vertex of `T_G` at most one edge points away from it. If `e` and `e'` did, then the side of `e` that is not deep would contain the deep side of `e'`, and `X^` would lie in `N_D(Y_e) u N_D(Y_(e'))`, of asymptotic dimension at most 2.

Suppose that every vertex has an edge that points away from it. Take a vertex `x` of `X^`, start at `f(x)v0` and follow the arrows. We get an infinite ray with edges `e_1, e_2, ...`, `e_j = g_j e0`, and `f(x)v0` is always on the side that is not deep. So `x` is in `N_D(Y_(e_j))`, and `f(x)` is within a bounded distance of `(g_jF)^`. The map `E -> T_G`, `z -> z v0`, is Lipschitz and maps `(g_jF)^` to an end of `e_j`. So all `e_j` are within a bounded distance of `f(x)v0`, a contradiction.

So there is a vertex `w` to which all its edges point. Let `C_w = {z in E : z v0 = w}` or `{z : z q0 = w}`, a coset of `V^` or `Q^`. For a vertex `x` with `f(x)v0 != w` let `e = g e0` be the edge at `w` on the way to `f(x)v0`. Then `x` is on the side that is not deep, so `f(x)` is within a bounded distance of `(gF)^`, which lies in `C_w`. So `f(X^)` lies in a bounded neighbourhood of `C_w`.

If `C_w` is a coset of `V^`, compose `f` with a nearest point map; this gives a coarse embedding of `X^` in `V^`. Repeat the argument with the tree `T_V` and the edge groups `Z`; the sets `Y_e` are now coarsely contained in a line, or empty, and (3.1) applies. So `f(X^)` lies in a bounded neighbourhood of `(gK)^` or `(gP)^`.

If `f(X^)` lies in a bounded neighbourhood of `C^`, `C` in `CC`, then by (3.2) the Hausdorff distance is bounded, because `C^` is coarsely `X^`. By (3.3) there is only one such `C`. QED

## 4. Quasi-isometries between two extensions

For `C = gP` let `X_C` be the copy `gX` of `X` in `G x_P X`, for `C = gQ` the copy in `G x_Q X`. For `x` in `C` let `[x] = [x,o]` in `X_C`. This is a uniform QI from `C`, with the metric of `P` or `Q`, to `X_C`; and this metric is uniformly coarsely equivalent to the metric of `G` on `C`. In the same way `C^` is uniformly QI to `X_C x R`. `G` permutes the `X_C` by isometries. We identify `X_P` and `X_Q` with `X` by `[p, xi] -> p xi`.

*The graph of neighbours* has the vertex set `CC` and the edges `{g k_j P, gQ}`, `g` in `G`, `j = 0..r`. It is connected: the elements `g` that map the component of `P` to itself contain `P`; they contain `Q`, because `Q` is a neighbour of `P` and is fixed by `Q`; and they contain `k_j`, because `P, Q, k_jP` is a path. If `C, C'` are neighbours and `J = Stab(C) n Stab(C')`, then `J` is free of rank `T >= 2`, and for `x` in `C`, `x'` in `C'`, `j` in `J` we have `d(jx, jx') = d(x,x')`.

*(4.1) Proposition.* Let `f : G_c -> G_c'` be a QI. There are a bijection `f_* : CC -> CC`, isometries `phi_C : X_C -> X_(f_*C)`, a QI `f' : G -> G` and a number `D` such that

- (i) `d(pi f(e), f'(pi(e))) <= D` for all `e` in `G_c`;
- (ii) for `x` in `C` in `CC` there is `y` in `f_*C` with `d(f'(x), y) <= D` and `d([y], phi_C[x]) <= D`.

*Proof.* Apply (3.4) to `X^ -> C^ -> G_c'`, for each `C` in `CC`; all these maps have a common control.

*The second case never occurs.* Suppose that `f(C^)` lies in `N_D((gK)^)`, and let `C'` be a neighbour of `C`, `J` as above, `J^ = J x Z`. By (3.4) `f(C'^)` lies in `N_D(B^)`, where `B` is in `CC` or a coset of `K`. For `x` in `C^`, `x'` in `C'^` the set `f(J^x)` lies in `N_r((gK)^) n N_r(B^)` for some `r`. If `B` is not `gK`, then by (2.6) and (2.7) this intersection lies in a bounded neighbourhood of one orbit of `Z`. But the free group of rank 2 times `Z` has no coarse embedding in `Z`. So `B = gK`. As the graph of neighbours is connected, `f(C^)` lies in `N_D((gK)^)` for all `C` in `CC`, with the same `D`. The cosets of `P` cover `G`, and `f` is coarsely onto. So `G_c' = N_(D')((gK)^)`, and by (2.7) `gKg^(-1)` has finite index in `G`. Then it contains a nontrivial element of `P`, against (2.6).

So for each `C` there is exactly one `f_*C` with finite Hausdorff distance between `f(C^)` and `(f_*C)^`, and this distance is bounded. A coarse inverse of `f` gives the inverse of `f_*`.

*The central direction is kept.* `f` and the nearest point map give a coarse equivalence `C^ -> (f_*C)^` with common control. Both are QI to the geodesic space `X x R`, so it is a QI with common constants. By (E5) it is, up to a bounded error, over a QI `X_C -> X_(f_*C)`, and by (E1) this is at finite distance from exactly one isometry `phi_C`. This distance is bounded, too: every point of `X` is near a centre of an ideal triangle, and both maps agree on the boundary.

*The map `f'`.* For `x` in `G` choose `e` in `G_c` with `pi(e) = x` and put `f'(x) = pi(f(e))`. If `e'` is another choice, then `e, e'` lie in the same `C^`, for `C = xP`, and over the same point of `X_C`. So `pi f(e)` and `pi f(e')` are at bounded distance. This gives (i), and (ii) follows. If `s` is one of finitely many generators of `G` and `s^` a lift, then `d(f(e s^), f(e))` is bounded, so `d(f'(xs), f'(x))` is bounded. So `f'` is coarsely Lipschitz. The same construction for a coarse inverse of `f` gives a coarsely Lipschitz map, and by (i) the two compositions are at bounded distance from the identity. So `f'` is a QI. QED

## 5. The quasi-isometries of G are the elements of G

Let `u : G -> G` be a QI. Apply (4.1) to `u x id` on `G x Z = G_0`. We may take `f' = u`. So we have `u_*` and `phi_C = phi_C(u)` with (ii). They depend only on the class of `u` up to finite distance, and they are compatible with composition. For the left multiplication by `g` we have `u_*C = gC`, and `phi_C` is the action of `g`.

*(5.1) Stiffness spreads.* If `u_*C = C` and `phi_C = id` for one `C` in `CC`, then this holds for all members of `CC`, and `u` is at finite distance from the identity.

*Proof.* We go from `C` to a neighbour `C'`. Let `J = Stab(C) n Stab(C')`, `x` in `C`, `x'` in `C'`. For `j` in `J` the points `u(jx')`, `u(jx)`, `jx`, `jx'` are at bounded distance, one from the next (the bound may depend on `x, x'`). So `Jx'` lies in some `N_r(u_*C')`. By (2.7) infinitely many of these points lie in one orbit of `Stab(C') n Stab(u_*C')`. The action on the points is free, so if `jx'` and `j'x'` are in one orbit, the element that takes the first to the second is `j' j^(-1)`. So a nontrivial element of `J` is in `Stab(u_*C')`. By (2.5) `u_*C'` is `C` or `C'`, and as `u_*` is injective, it is `C'`. Now `phi_(C')` moves the points `j[x']`, `j` in `J`, by a bounded amount. So it fixes the limit set of `J` in the boundary of `X_(C')` pointwise. This limit set is general, by (2.4) and (1.4)(b). So `phi_(C') = id`. The graph of neighbours is connected, so this holds for all `C`, and (ii) with the common `D` shows that `u` is at finite distance from the identity. QED

*(5.2) The family of limit sets.* Let `LL` be the set of all `p Lim(A_j)` in `dX`, `p` in `Gamma`, `j = 0..r`. By (2.4) these are the limit sets of the nontrivial groups `Stab(C) n Stab(C')`, `C'` in `CC` different from `C`, for `C = P` and also for `C = Q`. Let `W` be the group of all isometries of `X` that permute `LL`. **Then `W = Gamma`.**

*Proof.* `Gamma` is contained in `W`. `LL` is countable, and for each `eps > 0` only finitely many members have diameter at least `eps`, because the `A_j` are quasi-convex. If `phi_k -> phi` with `phi_k` in `W`, and `Z` is in `LL`, then `phi_k(Z) -> phi(Z)`, and the `phi_k(Z)` belong to finitely many members of `LL` for large `k`; so `phi(Z)` is one of them. The same holds for `phi^(-1)`. So `W` is closed. Its Lie algebra is invariant under `Gamma`, so by (E3) it is an ideal, `0` or everything. In the second case `W = I`; a connected group that permutes a countable set with closed stabilizers fixes all its points, by Baire; so `I`, which is transitive on `dX`, preserves `Lim(A_0)`, and `Lim(A_0) = dX`. But `Lim(A_0)` is a Cantor set. So `W` is discrete. Let `lambda` be in `W`. Then `lambda Lim(A_0) = p Lim(A_j)` for some `p` in `Gamma` and some `j`. By (1.4)(c), for the discrete group `W` and its element `p^(-1) lambda`, this element is in `A_0`. So `lambda` is in `Gamma`. QED

*(5.3) If `u_*P` is `P` or `Q`, then `phi_P`, as an isometry of `X`, is in `Gamma`.* By (5.2) it is enough that `phi_P` permutes `LL`. Let `C'` be in `CC`, not `P`, `J = P n Stab(C') != 1`, and `x'` in `C'`. The points `u(j)` and `u(jx')`, `j` in `J`, are at bounded distance. So the infinite set `u(J)` lies in `N_r(u_*P) n N_r(u_*C')` for some `r`. By (2.7) it lies in finitely many orbits of `J'' = Stab(u_*P) n Stab(u_*C')`. So `J''` is infinite, `Lim(J'')` is in `LL`, and `phi_P(Lim J)` is contained in `Lim(J'')`. The same for the inverse of `u`, starting with `u_*P` and `u_*C'`, gives equality. The same argument for the inverse shows that all members of `LL` are reached.

*(5.4) Theorem.* Every QI `u` of `G` is at finite distance from the left multiplication by exactly one `g` in `G`.

*Proof.* *Uniqueness.* If `g` is at finite distance from the identity, then `gP = P`, `g` is in `P`, and it acts on `X_P = X` as the identity. So `g = 1`.

*Existence.* Compose `u` with an element of `G` such that `u_*P` is `P` or `Q`. By (5.3) `phi_P` is an element of `Gamma`; compose `u` with the inverse of this element in `P`, or in `Q`. Now `phi_P = id`. If `u_*P = P`, we are done by (5.1).

Suppose that `u_*P = Q` and `phi_P = id`. So `u(p_P)` is near `p_Q` for all `p` in `Gamma`; here and below *near* means at bounded distance. Fix `j` in `{0..r}`, and let `C' = k_j^(-1) Q`, a neighbour of `P`. For `a` in `A_j` we have `k_j^(-1) a_Q = a_P k_j^(-1)`, which is near `a_P`. So `u(k_j^(-1) a_Q)` is near `u(a_P)`, so near `a_Q = k_j a_P k_j^(-1)`, so near `k_j a_P`. So the infinite set `(A_j)_Q` lies in a bounded neighbourhood of `u_*C'`, and by (2.7) a nontrivial element of `(A_j)_Q = k_j (A_j)_P k_j^(-1)` is in `Stab(u_*C')`. By (2.5) `u_*C'` is `k_jP` or `Q`, and as `u_*P = Q`, it is `k_jP`. Identify `X_(C')` with `X` by `[k_j^(-1) q_Q, xi] -> q xi`, and the copy of `k_jP` by `[k_j p_P, xi] -> p xi`. Then `phi_(C')` is an isometry `psi` of `X`, and for `a` in `A_j` it moves `a o` to a point near `a o`. So `psi` fixes `Lim(A_j)` pointwise, and `psi = id`. We have shown

(*) `u(k_j^(-1) q_Q)` is near `k_j q_P`, for all `q` in `Gamma` and `j = 0..r`.

For `j = 0`: `u(q_Q)` is near `q_P`. So the maps `u` and `k_j^(-1) u k_j^(-1)` (first multiply by `k_j^(-1)`, then apply `u`, then multiply by `k_j^(-1)`) both send `Q` to `P`, with the same isometry. By (5.1), which follows for `C = Q`, they are at finite distance. In the group of classes this says `k_j^(-1) u k_j^(-1) = u`, that is `u k_j u^(-1) = k_j^(-1)`, for `j = 1..r`. So `k_3^(-1) = u k_3 u^(-1) = u k_1 u^(-1) u k_2 u^(-1) = k_1^(-1) k_2^(-1) = (k_2 k_1)^(-1)`, as classes, and by uniqueness also in `G`. But `k_3 = k_1 k_2 != k_2 k_1`. Contradiction. QED

This is part 1 of the theorem.

## 6. Extensions that look the same have the same class, up to scale

For maps over the identity of `G`, and `G` finitely presented, both halves of this section are the theorem of K. Whyte, *Coarse bundles*, https://arxiv.org/abs/1006.3347, Theorem 0.3. What section 5 adds is that every quasi-isometry can be brought to this form.

*(6.1) If `c ~ c'`, then `G_c` and `G_c'` are QI.* By section 0 there are `lambda != 0` and `C_0` with `|h_c'(w) - lambda h_c(w)| <= C_0 |w|` for all loops `w` of `G`; here `h_c` belongs to `G_c`. The function `h_c' - lambda h_c` on closed paths in the Cayley graph of `G` is additive, so it is a linear functional on the space of real 1-cycles. A 1-cycle with integral coefficients is a sum of closed paths whose lengths add up to its norm in `l^1`. So the functional has norm at most `C_0` in `l^1`, on integral cycles, then on rational and on real ones. By Hahn and Banach it extends to all 1-chains with the same norm. So there is a function `beta` on the oriented edges, `|beta| <= C_0`, whose sum along each closed path `w` is `h_c'(w) - lambda h_c(w)`. For a word `w` let `beta(w)` be the sum along the path from 1 with the label `w`.

Let `G_c'^R = (G_c' x R) / <(t, -1)>`; it contains `G_c'` as a cocompact subgroup and the central subgroup `R`, and we write `t^x` for real `x`. Every element of `G_c` is `w^ t^m` with a word `w` and an integer `m`. Put `Psi(w^ t^m) = w^' t^(lambda m - beta(w))`, where `w^'` is the word in the lifts to `G_c'`. This is well defined: if `w_1^ t^(m_1) = w_2^ t^(m_2)`, then `m_2 - m_1 = h_c(w_1 w_2^(-1))` and `w_1^' = w_2^' t^(h_c'(w_1 w_2^(-1)))`, and `h_c'(w_1w_2^(-1)) - beta(w_1) + beta(w_2) = lambda h_c(w_1 w_2^(-1)) = lambda(m_2 - m_1)`. A step by a generator `s^` or `t` changes `Psi` by `s^' t^(-beta(edge))` or `t^lambda`, so `Psi` is Lipschitz. In the same way we get a Lipschitz map `G_c' -> G_c^R` with `1/lambda` and `-beta/lambda`, and the compositions are at bounded distance from the identity. So `G_c` and `G_c'` are QI.

*(6.2) If `f : G_c -> G_c'` is a QI, then `c ~ c'`.* Let `pi, pi'` be the projections to `G`, and `f'` the QI of `G` from (4.1). By (5.4) it is at finite distance from the left multiplication by some `g` in `G`. Compose `f` with the left multiplication by a preimage of `g^(-1)` in `G_c'`. Then `d(pi' f(e), pi(e))` is bounded. Multiply `f(e)` from the right by one of finitely many elements of `G_c'`. So we may assume

`pi' f = pi`.

Fix a finite generating set `S` of `G` and lifts `s^` in `G_c`, `s^'` in `G_c'`. For `e` in `G_c` define `Phi_e : Z -> Z` by `f(e t^k) = f(e) t^(Phi_e(k))`. As `f` is a QI, there is a number `C` with

- (1) `|Phi_e(k+1) - Phi_e(k)| <= C`, because `d(f(e t^(k+1)), f(e t^k))` is bounded and only finitely many powers of `t` have bounded length;
- (2) `f(e s^) = f(e) s^' t^j` with `|j| <= C`, for `s` in `S`, for the same reason, because `s^' t^j` has bounded length.

By (2), `f(e w^) = f(e) w^' t^j` with `|j| <= C|w|` for all words `w`. If `w` is a loop, then `w^ = t^(h_c(w))` and `w^' = t^(h_c'(w))`. So

(3) `|Phi_e(h_c(w)) - h_c'(w)| <= C |w|` for all loops `w` and all `e` in `G_c`.

As `Phi_e(k + l) = Phi_e(k) + Phi_(e t^k)(l)`, we can apply (3) again and again, for `w` or for the inverse loop:

(4) `|Phi_e(m h_c(w)) - m h_c'(w)| <= |m| C |w|` for all integers `m`.

*First case:* `h_c(w) = O(|w|)`. By (1) and (3) `h_c'(w) = O(|w|)`, and `c ~ c'` with `lambda = 1`.

*Second case:* there are loops `w_i` with `|h_c(w_i)| / |w_i| -> infinity`. Let `w` be a loop with `h_c(w) != 0`. Take a common multiple `N = m h_c(w) = m_i h_c(w_i)`, not 0, and divide (4) by `N`, for both loops:

`| h_c'(w)/h_c(w) - h_c'(w_i)/h_c(w_i) | <= C |w|/|h_c(w)| + C |w_i|/|h_c(w_i)|`.

With `w = w_l` we see that the numbers `h_c'(w_i)/h_c(w_i)` form a Cauchy sequence. Let `lambda` be its limit. Then `|h_c'(w) - lambda h_c(w)| <= C|w|`. If `h_c(w) = 0`, this follows from (3), as `Phi_e(0) = 0`. If `lambda` were 0, then `h_c'(w) = O(|w|)`, and the first case for a coarse inverse of `f` would give `h_c(w) = O(|w|)`, a contradiction. (A coarse inverse changes the projection to `G` by a bounded amount, so it can be corrected in the same way as `f`, and then it is also over the identity of `G`.) So `c ~ c'`. QED
