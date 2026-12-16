---
rg: 2
id: closed-aspherical-n-manifold-generated-by-copies-pf
kind: route
title: Reflection trick with a boundary pattern in which one element of H commutes with a surface group outside of H
target: closed-aspherical-n-manifold-generated-by-copies
requires: []
---

Manifolds are compact and PL; smoothness is discussed at the end. "Injective" means injective on `pi_1`. A free loop *dies* in a quotient of a group if its class goes to 1. We use all the time:

(G) If aspherical spaces are glued along aspherical injective subspaces, the result is aspherical and the pieces are injective.

`J` is the exterior of the trefoil knot, with meridian and longitude on its boundary torus. `J` is aspherical, the torus is injective, and the meridian normally generates `pi_1(J)`.

## Step 1. Three pieces that die

**(X)** There is an aspherical 4-manifold `X_1` whose boundary is one injective 3-torus with a basis `t, c, m` such that `t` normally generates `pi_1(X_1)`. This is Lemma 2 of `closed-aspherical-manifold-generated-by-copies-pf`.

**(R)** There is an aspherical 4-manifold `R` whose boundary is one injective 3-torus with a basis `a, b, m` such that `a` normally generates `pi_1(R)`, and `b` does so too.
*Proof.* Let `Q` be a disc with two holes, with boundary circles `m, m', m''`. Take `a x b x Q`, a 4-manifold with three injective boundary tori. Fill `a x b x m'` with `X_1` so that `t = a`, and `a x b x m''` with `X_1` so that `t = b`. If `a` dies, the first filling dies, so `b` and `m'` die; then the second filling dies, so `m''` dies, and `m` is a product of conjugates of `m', m''` and their inverses. If `b` dies, the second filling
dies, so `a` dies. []

**(U)** Let `F` be a closed orientable surface of genus at least 1 and `x` a circle. There is an aspherical 4-manifold `U` with connected injective boundary `x x F` such that `x` normally generates `pi_1(U)`.
*Proof.* First a 3-manifold `K` with incompressible boundary `F` such that `pi_1(F)` normally generates `pi_1(K)`: let `G` be the genus of `F`, `Sigma` a disc with `G` holes, and glue a copy of `J` to each of the `G + 1` annuli (boundary circle of `Sigma`) `x I` of `Sigma x I`, along a neighbourhood of the meridian in the boundary of `J`. The boundary of the result `K` consists of `Sigma x 0`, `Sigma x 1` and `G + 1` annuli, so it has genus `G`. `K` is aspherical by (G). The boundary is injective: a
loop in it that is reduced with respect to the annuli goes to a reduced word in the amalgam, because a path that crosses the annulus in the boundary of `J_i` represents an element of `pi_1` of the boundary torus outside of the group of the meridian, and a path in `Sigma x 0` or `Sigma x 1` that returns to the same boundary circle and is not homotopic into it represents an element outside of the group of that circle. If `pi_1(F)` dies, the meridians die, so all `J_i` die, and `pi_1(Sigma)` dies.

Now let `a_1, ..., a_r` be simple closed curves in `F` that normally generate `pi_1(F)`, each of them essential. Remove from `F x I` open tubular neighbourhoods of `a_i x s_i`, with different levels `s_1, ..., s_r` in the interior of `I`. By Lemma 1 of `closed-aspherical-manifold-generated-by-copies-pf` the result `Theta` is aspherical with injective boundary, consisting of `F x 0`, `F x 1` and the tori `a_i x m_i`, and killing the `m_i` gives `pi_1(F)`. Take `x x Theta`, fill
`x x a_i x m_i` with `X_1` so that `t = x`, and fill `x x F x 1` with `x x K`. If `x` dies, the fillings with `X_1` die, so all `a_i` and `m_i` die, so `pi_1(Theta)` dies, so `pi_1(K)` dies. []

## Step 2. The 4-manifold V and the pattern on its boundary

Let `V` be an orientable 4-manifold with handles of index at most 2 that is homotopy equivalent to a finite aspherical 2-complex of `H`. Let `N` be its boundary. `N` is connected and `pi_1(N) -> H` is onto. Let `h != 1` be in `H`. It has infinite order, because `H` has a finite-dimensional aspherical complex and so is torsion-free. Let `x` be an embedded circle in `N` that represents `h`, with a neighbourhood `x x D`, where `D` is a disc. Let `N_0 = N` minus `x x int(D)`; it is connected.

Let `E` be a smaller disc in the interior of `D`, and `rho_1, rho_2` two disjoint segments that join the boundary of `E` to points `q_1, q_2` in the boundary of `D`. They cut `D - int(E)` into two discs `Delta_1, Delta_2`. Let `tau` be a triangulation of `N_0` in which the circles `x x q_1` and `x x q_2` are subcomplexes. We decompose `N - x x int(E)` into the following *strata*:

- the open simplices of `tau`, of dimension 0 to 3,
- the two open annuli `W_i = x x int(rho_i)`, of dimension 2,
- the two open solid tori `D_j = x x int(Delta_j)`, of dimension 3.

Write `S < S'` if `S` is contained in the closure of `S'` and `S != S'`. So a simplex lies below `W_i` if it is in `x x q_i`; it lies below `D_j` if it is in the closed annulus `x x (Delta_j n boundary of D)`; and both `W_i` lie below both `D_j`. The closure of a stratum is a union of strata, apart from the part of the boundary `x x (boundary of E)`, so this is a partial order. The *colour* of a stratum is its dimension, 0, 1, 2 or 3. Every chain of strata is contained in a chain of four strata: a chain of simplices can be completed inside a 3-simplex of `tau`, a chain that contains `D_j` but no `W_i` by simplices of the closed annulus below `D_j`, and a chain that contains `W_i` by a vertex and an edge of `x x q_i` and by one of the `D_j`. The same holds in the cover.

Every stratum `S` has a dual block `N_S`: a neighbourhood of `S` minus neighbourhoods of the smaller strata, as in a handle decomposition. For the simplices of `tau` these are the dual cells of the barycentric subdivision of `tau`, continued a little into `x x D` for simplices in the boundary of `N_0`; the blocks of `W_i` and `D_j` are `x` times a disc in `D`. The blocks cover `N - x x int(E)`. For a chain `s = (S_0 < ... < S_k)` let `N_s` be the intersection of the blocks. It has dimension `3 - k`, it is not empty,
and the intersection of blocks of strata that do not form a chain is empty. `N_s` is a disc, except in these cases: `N_s = x x (disc)` for `s = (W_i)` and `s = (D_j)`, and `N_s = x x (interval)` for `s = (W_i < D_j)`. Around the boundary of `E` the pattern is the 4-cycle `C = (W_1, D_1, W_2, D_2)`, times `x`. For the empty chain put `N_{} = V`.

*In the cover.* Let `V~` be the universal cover. `h` has infinite order, so `x` lifts to lines. The strata of the preimage of `N - x x int(E)` are the lifts of the strata: simplices, strips (line x interval) and solid cylinders (line x disc). Their closures are embedded, and the blocks and all their nonempty intersections `N_s` are contractible. The partially ordered set of these strata has as its complex of chains a simplicial complex `L~`. **The complex of chains of a partially ordered set is a flag complex.** The cycle `C` lifts to
4-cycles in `L~` that are full subcomplexes, because `W_1, W_2` are not comparable, and neither are `D_1, D_2`. (The point of the construction: in the usual reflection group trick all blocks are discs. Here the block `N_s` of `s = (W_i < D_j)` contains the circle `x`, so the stabilizer of a lift of `s` in `L~` is the infinite cyclic group generated by a conjugate of `h`. In Step 4 this makes `h` commute with the group of the surface `A` that belongs to `s`.)

## Step 3. The chamber

Let `A` be a surface of genus 2 with one boundary circle, which is divided into two arcs `alpha_2, alpha_3` with common ends `c, c'`. Let `B` be another copy, with arcs `beta_0, beta_1` and common ends `d, d'`. Let `a_1, a_1*, a_2, a_2*` be the standard curves in `A`: `a_i` meets `a_i*` once, and there are no other intersections. Let `b_1, b_1*, b_2, b_2*` be the same for `B`.

*Metric.* `A` has a flat metric with finitely many interior cone points of angle at least `2 pi`, such that the boundary arcs are geodesic, the angles at `c` and `c'` are `pi/2`, and the four curves are closed geodesics away from the cone points. To see this, take a rectangle with corners `c, c', q', q`. Cut it along a short segment from `q` into the interior, cut a flat torus along a segment of the same length and direction, and glue crosswise; do the same at `q'` with another torus. The result has genus 2, one boundary circle, angles `pi/2` at `c` and `c'`, and
angles at least `pi` at all other boundary points. Let `alpha_2` be the side from `c` to `c'` and `alpha_3` the rest of the boundary. Now glue a strip `alpha_i x [0, e]` to each arc and a square `[0, e]^2` at `c` and at `c'`. All points of the old boundary become interior points with angle at least `2 pi`, and the new boundary is as desired.

Let `X = A x B`, with four mirrors: `M_2 = alpha_2 x B`, `M_3 = alpha_3 x B`, `M_0 = A x beta_0`, `M_1 = A x beta_1`, where the index is the colour. In `X` take the four tori

    T_1 = a_1 x b_1,   T_2 = a_1* x b_2,   T_3 = a_2 x b_1*,   T_4 = a_2* x b_2*.

They are disjoint: for any two of them the curves in `A` are disjoint or the curves in `B` are. Let `X°` be `X` minus open neighbourhoods of the `T_j`, and `X•` the union of `X°` and four copies of `R`, where the boundary torus of the `j`-th copy is glued so that `a` goes to the curve in `A`, `b` to the curve in `B`, and `m` to the meridian `m_j`.

**Lemma A.** Let `z` be a point in the boundary of `B` and `w` a point in the boundary of `A`. If `pi_1(A x z)` dies in a quotient of `pi_1(X•)`, then the quotient is trivial. The same holds for `pi_1(w x B)`.

*Proof.* The complement of the four curves in `B` is connected. So for each `z'` in this complement `A x z'` can be moved to `A x z` inside `X°`, and `pi_1(A x z')` dies. Take `z'` close to a point of the curve of `T_j` in `B`: so the curve `a` on the boundary torus of the `j`-th copy of `R` dies. By (R) this copy dies, so `b` and `m_j` die. Hence what is left is a quotient of `pi_1(A) x pi_1(B)` in which `pi_1(A)` and all four standard curves of `B` die. These normally generate `pi_1(B)`. The other case is the same. []

## Step 4. The manifold Y

For a set `f` of colours let `X^f` be the intersection of the mirrors of the colours that are not in `f`; `X^f = X` if `f` contains all colours. So `X^{}` consists of the four points `(c, d), (c, d'), (c', d), (c', d')`; `X^{2}` is `alpha_3 x {d, d'}`; `X^{23} = A x {d, d'}`; `X^{02}` is `alpha_3 x beta_1`, a disc; and so on. For a chain `s` let `f(s)` be its set of colours. Define

    Y = union of N_s x X^{f(s)} over all chains s of strata and the empty chain, inside V x X.

`Y` is a 4-manifold: near a point let `u_i >= 0` be the coordinates of the corner of `V` and `w_i >= 0` those of the corner of `X`, one for each colour `i` for which the point lies in a block of colour `i` or in the mirror `M_i`. Then `Y` is given by the equations `u_i w_i = 0`, where a coordinate that is missing on one side counts as positive. `Y` contains four copies of `V`, one *chamber* `X` for each chain of four strata, and pieces that connect them. The boundary of `Y` comes from `x x E`: it is

    x x E x X^{}  u  (N_s n (x x boundary of E)) x X^{f(s)} for the simplices s of the 4-cycle C.

Only the colours 2 and 3 occur here. So the boundary of `Y` is `x x F x {d, d'}`, where `F` is the closed surface that consists of four copies of `A`, one for each edge of `C`, and two copies of `E`, at `c` and `c'`, connected by strips along the arcs. It is orientable, of genus 8: give the four copies of `A` alternating orientations around the 4-cycle; `chi(F) = 4(-3) - 4 + 2 = -14`.

Let `Y°` and `Y•` be the same with `X°` and `X•` in the place of `X` in every chamber.

**Lemma B.** `Y°` is aspherical, and its boundary components, which are the two copies of `x x F` and the 3-tori in the chambers, are injective.

*Proof.* Let `Y^` be the covering of `Y°` that is pulled back from `V~` by the first projection `Y -> V`. It is the union of the pieces `N_s x X^{f(s)}`, over the chains of strata in the cover and the empty chain, with `N_{} = V~` and with `X°` in the place of `X`. All `N_s` are contractible. So the second projections `N_s x X^{f(s)} -> X^{f(s)}` give a homotopy equivalence from `Y^` to the space `Z` that is made from copies of `X°`, one for each top simplex of `L~`, where the copies of two simplices `s, s'` are glued along the
intersection of the mirrors of the colours that do not occur in `s n s'`. (This is the pullback construction of M. W. Davis, *Right-angularity, flag complexes, asphericity*, arXiv:1102.4670, Section 3.3.)

`Z` *is locally CAT(0).* Consider first the space `Z'` made with `X` in the place of `X°`, with the product metric. By the choice of the metric on `A` and `B`, a point of `X` that lies exactly in the mirrors of the colours outside of `f` has a neighbourhood in `X` that is the product of a right-angled corner, with one half-line for each of these mirrors, and a CAT(0) space. In `Z'` the corners fit together to the cone over the link of a simplex `s` of `L~`, with `f(s) = f`, where simplices have the all-right spherical metric. The link of a simplex in a flag complex is a flag complex,
so its cone is CAT(0) by Gromov's criterion. Now the tori `T_j` are in the interiors of the chambers and are flat, with neighbourhoods `T_j x (flat disc)`. As in the proof of Lemma 2 of `closed-aspherical-manifold-generated-by-copies-pf` the metric on the disc minus a smaller disc can be changed so that `Z` is locally CAT(0) and the boundary tori are flat and locally convex. `Z` is complete, since it is made of copies of one compact space. `L~` need not be locally finite; Gromov's criterion and the Cartan--Hadamard theorem hold here because there are only finitely many isometry types of pieces. (They speak of the metric topology of `Z`; the homotopy equivalence with `Y^` is most easily seen for the quotient topology, which is different if `L~` is not locally finite. The identity map between the two is a homotopy equivalence, since `Z` has a triangulation with finitely many isometry types of simplices: C. H. Dowker, *The topology of metric complexes*, Amer. J. Math. 74 (1952), 555--577.) So `Z` is aspherical, `Y°` is aspherical, and the 3-tori are injective in `Y^`, so in `Y°`.

*The boundary* `x x F`. Its preimage in `Y^` has components (line) `x F`, and `F` goes to the union of four copies of `A x d` in `Z`, for the four edges of a lift of the 4-cycle `C`. This lift is a full subcomplex of `L~`, so for each of its simplices `r`, also the empty one, the link of `r` in the cycle is a full subcomplex of the link of `r` in `L~`. In an all-right flag complex a full subcomplex contains all geodesics of length less than `pi` between its points: if such a geodesic leaves it, it enters the open star of a vertex outside of it; this star is an open ball of radius `pi/2` that does not contain the end points, and a geodesic that crosses it has length at least `pi` there. So the union is closed and locally convex in `Z`. A locally isometric map from a complete space to a complete space of nonpositive curvature is injective on `pi_1` (M. Bridson and A. Haefliger, *Metric spaces of non-positive curvature*, II.4.14). So `pi_1(F)` injects into `pi_1(Z)`. An element `x^k g` of `pi_1(x x F)`, with `g` in `pi_1(F)`, goes to `h^k` under `pi_1(Y°) -> pi_1(V) = H`. If it is trivial in `pi_1(Y°)`, then `k = 0`, and `g = 1`. []

## Step 5. The closed 4-manifold

Let `P` be the union of `Y•` and two copies of the piece `U` of Step 1, glued to the two boundary components `x x F x d` and `x x F x d'`. By Lemma B, (R), (U) and (G), `P` is a closed aspherical 4-manifold, and `pi_1(Y°)` injects into `pi_1(P)`. Each of the four copies of `V` in `Y°` maps to `V` by the identity under the first projection, so `pi_1(P)` contains four copies of `H`.

**Lemma C.** The four copies of `H` normally generate `pi_1(P)`.

*Proof.* Kill them. Then the four copies of `V` die, and with them the circle `x` in the boundary of `Y`, at `d` and at `d'`, as `x x E x (c, d)` and `x x E x (c, d')` lie in copies of `V`. By (U) both copies of `U` die. So `pi_1(F)` dies at `d` and at `d'`; in particular `y x A x d` dies, for `y` in `N_s`, `s = (W_1 < D_1)`.

*The chambers die.* Choose a simplex `t_0 < t_1` of `x x q_1`, a vertex and an edge. The chamber of the chain `(t_0 < t_1 < W_1 < D_1)` contains `A x d`, which can be moved to `y x A x d` inside `N_s x A x d`. By Lemma A this chamber dies. If two chambers belong to chains `s, s'` with three common strata, they are connected by `N_{s n s'} x M_i`, where `N_{s n s'}` is an arc and `M_i` the mirror of the fourth colour, so of the form `A x beta` or `alpha x B`. If one of them dies, then by Lemma A the other one dies. Any two chains of four strata are connected by a sequence of such steps: for chains
of simplices of `tau` this holds because `N_0` is a connected manifold; a chain `(t_0 < t_1 < t_2 < D_j)` can be changed to a chain of simplices of `tau`, since the triangle `t_2` in the boundary of `N_0` lies in a 3-simplex; and in a chain `(t_0 < t_1 < W_i < D_j)` we can replace `W_i` by a triangle of the annulus below `D_j` that contains `t_1`. So all chambers die.

*The rest.* `Y•` is made from the four copies of `V` by attaching `N_s x X^{f(s)}` along `N_s x (boundary of X^{f(s)})`, for `s` of length 1, 2, 3, 4. The groups of all `N_s` and of all components of the `X^{f(s)}` have died: `pi_1(N_s)` is trivial or generated by `x`, and every component of an `X^{f(s)}` of dimension 2 or 3 is a disc or has the group of `A` or `B` in some chamber. So we get a quotient of the fundamental group of the following complex. It has four vertices `(c, d), (c, d'), (c', d), (c', d')`. Each stratum `S` of colour 2 or 3 gives an
edge from `(c, d)` to `(c', d)` and one from `(c, d')` to `(c', d')`. Each stratum of colour 0 or 1 gives an edge from `(c, d)` to `(c, d')` and one from `(c', d)` to `(c', d')`. A chain `(S < S')` with colours 2, 3 or 0, 1 makes the corresponding edges of `S` and `S'` homotopic. Any other chain `(S < S')` fills a 4-cycle that consists of the four edges of `S` and `S'`. Chains of length 3 and 4 give no new generators, since the `X^{f(s)}` are connected with connected boundary. The graph of strata of colours 0 and 1 is the 1-skeleton of `tau`, which is
connected. The graph of strata of colours 2 and 3 is connected, because `N_0` is a connected 3-manifold, each boundary triangle of `tau` lies below some `D_j`, and both `W_i` lie below both `D_j`. So all parallel edges are homotopic, and the complex reduces to one 4-cycle, which is filled. Hence `pi_1(Y•)` dies. The copies of `U` are attached along connected boundaries, so `pi_1(P)` dies. []

This proves the claim for `n = 4`.

## Step 6. Higher dimensions

**Lemma D.** Suppose `P` is a closed aspherical `n`-manifold, `n >= 4`, whose group is normally generated by finitely many copies of `H`, and `P = P_1 u P_2`, glued along an injective `(n-1)`-torus `T`, such that the copies of `H` are in `P_1` or `P_2`, and a curve `y` that belongs to a basis of `pi_1(T)` dies in `pi_1(P_1)` if the copies in `P_1` are killed. Then there is an `(n+1)`-manifold with the same properties.

*Proof.* Let `T = T' x z`, with `T' = y x T^{n-3}` and `z` a circle. In a collar `T x [0, 1]` of `T` remove an open neighbourhood of `T' x (point)`, with meridian `m`. The rest of the collar is `T'` times a disc with two holes, so the result `P°` is aspherical and its boundary `T' x m` is injective. Let `u` be a circle, take `P° x u`, and fill its boundary `T^{n-3} x (y x u x m)` with `T^{n-3} x X_1` so that `t = y`, `c = u`. The result `P'` is a closed aspherical `(n+1)`-manifold. Take the copies of `H` in `P° x (point)` and kill them. Then `y` dies,
as it can be moved into `P_1`. So `u` and `m` die. As `u` is a factor, what is left of `pi_1(P° x u)` is a quotient of `pi_1(P)` in which the copies of `H` die, so it is trivial, and then `T^{n-3} x X_1` dies. The new decomposition is that of `P'` into `P° x u` and `T^{n-3} x X_1`, with the same curve `y`. []

For `n = 4` the hypothesis holds with `P_2` one of the pieces `X_1` in `U`, glued to `x x a_i x m_i`, and `y = x`: this curve can be moved in `x x Theta` to the boundary of `U`, and from there into a copy of `V`. By induction the claim holds for all `n >= 4`.

*Smoothness.* PL manifolds of dimension 4, with or without boundary, have compatible smooth structures. For `n = 4` smooth `P_1` and `P_2` separately and glue them along `T` by a diffeomorphism that is isotopic to the given PL homeomorphism of the 3-torus. So `P` is smooth and `T` is a smooth submanifold. In Lemma D all other gluings are along tori by linear maps. So `P'` is smooth, with a smooth torus. QED
