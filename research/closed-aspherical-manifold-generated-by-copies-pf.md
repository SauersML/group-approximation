---
rg: 2
id: closed-aspherical-manifold-generated-by-copies-pf
kind: route
title: Cut hypersurfaces times circles out of Davis' manifold times a torus and glue in aspherical pieces that die with one circle
target: closed-aspherical-manifold-generated-by-copies
requires: []
---

Manifolds are smooth and compact, possibly with corners, which we round when needed; `I = [0, 1]`; submanifolds are smooth. `<<X>>` is the normal closure of `X`, the smallest normal subgroup that contains `X`. A closed connected hypersurface `Y` in the interior of an aspherical manifold `B` is called *good* if it is two-sided, aspherical and `pi_1`-injective. A curve is a free loop. For a normal subgroup `N`, "the curve `c` lies in `N`" makes sense for free loops.
We use the following fact all the time: if aspherical spaces are glued along aspherical `pi_1`-injective subspaces, the result is aspherical and the pieces are `pi_1`-injective.

## Step 1. Drilling

Let `B` be a connected aspherical manifold whose boundary components are aspherical and `pi_1`-injective (the boundary may be empty), let `Y_1, ..., Y_q` be good hypersurfaces in `B`, `q >= 1`, which may intersect each other, and let `C` be `I` or a circle. Choose distinct interior points `p_1, ..., p_q` of `C`, and remove from
`B x C` small disjoint open tubular neighbourhoods `Y_i x (disc)` of the `Y_i x p_i`. Call the result `(B x C)°`. Its new boundary components are `Y_i x m_i`, with `m_i` the meridian circle.

**Lemma 1.** `(B x C)°` is aspherical. The components `Y_i x m_i`, the ends `B x 0`, `B x 1` (if `C = I`), and `F x C` for the components `F` of the boundary of `B` (these are parts of the boundary with corners if `C = I`), are `pi_1`-injective. Killing all `m_i` in `pi_1((B x C)°)` gives `pi_1(B x C)`. The `Y_i` may intersect each other in `B`; this plays no role, because they sit at different levels.

*Proof.* Cut near the levels `p_i`. We get a graph of spaces. The vertex spaces are `B x J`, for the arcs `J` between consecutive `p_i`. The edge spaces at `p_i` are the one or two components of `B` cut along `Y_i`; they are aspherical and `pi_1`-injective in `B`, because `Y_i` is good: the universal cover of `B` is a tree of pieces glued along contractible lifts of `Y_i`, so every piece is contractible. So the space is aspherical, and the vertex spaces are injective.
Let `T` be the Bass--Serre tree. The edges of `T` at a vertex that belong to the level `p_i`, seen from one side, correspond to the components of the universal cover of `B` minus the lifts of `Y_i`.
The torus-like piece `Y_i x m_i` crosses the level `p_i` twice, once on each side of `Y_i`. The universal cover of `m_i` gives a line of edges in `T`. At each vertex the two consecutive edges are the components on the two sides of one lift of `Y_i`; they are different, since a lift separates the universal cover. So the line is embedded, `m_i` translates it, and `pi_1(Y_i)`
fixes it. An element `y m_i^k` that is trivial has `k = 0`, and then `y = 1`, since `pi_1(Y_i)` injects into the vertex group. For `F x C` with `C` a circle the same argument works: consecutive edges at a vertex lie on different ends of `J`. If `C = I`, `F x C` is homotopic to `F x 0` in a vertex space. The last statement is van Kampen's theorem. []

## Step 2. The basic piece

**Lemma 2.** There is an aspherical 4-manifold `X_1` whose boundary is one 3-torus, `pi_1`-injective, with a basis `t, c, m` of its group such that `<<t>> = pi_1(X_1)`: the normal closure of the one boundary circle `t` is everything.

*Construction.* Let `S` and `S'` be closed oriented surfaces of genus 2, with standard curves `a_1, a_1*, a_2, a_2*` in `S` and `b_1, b_1*, b_2, b_2*` in `S'`: `a_i` meets `a_i*` once, and there are no other intersections, and the same for the `b`. Take eight pairwise disjoint tori `T_i = A_i x B_i` in `S x S'`. Here every `A_i` and every `B_i` is its own parallel copy of the
named curve.

| i | A_i | B_i | source | target |
|---|---|---|---|---|
| 0 | a_1 | b_1 | | |
| 1 | a_1 | b_2 | a_1 | b_2 |
| 2 | a_1 | b_2* | a_1 | b_2* |
| 3 | a_2 | b_2 | b_2 | a_2 |
| 4 | a_2* | b_2 | b_2 | a_2* |
| 5 | a_2 | b_1 | a_2 | b_1 |
| 6 | a_2 | b_1* | a_2 | b_1* |
| 7 | a_1* | b_1 | b_1 | a_1* |

`A_i` meets `A_j` only for `{i, j} = {0,7}, {1,7}, {2,7}, {3,4}, {4,5}, {4,6}`, and `B_i` meets `B_j` only for `{0,6}, {5,6}, {6,7}, {1,2}, {2,3}, {2,4}`. No pair is in both lists, so the tori are disjoint. Let `E` be `S x S'` minus open tubular neighbourhoods of the `T_i`, and `m_i` the meridian of `T_i`.
Let `J` be the exterior of the trefoil knot, with meridian `x` and longitude `y`. `J` is aspherical, its boundary torus is `pi_1`-injective, and `x` normally generates `pi_1(J)`. For `i = 1, ..., 7` glue `J x S^1` to the boundary component of `T_i` so that `x` goes to the source, `y` to the target and
the circle factor to `m_i`. The result is `X_1`. Its boundary is that of `T_0`, and `t = a_1`, `c = b_1`, `m = m_0`.

*Aspherical.* Give `S` a locally CAT(0) metric by gluing two flat tori along a slit, so that the copies of `a_i` and `a_i*` are closed geodesics in the flat part of the `i`-th torus, away from the slit; the same for `S'`. In the product metric every `T_i` is a flat torus with a neighbourhood `T_i x D` isometric to
a product with a flat disc of radius `r`. We may take these disjoint. In polar coordinates replace the metric of `D` minus its centre by `ds^2 + f(s)^2 dtheta^2` on `[s_0, r)`, with `0 < s_0 < r`, `f` smooth, positive and convex, `f(s) = s` near `r` and `f'(s_0) = 0`. Its curvature is `-f''/f <= 0`, and the boundary circle is geodesic.
So `E` has a locally CAT(0) metric in which the boundary components are closed and locally convex. Hence `E` is aspherical and its boundary components are flat tori that are `pi_1`-injective. The pieces `J x S^1` are aspherical with `pi_1`-injective boundary. So `X_1` is aspherical with `pi_1`-injective boundary.

*Normal generation.* Let `N` be the normal subgroup of `pi_1(X_1)` generated by `t`. If the source curve of `T_i`, on the boundary of its neighbourhood, lies in `N`, then `pi_1(J)` lies in `N`, and so does the target curve. The curve `a x {z}`, for `a` a curve in `S` and `z` in `S'`, can be moved in `E` as long as
it does not meet a `T_j`, that is, as long as `z` is not in `B_j` when `a` meets `A_j`. Curves parallel to `a_1` meet only `A_7` (apart from being pushed across their own parallel copies, which is possible at a point `z` outside of the corresponding `B_j`). The complement of `B_7` in `S'` is connected. So:

- `a_1 x z` lies in `N` for all `z` not in `B_7`. The curves `B_0, B_1, B_2` are disjoint from `B_7`, so the source curves of `T_1` and `T_2` are in `N`. Hence `b_2` at `T_1` and `b_2*` at `T_2` are in `N`.
- Curves parallel to `b_2` meet only `B_2`. So `w x b_2` lies in `N` for all `w` not in `A_2`. `A_3` and `A_4` are disjoint from `A_2`. Hence `a_2` at `T_3` and `a_2*` at `T_4` are in `N`.
- Curves parallel to `a_2` meet only `A_4`. So `a_2 x z` lies in `N` for all `z` not in `B_4`. `B_5` and `B_6` are disjoint from `B_4`. Hence `b_1` at `T_5` and `b_1*` at `T_6` are in `N`.
- Curves parallel to `b_1` meet only `B_6`. So `w x b_1` lies in `N` for all `w` not in `A_6`. `A_7` is disjoint from `A_6`. Hence `a_1*` at `T_7` is in `N`.

The other curves: `a_1*` meets `A_0, A_1, A_2`. The complement of `B_0 u B_1 u B_2` in `S'` is connected and contains `B_7`. So `a_1* x z` is in `N` for all `z` in this complement. In the same way `a_2* x z` is in `N` for `z` outside of `B_3 u B_5 u B_6`, `w x b_1*` for `w` outside of `A_0 u A_5 u A_7`, and
`w x b_2*` for `w` outside of `A_1 u A_3 u A_4`; these complements are connected and contain `B_4`, `A_6` and `A_2`. So for `z` outside of all `B_j` the four standard curves of `S x z` are in `N`, hence so is the image of `pi_1(S x z)`. In the same way the image of `pi_1(w x S')` is in `N` for `w` outside of all `A_j`.

*Meridians.* `B_i` is a copy of one of the four standard curves of `S'`, so there is a closed curve `e` in `S'` that meets `B_i` exactly once; it may meet other `B_j`. Let `d` be a short arc in `S` that crosses `A_i` once and meets no other `A_j`, with ends `w, w'` outside of all `A_j`. The annulus `d x e` meets the union of the `T_j` in one point, on `T_i`. So `m_i` is, up to conjugation of
the factors, the product of `w x e` and the inverse of `w' x e`, which are in `N`. So all `m_i`, `i = 0, ..., 7`, lie in `N`.

Therefore the image of `pi_1(E)` in `pi_1(X_1)/N` is a quotient of `pi_1(S x S')`, in which both factors die. The groups of the seven pieces `J x S^1` lie in `N` as well. Every piece is glued to `E` along one connected boundary component, so `pi_1(X_1)` is generated by these groups up to conjugation, and `N = pi_1(X_1)`. []

## Step 3. Pieces for hypersurfaces

Let `𝒞` be the smallest class of closed connected aspherical manifolds, closed under diffeomorphism, that contains the circle and that contains `Y`, `dim Y >= 2`, whenever `Y` has finitely many good hypersurfaces in `𝒞` whose groups together normally generate `pi_1(Y)`. There is at least one such hypersurface, since `pi_1(Y)` is not trivial. All tori are in `𝒞`: use the coordinate subtori of codimension 1.

**Lemma 3.** For every `Y` in `𝒞` there is an aspherical manifold `X_Y` of dimension `dim Y + 3` with connected `pi_1`-injective boundary `Y x t x m`, where `t` and `m` are circles, such that `<<t>> = pi_1(X_Y)`.

*Proof.* For the circle take `X_1` of Lemma 2, with `Y = c`. Let `dim Y >= 2`, with good hypersurfaces `Y_1, ..., Y_q` as in the definition, and suppose the lemma holds for them. Form `(Y x I)°` as in Step 1, with meridians `m_i`, and
multiply by the torus `t x m`. The boundary component `Y_i x m_i x t x m` is filled with `X_{Y_i} x m`, where the two circles of `X_{Y_i}` are `t` and `m_i`, in this order. The end `Y x 1 x t x m` is filled with `Y x J`, where the meridian `x` of `J` goes to `t` and the longitude to `m`. The result is `X_Y`. Its boundary is
`Y x 0 x t x m`. By Lemma 1 it is aspherical with `pi_1`-injective boundary. Kill `t`. Then the groups of `X_{Y_i}` die, so `m_i` and `pi_1(Y_i)` die, and `pi_1(J)` dies, so `m` dies. By Lemma 1 what is left of `(Y x I)°` is a quotient of `pi_1(Y)` in which the groups `pi_1(Y_i)` die, so it is trivial. All fillings are glued along one connected
boundary component, so the whole group dies. []

## Step 4. Davis' manifold and its walls

Let `Z` be a connected aspherical `n`-manifold, `n >= 2`, with nonempty connected boundary, and `L` a flag triangulation of the boundary, smooth, whose vertices are coloured with `n` colours so that adjacent vertices have different colours. (The barycentric subdivision of any smooth triangulation is an example; the colour is the dimension.) For a simplex `r` of `L` let `Z_r` be its
dual cell in the boundary, a disc of dimension `n - 1 - dim r`. Let `e_1, ..., e_n` be the standard basis of `(Z/2)^n`, and `M = Z x (Z/2)^n / ~`, where `(z, v) ~ (z, v + e_i)` if `z` lies in `Z_s` for a vertex `s` of colour `i`. The images of the `Z x v` are the *chambers*. The group `(Z/2)^n` acts on `M` by translation of `v`.
Let `F_i` be the set of fixed points of `e_i`. It is the union of the images of the `Z_s x v` with `s` of colour `i`. For a nonempty set `A` of at most `n - 1` colours, a *wall of type `A`* is a component of the intersection of the `F_i`, `i` in `A`. A *wall* without a type is one with a single colour.

*The model.* If `S` is a flag triangulation of the `(k-1)`-sphere, as a PL manifold, with a proper colouring by `k` colours, let `P(S)` be the space made in the same way from the cone on `S`, a `k`-disc. For `k = 1`, `S` is two points of the same colour and `P(S)` is a circle. For the model we use topological statements only.

**Lemma 4.** (i) `M` is a closed aspherical smooth manifold with a smooth action of `(Z/2)^n`, and the chambers are `pi_1`-injective.
(ii) A wall of type `A` is a smooth closed submanifold of dimension `n - |A|` and is homeomorphic to `P(Lk(r))` for a simplex `r` with set of colours `A`. The walls are good hypersurfaces of `M`. If `j` is not in `A` and `|A| <= n - 2`, the walls of type `A u {j}` in a wall `Y` of type `A` are good hypersurfaces of `Y`.
(iii) `pi_1(M)` is normally generated by the groups of the chambers and of the walls. If `Y` is a wall of type `A`, `|A| <= n - 2`, then `pi_1(Y)` is normally generated by the groups of the walls of types `A u {j}` in `Y`.
(iv) All walls of all types are in `𝒞`.

*Proof.* (i) is the reflection group trick, M. Davis, *The geometry and topology of Coxeter groups*, Theorem 11.1.1: `M` is the quotient of `U(W, Z)`, with `W` the right-angled Coxeter group of `L`, by the kernel of the map `W -> (Z/2)^n` given by the colours. The kernel is torsion-free, because
the vertices of a simplex have different colours. `M` retracts onto each chamber by folding. `M` is smooth by loc. cit., Proposition 11.1.3 (iv), and `W` acts smoothly on `U(W, Z)` by Remark 10.1.11. The kernel acts freely by diffeomorphisms, so `(Z/2)^n` acts smoothly on `M`. In the interior of a chamber the smooth structure is that of `Z`.

(ii) The fixed points of a smooth action of a finite group are smooth submanifolds. Near a point of `Z_r x v`, with `r` maximal, the action is that of the coordinate reflections for the colours of `r`, so the dimension is `n - |A|`. Dual cells of vertices of the same colour are disjoint. A smooth triangulation is combinatorial (J. H. C. Whitehead), so the link of `r` is a flag triangulation of a sphere of dimension `n - 1 - |A|`, properly
coloured by the other colours, all of which occur. So the component that contains `Z_r x v` is the union of the `Z_r x v'`, for all `v'` that differ from `v` in colours outside of `A`, and it is homeomorphic to `P(Lk(r))`. Under this homeomorphism the walls of type `A u {j}` in `Y` are the walls of colour `j` of the model.

So it is enough to show that the walls of `M`, and of the models, are two-sided, aspherical and `pi_1`-injective. *Two-sided:* the two sides of `F_i` differ in the coordinate `i` of `v`. *Injective:* the universal cover is `U(W~, Z~)` for the lifted triangulation, which is again a flag complex, because stars map isomorphically. For a lift `a` of the vertex `s` the disc `Z_a`
meets `Z_b`, `b != a`, only if `b` is in the link of `a`. The reflection `a` fixes `Z_a`, and the group `W_Lk` of the link is a special subgroup. The link is a full subcomplex, because the complex is a flag complex. So the translates of `Z_a` under `W_Lk` form a copy of `U(W_Lk, Z_a)`, which is open and closed in the fixed set of `a`; it is the component of the preimage of the wall that contains `Z_a`. It is contractible, because the link is a flag complex (loc. cit., Theorem 9.1.4).

(iii) Let `N` be the normal subgroup generated by the groups of the chambers and of the walls. Choose a base point in every chamber and work with homotopy classes of paths between base points modulo `N`. As the groups of the chambers are in `N`, there is one class `c_s(v)` of paths that go from the chamber `v` to `v + e_i` through `Z_s` once, where `i` is the colour of `s`. A loop in
general position is a product of such paths. The following hold modulo `N`.
- `c_s(v + e_i)` is inverse to `c_s(v)`.
- If `s` and `s'` are adjacent, with colours `i` and `j`, then going through `Z_s` and then `Z_s'` is the same as the other order, because `Z_s` and `Z_s'` meet in codimension 2.
- If `s` and `s'` have the same colour and are both adjacent to a vertex `u`, then `c_s(v) = c_s'(v)`: the loop that goes through `Z_s` and back through `Z_s'` can be pushed into the wall that contains `Z_u x v`.
- If `s` and `s'` have the same colour `i`, then `c_s(v) = c_s'(v)`. Indeed the boundary of `Z` is a connected manifold, so there is a chain of top simplices of `L` in which consecutive ones share a face of codimension 1. Each has exactly one vertex of colour `i`. If these vertices differ for two consecutive simplices, both are adjacent to every vertex of the
  common face, which is not empty as `n >= 2`.

So the class depends only on the colour, `c_i(v)`, and any two colours are adjacent somewhere. Hence loops modulo `N` are loops in the 1-skeleton of the `n`-cube modulo its squares, and these are all trivial. This proves the first statement. The proof is topological and works for the model `P(S)` of dimension `k >= 2` too; there the chambers are discs, and `S` is connected.
By (ii) this is the second statement.

(iv) Downward induction on `|A|`. If `|A| = n - 1`, a wall of type `A` is a circle. If `|A| <= n - 2`, it has finitely many walls of types `A u {j}`, which are in `𝒞` by induction, are good by (ii), and normally generate by (iii). []

## Step 5. The manifold

Let `H` be as in the claim. It is torsion-free, so an element `h` other than 1 has infinite order. Choose `n >= 4` and an orientable smooth `n`-manifold `V_H`, homotopy equivalent to a finite aspherical complex for `H`, made of handles of index at most `n - 2`. A regular neighbourhood in euclidean space will do if `n` is large. If the complex has
dimension 2, every `n >= 4` is possible: attach orientable 1-handles and then 2-handles. The boundary of `V_H` is connected, and its fundamental group maps onto `H`, since `V_H` is obtained from a collar of the boundary by handles of index at least 2. So `h` is represented by an embedded curve in the boundary with a neighbourhood `S^1 x D^{n-2}`.

Let `V` be the union of `J x T^{n-3}` and `V_H`, glued along neighbourhoods `S^1 x D^{n-2}` in the boundaries of the curve `x`, the meridian of `J`, and of the curve `h`. Both curves have infinite order, so `V` is aspherical, with group the amalgam of `pi_1(J) x Z^{n-3}` and `H` over `x = h`. The boundary of `V` is connected. Let `Y_0` be the boundary torus
of `J x T^{n-3}`, pushed into the interior. It is an `(n-1)`-torus `x x T^{n-2}`, a good hypersurface of `V`, and `x` is homotopic to `h` in `V`.

Let `M` be the manifold of Step 4 for `Z = V`, with `L` the barycentric subdivision of a smooth triangulation of the boundary of `V`. Every chamber contains a copy of `Y_0`, which is good in `M`, since the chamber is `pi_1`-injective. In the chamber `v = 0` take two more parallel copies `Y_1` and `Y_*`. Let `Y_2, ..., Y_q` be all walls of `M` and the copies of `Y_0` in all chambers.
All of them are in `𝒞`, and `Y_1` and `Y_*` are disjoint from each other and from `Y_2, ..., Y_q`.

Let `u` and `t` be circles. Form `B = (M x u)°` with the hypersurfaces `Y_1, ..., Y_q` at levels `u_1, ..., u_q`, with meridians `m_1, ..., m_q`. Then `Y_* x u` lies in the interior of `B` and is a good hypersurface: it is `pi_1`-injective already in `M x u`. Form `D = (B x t)°` with the single hypersurface `Y_* x u` at the
level `t_0`, with meridian `m_*`. By Lemma 1, applied twice, `D` is aspherical of dimension `n + 2`, and its boundary components, which are `Y_i x m_i x t` and `Y_* x u x m_*`, are `pi_1`-injective. Fill them as follows.

- `Y_* x u x m_* = T^{n-2} x (x, u, m_*)` with `T^{n-2} x X_1`, where the curve `t` of Lemma 2 goes to `x`.
- `Y_1 x m_1 x t = T^{n-2} x (x, t, m_1)` with `T^{n-2} x X_1`, where the curve `t` of Lemma 2 goes to `x`.
- `Y_i x m_i x t`, for `i >= 2`, with `X_{Y_i}` of Lemma 3, whose circles `t` and `m` go to `t` and `m_i`.

The gluing maps are linear maps of tori or the identity of `Y_i` times a torus, so they are diffeomorphisms, and the result `P` is a closed smooth manifold of dimension `n + 2`.

*Aspherical.* Every gluing is along a boundary component of `D` that is aspherical and `pi_1`-injective from both sides. From the side of `D` this is Lemma 1: for `Y_* x u x m_*` directly, and for `Y_i x m_i x t` by the statement on `Y_i x m_i` in `B` and then the statement on `F x C`, with `F = Y_i x m_i` and `C = t`.
From the side of the fillings it is Lemma 2, times `T^{n-2}`, and Lemma 3. So `P` is aspherical and `pi_1(D)` injects into `pi_1(P)`.

**The copies of `H`.** Choose `u'` different from all `u_i` and `t'` different from `t_0`. For each chamber `v` the set `V_H x v x u' x t'` lies in `D`. Its group injects into `pi_1(M x u x t)`, so into `pi_1(D)` and `pi_1(P)`. This gives `2^n` subgroups isomorphic to `H`. Let `N` be the normal closure of their union in `pi_1(P)`.

1. *The curve `x` of `Y_*` and of `Y_1` lies in `N`.* Take the curve on the boundary of the neighbourhood that was removed, at a point of the meridian that lies to the side of `Y_*` or `Y_1` in `M`. So it is a curve in `M`, in the chamber `v = 0`, at fixed levels of `u` and `t`, and in `M` it is disjoint from all `Y_i` and from `Y_*`. So it can be moved in `D` to the levels `u'` and `t'`. In `V x u' x t'` it is homotopic to `h`.
2. By Lemma 2 the groups of the two fillings with `X_1` lie in `N`, up to the factor `T^{n-2}`. So `N` contains `m_*`, `m_1`, the curve `u` near `Y_*`, and the curve `t` near `Y_1`.
3. *All curves `b x t`, with `b` in `B` and outside of `Y_* x u`, lie in `N`.* `B` is connected. When `b` crosses `Y_* x u`, the curve crosses `Y_* x u x t_0` in one point, and its class changes by a conjugate of `m_*` or its inverse, which is in `N`.
4. So for `i >= 2` the group of `X_{Y_i}` lies in `N`, by Lemma 3. In particular `m_i` and `pi_1(Y_i)` lie in `N`.
5. All meridians are in `N`. So the image of `pi_1(D)` in `pi_1(P)/N` is a quotient of `pi_1(M) x <u> x <t>`, and `u` and `t` die. The groups of the walls die by 4. In each chamber `H` dies, so `x = h` dies and with it `pi_1(J)`; the factor `Z^{n-3}` lies in the group of the copy of `Y_0` and dies by 4. So the groups of the chambers die, and
   by Lemma 4 (iii) `pi_1(M)` dies.
6. Now the factors `T^{n-2}` in 2 die too. Every filling is glued along one connected boundary component, so `pi_1(P)/N` is trivial.

This proves the claim, with `dim P = n + 2`, which is any number `>= 6` if `H` has a finite aspherical 2-complex. QED
