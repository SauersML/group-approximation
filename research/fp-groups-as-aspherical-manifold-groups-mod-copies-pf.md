---
rg: 2
id: fp-groups-as-aspherical-manifold-groups-mod-copies-pf
kind: route
title: If one circle x dies in the 4-manifold with the commuting surface, the four copies of H merge into one copy of H/<<h>>
target: fp-groups-as-aspherical-manifold-groups-mod-copies
requires:
  - closed-aspherical-n-manifold-generated-by-copies
  - torsion-free-nonsofic-hyperbolic-group
---

Steps 1 to 4 prove part 1 of the claim, for any `E`. Step 5 gives a group `E` for part 3; only this step uses a preprint (Sandhu and Thom). We use the construction, the notation and the lemmas of `closed-aspherical-n-manifold-generated-by-copies-pf`, called *the earlier page*, and not only its statement. "Dies" and (G) are as there. `<<...>>` is the normal closure. Two letters have two meanings: in Step 2 `F` is the surface in the boundary `x x F` of the earlier page, and in `x x E` the letter `E` is the small disc of that page; everywhere else `F` is the free group of Step 1 and `E` is the given group.

## Step 1. The group H

Let `F` be the free group on the generators of `Gamma`, and let `r_1, ..., r_m` be the relators. We may assume that `m >= 1` and that no `r_j` is 1 in `F`: drop trivial relators, and if none is left, add a new generator together with the relator that is equal to it. Let `K_E` be a finite aspherical 2-complex with group `E`, and `e != 1` an element of `E`. `E` is torsion-free, since it has a finite-dimensional aspherical complex, so `e` has infinite order.

Take a wedge of circles with group `F` and `m` copies of `K_E`, and join the loop `r_j` to the loop `e` in the `j`-th copy by a cylinder. This is a finite 2-complex `K`. By (G), applied `m` times, it is aspherical, and the groups `F` and `E_1, ..., E_m` of its pieces inject into `H = pi_1(K)`. If all `E_j` die, what is left of `H` is `F/<<r_1, ..., r_m>> = Gamma`. Let `h` be the element `r_1 = e` of `H`. It lies in `E_1`, and `h != 1`.

## Step 2. What is left if one circle dies

Let `P` be the closed aspherical 4-manifold that the earlier page constructs from `H` and `h`: the union of `Y•` and two copies of `U`. It contains four copies `V x (i, j)` of `V`, with `i` in `{c, c'}` and `j` in `{d, d'}`, and the circles `x_d` and `x_d'`, where `x_j` lies in `x x E x (c, j)`. Each copy of `V` gives a subgroup `H_(i,j)` of `pi_1(P)`, isomorphic to `H`, and `x_j` is the element `h` of `H_(c,j)`, up to conjugation.

**Lemma 1.** *Let `W` and `L` be connected complexes and `L -> W` a map that is onto on `pi_1`. Join two copies of `W` by `L x [0, 1]`, with this map at both ends. Then the projection of the result to `W` is an isomorphism on `pi_1`.*

*Proof.* By van Kampen the group is the amalgam (pushout) of two copies of `pi_1(W)` along `pi_1(L)`, with the same surjective map to both. So it identifies the two copies. []

**Lemma 2.** *The projection `Y• -> V` induces an isomorphism from `pi_1(P)/<<x_d>>` to `H/<<h>>`. On each `H_(i,j)` it is, up to conjugation, the quotient map `H -> H/<<h>>`.*

*Proof.* Let `x_d` die.

(a) *All chambers die.* This is the proof of Lemma C of the earlier page; it uses only that `x` dies at `d`. Indeed, by (U) the copy of `U` at `d` dies, so `pi_1(F)` dies at `d`. So `y x A x d` dies, for `y` in `N_s`, `s = (W_1 < D_1)`, and then the chamber of `(t_0 < t_1 < W_1 < D_1)` dies by Lemma A, and one chamber after the other. So the groups of all pieces `A`, `B`, `X^f` and `X•` in all chambers die.

(b) *Replace the dead pieces by balls.* Let `A'` and `B'` be discs whose boundaries are divided into arcs `alpha_2, alpha_3` and `beta_0, beta_1` as for `A` and `B`, and `X' = A' x B'`, with the four mirrors defined in the same way. Let `Y'` be the union of all `N_s x X'^{f(s)}`. Maps `A -> A'` and `B -> B'` that are the identity on the boundary, and an extension `X• -> X'`, which exists because `X'` is contractible, give a map `Y• -> Y'` over `V`. `Y•` is built from the four copies of `V` by attaching the products `N_s x X^{f(s)}` along `N_s x (boundary of X^{f(s)})`, for `s` of length 1, 2, 3, 4, and `Y'` is built in the same way. For length 1 the `X^{f(s)}` are arcs and nothing changes. For length at least 2 each component `C` of `X^{f(s)}` has connected boundary, and its counterpart `C'` in `X'` is a ball. Attaching `N_s x C` along `N_s x (boundary of C)` gives a pushout with `pi_1(N_s) x pi_1(C)`. If `pi_1(C)` dies, this factor becomes `pi_1(N_s)`, which is also the group of `N_s x C'`; the circle `x` in `N_s` is not killed. The boundary of `C'` is the same circle if `C` is a surface, and simply connected if the dimension of `C` is 3 or 4. So, by induction over the length and by van Kampen, `pi_1(Y')` is the quotient of `pi_1(Y•)` in which the groups of these components die.

(c) *The group of `Y'`.* Let `N' = N - x x int(E)`. Let `N_23` be the union of the blocks of the strata of colours 2 and 3, `N_01` the union of the other blocks, and `S = N_23 n N_01`. So `N' = N_23 u N_01`. `N_01` is a neighbourhood of the 1-skeleton of `tau`, and `N_23` is the complement of an open neighbourhood of this 1-skeleton in `N'`. Both are connected and map onto `H` on `pi_1`:

- `pi_1(N_0) -> pi_1(N)` is onto, since the solid torus `x x D` adds no generator, and `pi_1(N) -> pi_1(V) = H` is onto. The 1-skeleton of `tau` carries `pi_1(N_0)`.
- `N_0` lies in `N'`, so `pi_1(N') -> H` is onto. A path or a loop in the 3-manifold `N'` can be pushed off a graph, so `N_23` is connected and `pi_1(N_23) -> pi_1(N')` is onto.

Map `A'` to the interval `[c, c']` such that `alpha_2` and `alpha_3` go homeomorphically onto it and all fibres are points or arcs, and `B'` to `[d, d']` in the same way. This gives a map over `V` from `Y'` onto

    Y'' = V x {c, c'} x {d, d'}  u  N_23 x [c, c'] x {d, d'}  u  N_01 x {c, c'} x [d, d']  u  S x [c, c'] x [d, d'].

To see this, look at a point `v` of `N'`, and let `f` be the set of colours of the blocks that contain it. The part of `Y'` over `v` is the product of `{c, c'}`, `alpha_3`, `alpha_2` or `A'`, if `f` contains neither 2 nor 3, only 2, only 3, or both, and of `{d, d'}`, `beta_1`, `beta_0` or `B'`, if `f` contains neither 0 nor 1, only 0, only 1, or both. The fibres of `Y' -> Y''` are points, arcs, and products of two arcs, so they are contractible. Hence this map of finite complexes is a homotopy equivalence.

Let `Z_1 = V x {c, c'} u N_23 x [c, c']`. By Lemma 1, with `W = V` and `L = N_23`, the projection `Z_1 -> V` is an isomorphism on `pi_1`. Now `Y'' = Z_1 x {d, d'} u L x [d, d']` with `L = N_01 x {c, c'} u S x [c, c']`, a subspace of `Z_1`. `S` is not empty, so `L` is connected, and `pi_1(L) -> pi_1(Z_1) = H` is onto because it is onto on `N_01 x c`. By Lemma 1 again, the projection `Y'' -> V` is an isomorphism on `pi_1`. So `pi_1(Y') = H`, by the projection to `V`.

(d) *End of the proof.* Let `Q` be the quotient of `pi_1(Y•)` by `x_d`, by `pi_1(F)` at `d`, and by all groups in (b). In `pi_1(Y') = H` the circles `x_d, x_d'` are conjugates of `h` or its inverse, and the groups `pi_1(F)` at `d` and `d'` are trivial, because the projection maps a slice `y x F` into the disc `y x D` in `N`. So `Q = H/<<h>>`, and `x_d'` is trivial in `Q`. The copies of `U` are attached along the connected boundaries `x x F`. The one at `d` dies, and by (a) all groups in (b) die, so `pi_1(P)/<<x_d>>` is the pushout of `Q` and the group of the second copy of `U`. In it `x_d'` dies, so this copy of `U` dies by (U). What is left is `Q`. []

*Test by homology.* Let `g` be a loop in `N_23`. Take `g` times `alpha_3` over the blocks of colour 2, `g` times `alpha_2` over the blocks of colour 3, and a copy of `A` at each point where `g` changes the colour. This surface shows that `g` has the same class at `(c, d)` and at `(c', d)`. As `pi_1(N_23) -> H` is onto, the copies of `H_1(H)` at these two corners agree, and in the same way, with `N_01` and `B`, all four agree, and by Lemma C of the earlier page they generate `H_1(P)`. Conversely `H_1(X_1) = Z` with `c = m = 0`, so `H_1(R) = 0`, `H_1(X•) = 0`, and `H_1(F) -> H_1(U) = Z` is zero, with `x` a generator. So `H_1(P) = H_1(H)`: one copy, not four. The first referee of this page also computed `H_1(Y')` by machine, which is the same group since `H_1(X•) = 0`, with the pattern of Step 2 of the earlier page and integer coefficients: `Z` for `V = S^1 x D^3`, and `Z^2` for `H = Z^2`, `h = (1, 0)`. (Both reviews of the earlier page say in a remark that only the class of `h` is identified. This remark is not right. The proof there does not use it.)

## Step 3. Dimension 4

Let `q : pi_1(P) -> H/<<h>> -> Gamma` be the composition of the map in Lemma 2 with the quotient map of Step 1, which exists as `h` lies in `E_1`. It is onto. Consider these `m` subgroups of `pi_1(P)`: the copies of `E_1, ..., E_m` in `H_(c,d)`. They are isomorphic to `E`, and they lie in the kernel of `q`. Let them die. Then `x_d` dies, since `h` lies in `E_1`. By Lemma 2 what is left is a quotient of `H/<<h>>` in which the images of `E_1, ..., E_m` die, so it is a quotient of `Gamma`. Hence their normal closure is the kernel of `q`. This proves the theorem for `n = 4`, with `M = P`.

## Step 4. Higher dimensions

**Lemma 3.** *Let `P = P_1 u P_2` be a closed aspherical `n`-manifold, `n >= 4`, glued along an injective `(n-1)`-torus `T`. Let `y` be an element of a basis of `pi_1(T)`, and let `Z` be a finite set of free loops in `P_1` that contains `y`. Then there is a closed aspherical `(n+1)`-manifold `P' = P'_1 u P'_2`, glued along an injective `n`-torus with a basis that contains `y`, such that `pi_1(P_1)` is a subgroup of `pi_1(P'_1)`, `y` and `Z` are in `P'_1`, and `pi_1(P')/<<Z>> = pi_1(P)/<<Z>>`, compatible with the maps from `pi_1(P_1)`.*

*Proof.* This is the construction of Lemma D of the earlier page. `T = T' x z` with `T' = y x T^{n-3}`. `P°` is `P` minus an open neighbourhood of `T' x (point)` in a collar of `T`, with meridian `m`, `u` is a circle, and

    P' = P° x u   u   T^{n-3} x X_1,        glued along T^{n-3} x (y x u x m), with t = y and c = u.

It is a closed aspherical manifold, and `P'_1 = P° x u` contains `P_1`, with `pi_1(P_1)` injective. If `Z` dies, `y` dies, so `X_1` dies, so `u` and `m` die. If `m` dies in `pi_1(P°)`, one gets `pi_1(P)`. The factor `T^{n-3}` of the second piece lies in its boundary, so it adds no generators, and all relations of the second piece hold in what is left. So what is left is `pi_1(P)/<<Z>>`. []

For `n = 4` take `Z = {x_d}` and `y = x_d`. As on the earlier page, `T` is the torus `x x a_i x m_i` in the copy of `U` at `d`, `P_2` is the piece `X_1` that fills it, and `x` can be moved from `T` through `x x Theta` into a copy of `V`. All four copies of `H` are in `P_1`. By induction there is for each `n >= 4` a closed aspherical `n`-manifold `M` that contains the groups `H_(i,j)`, with `pi_1(M)/<<Z>> = H/<<h>>`. Step 3 applies word for word. Smoothness is as on the earlier page.

## Step 5. A group E without sofic quotients

**Lemma 4.** *Let `C` be a class of groups. Suppose that some torsion-free hyperbolic group `G`, not cyclic, has a finite aspherical 2-complex, and that some `g != 1` in `G` goes to 1 under every homomorphism from `G` to a group in `C`. Then there is a group `E != 1` with a finite aspherical 2-complex such that every homomorphism from `E` to a group in `C` is trivial.*

*Proof.* Let `a_1, ..., a_k` be generators of `G`, none of them 1. Let

    B = < G, t_1, ..., t_k | t_i g t_i^-1 = a_i >.

As `G` is torsion-free this is a multiple HNN extension. `G` contains a free group `Phi` of rank 2, since it is torsion-free hyperbolic and not cyclic. We choose elements `r_1, ..., r_k` of `Phi` that are a basis of a free group `L_0` which meets the cyclic groups `<g>, <a_1>, ..., <a_k>` only in 1. This is possible: take `u, v` in `Phi` without common fixed points on the boundary of the free group `Phi`, and such that these points are not fixed by an element `!= 1` of `Phi` in one of the `k + 1` cyclic groups. For large `N` the limit set of `<u^N, v^N>` lies near the fixed points of `u` and `v`, so this group contains no element `!= 1` of the cyclic groups. It is free of rank 2, and contains free groups of rank `k`.

The elements `t_1, ..., t_k, r_1, ..., r_k` are a basis of a free subgroup of `B`: in a reduced word in them that contains some `t_i`, a pinch would be a part `t_i r t_i^-1` with `r` in `<g>`, or `t_i^-1 r t_i` with `r` in `<a_i>`, for some `r != 1` in `L_0`; there is none, so by Britton's lemma the word is not 1.

Let `B'` be a second copy of `B`, with elements `t'_i, r'_i`, and let `E` be the amalgam of `B` and `B'` with `t_i = r'_i` and `r_i = t'_i` for all `i`. By (G) it has a finite aspherical 2-complex: a complex for `G`, twice, with cylinders for the `t_i`, and a product of a graph and an interval for the amalgam. `E` contains `G`, so `E != 1`. Take a homomorphism from `E` to a group in `C`. Its restriction to `G` kills `g`, so all `a_i`, so `G`. In the same way it kills the copy of `G` in `B'`. So it kills all `r_i` and `r'_i`, and these are the `t'_i` and `t_i`. So it is trivial. []

For the class of sofic groups there is such a `G`, by the theorem of Sandhu and Thom (`torsion-free-nonsofic-hyperbolic-group`): since every finitely generated subgroup of a product of sofic groups is sofic, a group in which no `g != 1` dies in all sofic groups would be sofic. QED
