---
rg: 2
id: long-cyclic-amalgams-are-sofic-proof
kind: route
title: Cut the cycle along a free product into a chain of two and a chain of at least three groups, and map both chains to amenable iterated wreath products that agree on the cut
target: long-cyclic-amalgams-are-sofic
requires:
  - amalgams-with-retract-kernels-are-sofic
---
## 0. Conventions

**Induced semidirect products.** Let `P` be a group, `H <= P`, and let `H` act on a group `N` by automorphisms,
written `h.n`. Let `B` be the group of all functions `f : P -> N` with `f(gh) = h^(-1).f(g)` for `g` in `P`,
`h` in `H`, whose support is a finite union of left cosets of `H`, with pointwise multiplication. `P` acts on `B` by
`(p f)(g) = f(p^(-1) g)`. Put `I(P, H, N) = B x| P`. For `n` in `N` let `f_n(h) = h^(-1).n` for `h` in `H` and
`f_n = 1` outside `H`. Then `n -> f_n` embeds `N` in `B`, and `h f_n h^(-1) = f_(h.n)`. We write `N` for this copy.
So:

* (I1) `I(P,H,N)` contains `P` and `N`, and `H` normalizes `N` through the given action;
* (I2) `B` is the restricted direct sum of the subgroups `p N p^(-1)`, one for each left coset `pH`; in particular
  for `pH` different from `qH` the groups `p N p^(-1)` and `q N q^(-1)` commute;
* (I3) `B ∩ P = 1`, and `I(P,H,N)` is amenable if `P` and `N` are.

For `x` in the group `B x| P`, its `B`-part and `P`-part are the factors in `x = f p`.

**The input groups.** Fix `i`. By (H3), `r_i` is injective on `A_i`; by (H2) it is injective on `B_i`. We identify
`A_i` and `B_i` with their images in `L_i`. Put `N_i = ker rho_i`. By (H3) and (H4),

`L_i = N_i x| A_i`, `B_i <= N_i`, so `A_i ∩ B_i = 1` in `L_i`, and hence also in `G_i`.

`N_i` is amenable, as a subgroup of `L_i`.

**Free products of residually solvable groups are residually solvable.** Let `P = *_i P_i` with all `P_i`
residually solvable and `g` in `P` nontrivial, written as a reduced word. There is an `n` such that all letters of
`g` are nontrivial in `P_i/P_i^(n)`. So `g` survives in `*_i P_i/P_i^(n)`. The kernel of the map from this
group to the direct sum of the `P_i/P_i^(n)` meets every conjugate of a factor trivially, so it is free by
Kurosh's theorem. So `*_i P_i/P_i^(n)` has a free normal subgroup `D` with solvable quotient. Some derived subgroup of
`*_i P_i/P_i^(n)` lies in `D`, and free groups are residually solvable. So `*_i P_i/P_i^(n)` is residually solvable, and
`g` survives in one of its solvable quotients.

## 1. A free factor lemma

**Lemma 1.** Let a group `W` act on a tree `T` without inversions, let `Theta : W -> P` be a homomorphism that
is injective on every edge stabilizer, and let `U = ker Theta`. Let `E <= W`, and let `T_E` be an
`E`-invariant subtree of `T` such that

* (a) if two cells (vertices or edges) of `T_E` lie in one `W`-orbit, they lie in one `E`-orbit;
* (b) for every cell `x` of `T_E`, `Theta` is injective on `E_x`, and `Theta(E) ∩ Theta(W_x) = Theta(E_x)`.

Then `U ∩ E` is a free factor of `U`. Moreover `U` is the free product of a free group and of groups
`U ∩ W_v`, for some vertices `v` of `T`.

*Proof.* Put `U_E = U ∩ E`. First, if `x`, `y` are cells of `T_E` and `u x = y` with `u` in `U`, then `x` and `y`
lie in one `U_E`-orbit. Indeed by (a) there is `h` in `E` with `h x = y`. Then `h^(-1) u` is in `W_x`, and
`Theta(h^(-1) u) = Theta(h^(-1))` lies in `Theta(E) ∩ Theta(W_x) = Theta(E_x)`, so it equals `Theta(s)` with `s`
in `E_x`. Put `u' = h s`. Then `u'` is in `E`, `Theta(u') = 1`, and `u' x = h x = y`.

This holds for vertices and, as there are no inversions, for oriented edges. So the graph map
`Y' = U_E \ T_E -> Y = U \ T` is injective, and `Y'` is a connected subgraph of `Y`. By (b), `U_E` acts freely on
`T_E`. By hypothesis `U` meets every edge stabilizer trivially. Choose a maximal tree `M'` of `Y'` and extend it to
a maximal tree `M` of `Y`; then `M ∩ Y' = M'`, because `M'` is maximal in `Y'`. Lift `M'` to a subtree of `T_E` and extend this lift to a lift of `M` in `T`. For each
edge `y` of `Y` outside `M` choose, as in Bass--Serre theory, an element `t_y` of `U`; for `y` in `Y'` the lifted
edge can be taken in `T_E`, and then `t_y` can be taken in `U_E`. The structure theorem gives

`U = (*_v (U ∩ W_v)) * F(t_y : y not in M)`, `U_E = F(t_y : y in Y', y not in M')`,

where `v` runs over the lifts of the vertices of `Y`. So `U_E` is a free factor. ∎

A free factor is a retract.

## 2. Chains

Let `l >= 2`, and let `K_1, ..., K_l` be groups among the `G_i` that are consecutive in the cycle, with the
data `L_1, N_1, ...` renumbered accordingly. Let

`C = K_1 *_(Y_1) K_2 *_(Y_2) ... *_(Y_(l-1)) K_l`,

where `Y_(i-1)` denotes the subgroup `A` of `K_i` and `Y_i` the subgroup `B` of `K_i`, and where `B` of `K_i` is
identified with `A` of `K_(i+1)`. So `Y_0, ..., Y_l` are abelian, `L_i = N_i x| Y_(i-1)`, and `Y_i <= N_i`.

Let `T` be the Bass--Serre tree of `C`. It contains a path `pi` with vertices `v_1, ..., v_l` and edges
`e_1, ..., e_(l-1)`, with stabilizers `K_i` and `Y_i`, and `pi` meets every orbit of cells exactly once.
Let `E = <Y_0, Y_l>` and let `T_E` be the union of all `g pi`, `g` in `E`.

**Lemma 2.** `E` is the free product `Y_0 * Y_l`. `T_E` is a subtree that satisfies (a) of Lemma 1. The stabilizers
in `E` are `Y_0` for `v_1`, `Y_l` for `v_l`, and trivial for all other cells of `pi`.

*Proof.* `T_E` is connected, since `y pi` meets `pi` for `y` in `Y_0` or `Y_l`. Every cell of `T_E` is an
`E`-translate of a cell of `pi`, and different cells of `pi` lie in different `C`-orbits. This gives (a). For `y`
in `Y_0`, `y` nontrivial, `y` is not in `Y_1`, so `pi` and `y pi` share the vertex `v_1` and have different edges
there. Hence `pi ∩ y pi = {v_1}`. In the same way `pi ∩ y pi = {v_l}` for nontrivial `y` in `Y_l`, because
`Y_l ∩ Y_(l-1) = 1`. Let `g = g_1 ... g_s` be a word with letters alternately nontrivial in `Y_0` and `Y_l`. The paths
`pi, g_1 pi, g_1 g_2 pi, ..., g pi` form a chain in which consecutive ones meet exactly in a common end point, and
the end points are used alternately. So their union is a path without backtracking of `s + 1` segments, each of length
`l - 1 >= 1`. So `g pi` is different from `pi`, `g` is nontrivial, and the only cell of `pi` that `g` can fix is the
common end point when `s = 1`. ∎

By conjugation it is enough to check (b) of Lemma 1 for the cells of `pi`.

## 3. The chain of two groups

Let `l = 2`. Let `P_1 = L_1`, let `Y_1 <= P_1` act on `N_2` by conjugation inside `L_2 = N_2 x| Y_1`, and put
`P_2 = I(P_1, Y_1, N_2)`. Then `P_2` contains `L_1` and `N_2 Y_1 = L_2`, and it is amenable. Let `Theta` be `r_1` on
`K_1` and `r_2` on `K_2`; the two agree on `Y_1`. So `Theta : C -> P_2` is defined. It is injective on `Y_1`.

*The image of `E`.* Elements of `Y_0` lie in different left cosets of `Y_1`, because `Y_0 ∩ Y_1 = 1`. By (I2),

`Q_2 := Theta(E) = (⊕_(y in Y_0) y Y_2 y^(-1)) x| Y_0`,

the restricted wreath product of `Y_2` by `Y_0`, with `Y_2` as the lamp group.

*Condition (b).* `v_1`: an element of `Q_2` in `P_1 = L_1` has trivial `B`-part, so `Q_2 ∩ L_1 = Y_0`. `e_1`:
`Q_2 ∩ Y_1 = Y_0 ∩ Y_1 = 1`. `v_2`: let `f y = f' y'` with `f` in the sum above, `y` in `Y_0`, `f'` in `N_2`, `y'` in `Y_1`.
Then `y = y'` is in `Y_0 ∩ Y_1 = 1`, and `f = f'` lies in `N_2`, the summand of the coset `Y_1`, so `f` is in `Y_2`. So
`Q_2 ∩ L_2 = Y_2`. `Theta` is injective on `Y_0` and `Y_2`.

*The kernel.* `Theta` restricted to `K_i` has kernel `ker r_i`, `i = 1, 2`.

## 4. The chain of at least three groups

Let `l >= 3`. Define `P_1 = L_1`, `P_2` and `Q_2` as in Section 3, applied to the first two groups `K_1`, `K_2`. Below, the
`B`-part of an element of `P_i` refers to `P_i = B x| P_(i-1)`, and the `B`-part of an element of `P` to `P = B x| P_l`. For `i = 3, ..., l` we define `P_i` from `P_(i-1)`,
together with the subgroup `H_(i-1) = <Y_0, Y_(i-1)>` of `P_(i-1)` and a homomorphism
`p_(i-1) : H_(i-1) -> Y_(i-1)` that is trivial on `Y_0` and the identity on `Y_(i-1)`:

* `H_(i-1)` acts on `N_i` through `p_(i-1)` followed by conjugation inside `L_i = N_i x| Y_(i-1)`, and
  `P_i = I(P_(i-1), H_(i-1), N_i)`. So `P_i` contains `P_(i-1)` and `N_i Y_(i-1) = L_i`.
* *`p_2` exists.* `H_2 = Q_2` is the wreath product of Section 3. Let `p_2` send `y t y^(-1)` to `t` for `y` in `Y_0`,
  `t` in `Y_2`, and `Y_0` to `1`. This is a homomorphism because `Y_2` is abelian and `Y_0` permutes the summands.
* *`p_i` exists for `i >= 3`.* `Y_0 <= H_(i-1)` acts trivially on `N_i`, so `Y_0` commutes with `Y_i <= N_i`. Also
  `Y_0 <= P_(i-1)` and `Y_i` lies in the `B`-part of `P_i`, so `H_i = Y_0 x Y_i`. Let `p_i` be the projection.

In particular (the first two sentences of the last item, for `i = l`) `[Y_0, Y_l] = 1` in `P_l`, since `l >= 3`.

Finally let `Y_0*` be a copy of `Y_0` with trivial action of `L_1`, put `P = I(P_l, L_1, Y_0*)`, and let
`mu : Y_0 -> Y_0*` be the identification with the summand of the coset `L_1`. So `L_1` centralizes `mu(Y_0)`. All
groups `P_i` and `P` are amenable. Define `Theta : C -> P` by

`Theta(g) = r_1(g) mu(rho_1(r_1(g)))` for `g` in `K_1`, `Theta(g) = r_i(g)` for `g` in `K_i`, `2 <= i <= l`.

The first formula is a homomorphism because `mu(Y_0)` is abelian and centralized by `L_1`. On `Y_1` it is `r_1`, by (H4).
So the formulas agree on `Y_1`, and they agree on `Y_i` for `i >= 2`. `Theta` is injective on each `Y_i`.

*The image of `E`.* `Theta(y) = y mu(y)` for `y` in `Y_0`, and `Theta(z) = z` for `z` in `Y_l`. Put
`mu_z(y) = z mu(y) z^(-1)`. As `z` commutes with `y`, `z Theta(y) z^(-1) = y mu_z(y)`. Since `Y_l` lies in the `B`-part of
`P_l` and `L_1 <= P_(l-1)`, we have `Y_l ∩ L_1 = 1`, so the elements of `Y_l` lie in different left cosets of `L_1`. So the
groups `mu_z(Y_0)`, `z` in `Y_l`, are different summands of the `B`-part of `P`. `Y_0` commutes with each
`mu_z(Y_0)`, because `Y_0` commutes with `z` and with `mu(Y_0)`. `Y_0` is abelian. So for finitely supported families
`t = (t_z)`, `z` in `Y_l`, `t_z` in `Y_0`,

`t -> Prod_z (t_z mu_z(t_z)) = (Prod_z mu_z(t_z)) (Prod_z t_z)`

is an injective homomorphism from `⊕_(Y_l) Y_0` to `P`. Its image meets `Y_l` trivially (compare `B`-parts) and is
normalized by `Y_l`, which permutes the coordinates by translation. So `Q := Theta(E)` is the restricted wreath
product of `Y_0` by `Y_l`, with `Theta(Y_0)` as the lamp group, and each element of `Q` is uniquely

`q = (Prod_z mu_z(t_z)) (Prod_z t_z) z_0`, `z_0` in `Y_l`.   (1)

*Condition (b).*

* `v_1`: let `q = g mu(rho_1(g)) = mu(rho_1(g)) g` with `g` in `L_1`. Compare `P_l`-parts: `(Prod t_z) z_0 = g` lies in `L_1 <= P_(l-1)`,
  and `Prod t_z` is in `Y_0 <= P_(l-1)`, so `z_0` is in `P_(l-1)`. As `z_0` is in the `B`-part of `P_l`, `z_0 = 1`.
  Compare `B`-parts: `Prod_z mu_z(t_z) = mu(rho_1(g))`, so `t_z = 1` for `z` different from `1`. So `q = Theta(t_1)`. Hence
  `Q ∩ Theta(K_1) = Theta(Y_0)`.
* `v_i` for `2 <= i <= l`: `Theta(K_i) <= L_i <= P_i <= P_l`. If `q` is in `P_l`, all `t_z` are trivial and `q = z_0`. If
  `i < l`, then `L_i <= P_(l-1)`, so `z_0 = 1`. So `Q ∩ Theta(K_i) = 1` for `2 <= i < l`, and
  `Q ∩ Theta(K_l) = Y_l`.
* `e_1`: `Q ∩ Theta(Y_1)` lies in `Theta(Y_0) ∩ Theta(Y_1)`. If `y mu(y) = y_1` with `y` in `Y_0`, `y_1` in `Y_1`, then
  `mu(y) = 1`, so `y = 1`. `e_i`, `2 <= i <= l-1`: `Q ∩ Theta(Y_i)` lies in `Q ∩ Theta(K_i) = 1`.
* `Theta` is injective on `Y_0`, since the `P_l`-part of `y mu(y)` is `y`, and on `Y_l`, since `r_l` is injective there.

*The kernel.* `Theta` restricted to `K_i` has kernel `ker r_i` for every `i`.

## 5. Conclusion

Return to the cycle `G_1, ..., G_k`, `k >= 5`. Write `X_i` for `A_i`, so that `B_i` is identified with `X_(i+1)`. Let `V` be
the chain `G_1, G_2` and `V'` the chain `G_3, ..., G_k`, which has `k - 2 >= 3` groups. By Lemma 2,
`<X_1, X_3>` is the free product `X_1 * X_3` in `V` (here `Y_0 = X_1`, `Y_2 = X_3`) and in `V'` (here `Y_0 = X_3`,
`Y_l = X_1`). Let `E = X_1 * X_3`. Comparing presentations, `Gamma = V *_E V'`: the gluing maps `phi_1` and
`phi_3, ..., phi_(k-1)` are used inside `V` and `V'`, and `phi_2` and `phi_k` are used in `E`. So `V`, `V'` and all
`G_i` embed in `Gamma`.

Let `U` be the kernel of the map of Section 3 for `V`, and `U'` the kernel of the map of Section 4 for `V'`.

1. `V/U` and `V'/U'` are subgroups of amenable groups.
2. In both cases the image of `E` is the restricted wreath product `X_3 wr X_1` with lamp group `X_3`, and the
   map from `E` is the canonical one: `x` in `X_1` maps to the shift `x`, and `t` in `X_3` maps to the lamp `t` at the identity.
   For `V` this is the description of `Q_2`, with shift group `Y_0 = X_1` and lamp group `Y_2 = X_3`. For `V'` the roles of the
   two ends are exchanged: the shift group is `Y_l = X_1`, the lamp group is `Y_0 = X_3`, and by (1) `Theta(t)` is the lamp
   `t` at the identity and `z Theta(t) z^(-1)` the lamp `t` at `z`. So `U ∩ E = U' ∩ E` is the kernel of the canonical map
   `X_1 * X_3 -> X_3 wr X_1`.
3. By Lemma 1, `U` and `U'` are free products of a free group and of conjugates of subgroups `ker r_i`. By (H1) and
   Section 0 they are residually solvable.
4. By Lemma 1, `U ∩ E` is a free factor, hence a retract, of `U` and of `U'`.

So `amalgams-with-retract-kernels-are-sofic` applies, and `Gamma` is sofic.
