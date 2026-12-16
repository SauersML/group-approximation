---
rg: 2
id: clusters-and-wreath-lattices-hide-a-finite-extension
kind: route
title: Take the full preimage of the generators, so that the extension class disappears from the graph; and embed the extension in the full wreath product, where it becomes a uniform lattice next to the direct product
target: one-cayley-graph-for-a-sofic-and-a-nonsofic-group
requires:
  - thom-deligne-extensions-nonsofic-in-genus-at-least-5
  - rigid-cayley-graph-is-approximable-iff-group-is-sofic
---
Notation of the target.

## 1. One graph

`T` is finite and symmetric, `1` is not in `T`, and `T` generates `E`: it contains `F` without `1` and a preimage of every element of `S`. Two different elements `x, y` of `E` are joined in `Cay(E,T)` exactly if `x^-1 y` is in `T`, that is, if `p(x)^-1 p(y)` is in `S ∪ {1}`. So whether `x` and `y` are joined depends only on `p(x)` and `p(y)`. Choose for every `g` in `G` a bijection of `p^-1(g)` with `F`. This gives a bijection `E -> G x F` over `G`, and by the same description for the extension `G x F` it is an isomorphism of graphs. QED

## 2. Perfect pictures

Let `G` be residually finite. Choose normal subgroups `G_1 > G_2 > ...` of finite index with intersection 1. For `r >= 1` the ball of radius `2r+1` in `G` meets `G_n` only in 1 if `n` is large. Then the projection `G -> G/G_n` is injective on every ball of radius `r`, and it maps the subgraph of `Cay(G,S)` induced on this ball isomorphically to the subgraph of `Cay(G/G_n, S)` induced on the ball of radius `r` around the image: if the images of `x, y` are joined, then `x^-1 y s^-1` is in `G_n` for some `s` in `S`, it has length at most `2r+1`, so `x^-1 y = s`. Replacing vertices by clusters we get the same for `Y_n = Cay(G/G_n x F, (S ∪ {1}) x F without 1)` and the graph of part 1; for large `n` the set `S ∪ {1}` is mapped injectively, so `Y_n` is the cluster graph of `Cay(G/G_n, S)`. All balls of radius `r` in `Y_n` are right. QED

## 3. Two lattices in one group

`G` is countable and `F` finite, so `K = F^G` with the product topology is a compact metrizable group, and `H = K x| G`, with `K` open and `G` discrete, is locally compact and second countable. Here `(g.f)(x) = f(g^-1 x)` and `(f,g)(f',g') = (f (g.f'), g g')`.

*The direct product.* The constant maps form a subgroup of `K` isomorphic to `F` and are fixed by `G`. Together with `G` they form a subgroup `L_0` of `H` isomorphic to `G x F`.

*The extension* (Krasner and Kaloujnine). Choose a map `s : G -> E` with `p(s(x)) = x`. For `e` in `E` put

`f_e(x) = s(x)^-1 e s(p(e)^-1 x)`, `j(e) = (f_e, p(e))`.

Then `p(f_e(x)) = x^-1 p(e) p(e)^-1 x = 1`, so `f_e(x)` is in `F`. For `e, e'` in `E`

`f_e(x) f_e'(p(e)^-1 x) = s(x)^-1 e s(p(e)^-1 x) s(p(e)^-1 x)^-1 e' s(p(e')^-1 p(e)^-1 x) = f_(ee')(x)`,

so `j` is a homomorphism. If `j(e) = 1`, then `p(e) = 1` and `s(x)^-1 e s(x) = 1`, so `e = 1`. So `j` is injective. Let `L_1 = j(E)`.

*Both are uniform lattices.* For `L = L_0` and `L = L_1` the group `L ∩ K` is finite, of order `|F|`, and `K` is open, so `L` is discrete. `L` maps onto `H/K = G`, so `H = L K` with `K` compact, and `L` is uniform. The space `L\H` is the quotient of `K` by the finite group `L ∩ K` acting by left translation, so the covolume is `vol(K)/|F|` for both. QED

## 4. Deligne's extension

`Sp(2g,Z)` is residually finite (reduce modulo integers), finitely presented and infinite. The kernel of `E -> G` is `Z/mZ`, of order `m`. So parts 1 and 2 give the common Cayley graph and the perfect finite pictures. `E` is finitely presented as an extension of a finitely presented group by a finite group. For `g >= 5` and `m >= 3` it is not sofic by the Remark after Corollary C in Thom's preprint (`thom-deligne-extensions-nonsofic-in-genus-at-least-5`). This is part 4.

*Part 5.* By `rigid-cayley-graph-is-approximable-iff-group-is-sofic`, part 3, the finitely generated group `E`, which is not sofic, has a Cayley graph `X'` of finite degree that is not a limit of finite graphs. The identity of `E` is a biLipschitz map between the vertex sets of `X` and `X'`.

*Part 6* is part 3 for this extension, together with part 4.

## 5. Gelander's Conjecture 7.4

Let `H`, `L_0` and `L_1` be as in Section 3 for Deligne's extension. In the conjecture take the uniform lattice `L_1` and `N = 1`. Then `L_1/N` is not sofic. The invariant random subgroup induced from `N = 1` is the random subgroup `h N h^-1`, so it is the point mass `δ` at the trivial subgroup. We show that `δ` is co-sofic, that is, a limit of invariant random subgroups supported on lattices.

Let `D_n` be the subgroup `G_n` of the factor `G` of `L_0 = G x F`, with `G_n` as in Section 2. It is normal of finite index in `L_0`, so it is a uniform lattice in `H`, and `L_0` normalizes it. Let `μ_n` be the law of `h D_n h^-1`, where `h L_0` is random with respect to the invariant probability measure on `H/L_0`. It is conjugation invariant and supported on lattices. Every `h` can be taken in the compact set `K`, since `H = K L_0`. Let `C` be a compact subset of `H`. The set `L_0 ∩ K^-1 C K` is finite, so for large `n` it meets `D_n` at most in 1. Then `h D_n h^-1 ∩ C` is contained in `{1}` for all `h` in `K`. So `μ_n` converges to `δ` in the Chabauty topology. QED

## 6. The remarks in smaller genus

Let `g >= 2`, `m >= 3`. By Deligne every subgroup of finite index in the preimage of `Sp(2g,Z)` in the universal cover contains `2Z`. The image `Q` of `2Z` in `Z/m` is not trivial, since `m` does not divide 2. Each subgroup of finite index in `E` contains `Q`. So `E` is not residually finite, and no subgroup of finite index is torsion-free. A finitely generated linear group over a field is residually finite (Malcev), so `E` is not linear. The group `G x Z/m` embeds in `GL(2g,C) x C^*`, so it is linear in characteristic 0, and it is residually finite and virtually torsion-free (Selberg).
