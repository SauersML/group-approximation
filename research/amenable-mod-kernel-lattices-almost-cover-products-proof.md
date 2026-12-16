---
rg: 2
id: amenable-mod-kernel-lattices-almost-cover-products-proof
kind: route
title: Divide by the two kernels to get a product of two graphs, colour it, and cut along Folner sets
target: amenable-mod-kernel-lattices-almost-cover-products
requires:
  - almost-common-covers-transfer-soficity
---

Let `Theta_d` be the graph with two vertices and `d` edges between them.

**Step 0: a finite cover.** Let `Gamma'` be the subgroup of `Gamma_0` of the elements that preserve the two colours of vertices of `T_d` and those of `T_e`. It has index at most 4 in `Gamma_0`. Let `X'` be the corresponding finite cover of `X`. A finite cover of `X` is a common finite cover of `X` and itself, so `X ~ X'`. Let
`L'_i = L_i ∩ Gamma'`. The kernel of `Gamma'/(L'_1 x L'_2) -> Gamma_0/(L_1 x L_2)` is finite, because `L'_1 x L'_2` has finite index in `L_1 x L_2`. So `A = Gamma'/(L'_1 x L'_2)` is amenable. It is finitely generated.

**Step 1: a product of two graphs.** `Gamma` acts freely on `T_d x T_e`, as a group of deck transformations. If an element of `L'_1` fixes a point `t` of `T_d`, it fixes `(t,x)` for every `x`, so it is trivial. So `L'_1` acts freely on `T_d`, and `T_d -> P_0 = L'_1\T_d` is a covering of graphs. `P_0` is connected, every
vertex has degree `d`, and it is bipartite because `L'_1` preserves the colours. In the same way `Q_0 = L'_2\T_e`. So `W = P_0 x Q_0` is the quotient of `T_d x T_e` by `L'_1 x L'_2`, and `W -> X'` is a regular covering with deck group `A`.

**Step 2: colours.** `P_0` is a locally finite bipartite graph, possibly infinite and with multiple edges, in which all degrees are `d`. So its edges can be coloured with `d` colours such that the edges at each vertex have different colours. For finite graphs this is König's theorem. The infinite case follows by compactness: each
finite subgraph has such a colouring, since a finite bipartite graph with degrees at most `d` has one. The colours and the two sides give a covering `P_0 -> Theta_d`. In the same way there is a covering `Q_0 -> Theta_e`, so `W` covers `Theta_d x Theta_e`.

**Step 3: cutting.** Let `D` be a finite set of vertices of `W` with exactly one vertex over each vertex of `X'`. `A` acts freely on the vertices, so each vertex is `av` for exactly one `a` in `A` and `v` in `D`. There is a finite set `S` in `A` such that all cells that contain a vertex of `D` have all their vertices in `SD`. For `eps > 0`
let `F` be a finite nonempty subset of `A` such that `aS` lies in `F` for all `a` in `F` except a share `eps`. It exists because `A` is amenable. Let `Z` be the subcomplex of `W` of all cells whose vertices all lie in `FD`. If `aS` lies in `F` and `v` is in `D`, all cells of `W` that contain `av` lie in `Z`. So the coverings `W -> X'` and
`W -> Theta_d x Theta_e` restrict to maps on `Z` that are nowhere folded, and right at all vertices except a share `eps`. So `X' ~ Theta_d x Theta_e`.

**Item 1.** `P` has universal cover `T_d`, like `Theta_d`. By Leighton's theorem they have a common finite cover, and so do `Q` and `Theta_e`. The product of these covers is a common finite cover of `P x Q` and `Theta_d x Theta_e`. As `~` is an equivalence relation, `X ~ P x Q`.

**Item 2** follows, because `~` is transitive.

**Item 3.** Let `Z` be a connected common finite cover of `X` and `P x Q`. Then `pi_1(Z)` has finite index in `pi_1(P) x pi_1(Q)`, so it contains a product `K_1 x K_2` of finite index, with `K_1` acting trivially on the second tree and `K_2` on the first. The coverings identify the universal covers of `X` and of `P x Q`, and every
isomorphism between products of two trees of degrees at least 3 preserves or exchanges the factors. So `Gamma` has a subgroup of finite index that is such a product. QED
