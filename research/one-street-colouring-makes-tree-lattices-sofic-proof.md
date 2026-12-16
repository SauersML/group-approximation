---
rg: 2
id: one-street-colouring-makes-tree-lattices-sofic-proof
kind: route
title: Open the horizontal loops with finite covers of the graph; what still closes up fixes the horizontal tree
target: one-street-colouring-makes-tree-lattices-sofic
requires:
  - almost-common-covers-transfer-soficity
---

Lemmas 1 and 2 are those of `almost-common-covers-transfer-soficity-proof`. As there, all maps to `X` are nowhere folded, so degrees are bounded, and for each `R` all but a small share of the vertices of `Z` have only right vertices within distance `R`, if the share `eps` of the others is small enough.

**Item 1.** Let `Z` be an almost common cover of `X` and `Y = A x B`, with maps `p` and `q`. At a vertex where both are right they give an isomorphism between two complete bipartite graphs. So `q` sends the horizontal edges there either all to horizontal or all to vertical edges of `Y`. Remove from `Z` all other vertices, with all cells
that contain them. As degrees are bounded, the share of vertices with a full link is still close to 1, and each connected piece now has one of the two behaviours. Keep the pieces with the behaviour for which the share is better. If `q` keeps the directions for arbitrarily small `eps`, compose `q` with the projections to `A` and `B`. If it exchanges them,
then `d = e`, and in the same way `X` almost carries `B` horizontally and `A` vertically; by item 2 it also carries `A` horizontally and `B` vertically.

Conversely, let `(Z_1,p_1,h)` be a horizontal structure and `(Z_2,p_2,k)` a vertical one, and let `P` be the fibre product of `p_1` and `p_2` over `X`. By Lemma 2, with `X` in the place of `Y`, `P -> X` is nowhere folded, and at all but a small share of the vertices `(z_1,z_2)` both coordinates are right. Send an edge or a square of `P` to
`A x B` by `h` of the first and `k` of the second coordinate. A horizontal edge goes to (edge) x (vertex), a vertical one to (vertex) x (edge), a square to a square, because the two horizontal sides of a square have the same image under `h` and the two vertical ones the same image under `k`. The map is injective on links. *Ends:* if two horizontal ends at `(z_1,z_2)` have the same
image, their first coordinates are equal, because `h` is injective on horizontal ends; so they have the same image in `X`, and then their second coordinates are equal, because `p_2` is nowhere folded. The same holds for vertical ends, with `k` and `p_1`. *Corners of squares:* the link in `P` embeds in the link in `X`, which has no double edges, so a corner is
determined by its two ends. Where both coordinates are right it is bijective on `d + e` ends, and both links are complete bipartite, so it is right. QED

**Item 2.** Let `A` and `A'` be finite connected graphs of degree `d`. By Leighton's theorem they have a common finite cover `C`. Given `(Z,p,h)` for `A`, let `Z'` be the pull-back of the covering `C -> A` along `h`. It is a finite covering of `Z`, so the shares do not change, and `Z' -> C -> A'` has all the properties required of `h`. QED

**Item 3.**

*The finite pictures.* Let `x` be a vertex of `X`, `(t,s)` a vertex of `T_d x T_e` over `x`, and let `S` be a finite set in `Gamma`. For each `gamma` in `S` choose a closed path `l_gamma` at `x` whose lift to `T_d x T_e` that starts at `(t,s)` ends at `gamma (t,s)`. Let `m` be larger than the lengths of these paths. The fundamental group of `A`
is free, hence residually finite. So there is a finite covering `A_m -> A` in which a closed path of `A` of length at most `m` lifts to a closed path only if it is contractible. Let `(Z,p,h)` be a horizontal structure with a small share `eps`, and let `P` be the pull-back of `A_m -> A` along `h`. This is a finite covering of `Z`; its
vertices are the pairs `(z,a)` with `h(z)` the image of `a`. The composition `P -> Z -> X` is nowhere folded with the same share of right vertices.

*The permutations.* Let `V` be the fibre of `P` over `x`. By Lemma 1 it is a share of `P` that is bounded below. Lifting `l_gamma` gives a map that is defined and injective on all but a small share of `V`. Complete it to a permutation `sigma(gamma)`. As in step 3 of `almost-common-covers-transfer-soficity-proof`, `sigma` is multiplicative on
`S` up to a small share of `V`.

*Fixed points.* Let `gamma` in `S` act nontrivially on `T_d`. Then it moves a vertex of `T_d` at some distance `r` from `t`. Let `R > r + m`. We show: if all vertices of `Z` within distance `2R` of `z` are right, then the lift of `l_gamma` to `P` at `(z,a)` does not close up.

Suppose that it does. Let `U_R` be the product of the balls of radius `R` around `t` and `s` in the two trees. It is simply connected, and its vertices have distance at most `2R` from `(t,s)`. So there is a map `phi : U_R -> Z` with `phi(t,s) = z` such that `p phi` is the covering `T_d x T_e -> X` on `U_R`: lift step by step, all vertices of `Z`
that are met are right. The map `h phi` is constant in the vertical direction, for edges by the condition on the sides of squares. So `h phi (t',s') = q(t')` for a map `q` from the ball of radius `R` around `t` to `A`, which is injective on the edge ends at each vertex.

- The lift of `l_gamma` to `Z` at `z` closes up, so `phi(gamma(t,s)) = z = phi(t,s)`. Then `phi gamma` and `phi` are two lifts of the same map, with the same value at `(t,s)`. So they agree on the product of the balls of radius `R - m`. Let `gamma_1` be the action of `gamma` on `T_d`. It follows that `q gamma_1 = q` on the ball of radius `R - m`
  around `t`.
- The path `h(l_gamma)`, read from `z` and with the vertical steps left out, is closed in `A` and has length at most `m`. Its lift to `A_m` at `a` is closed. So it is contractible in `A`. It is the image under `q` of a path in `T_d` from `t` to `gamma_1 t`. As `q` is injective on edge ends, this path is the lift of a contractible closed path to
  the universal cover of `A`, so it is closed: `gamma_1 t = t`.
- So `gamma_1` fixes `t` and preserves `q`. If it fixes a vertex at distance less than `R - m` from `t`, it fixes all edges there, because these have different images under `q`. By induction it fixes the ball of radius `R - m` pointwise. This contradicts `R - m > r`.

*Conclusion.* Let `S` grow and `eps` go to 0. In the limit we get a homomorphism from `Gamma` to a metric ultraproduct of finite symmetric groups, in which every `gamma` that acts nontrivially on `T_d` goes to an element at distance 1 from the identity. Countable subgroups of such an ultraproduct are sofic (Elek and Szabo). QED

**The remark on simple groups.** Let `N` be the kernel of the action of `Gamma` on `T_d`. If `N = Gamma`, then `Gamma` acts properly and cocompactly on `T_d x T_e` and trivially on `T_d`, which is impossible because `T_d` is infinite. So a simple `Gamma` has `N = 1`.
