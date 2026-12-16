---
rg: 2
id: rigid-graphs-are-limits-iff-their-group-is-sofic-proof
kind: route
title: Finite stabilizers make the frames of a graph visible in balls of bounded size, and the automorphism group acts on the frames of a finite model
target: rigid-graphs-are-limits-iff-their-group-is-sofic
requires:
  - brin-2v-trivial-maps-to-matrix-ideal-quotients
---

`B(x, R)` is the ball with centre `x`, as an induced subgraph. Isomorphisms between balls map centre to centre. Let `o_1, ..., o_k` be the chosen vertices, one in each orbit of `Gamma`. The random root is unimodular: for a nonnegative function `f` of a graph and two vertices that does not change under isomorphisms, `sum_i sum_y f(o_i, y) = sum_(i,j) sum_g f(o_i, g o_j) = sum_(i,j) sum_g f(g^-1 o_i, o_j) = sum_j sum_x f(x, o_j)`.

**Theorem 1, from the group to the graph.** The vertices of `G` are the pairs `(g, i)`, for `g o_i`. Let `E_ij` be the finite set of all `g` such that `o_i` and `g o_j` are neighbours. The neighbours of `(g, i)` are the pairs `(gh, j)` with `h in E_ij`. Let `Gamma` be sofic, and let `Y` be a finite set with permutations `y -> yh`, for `h` in a large finite symmetric set, that is almost a free right action, where `h` and `h^-1` give inverse permutations. (If `h = h^-1`, let the permutation be the identity at the few points where its square is not.) Join `(y, i)` to `(yh, j)` for `h in E_ij`, and leave out loops. For most `y` the map `(g, i) -> (yg, i)` is an isomorphism from a large ball of `G` to a ball of this finite graph. So `G` is a limit of finite graphs.

**Theorem 1, from the graph to the group.** Let `A = Aut(G)`, and let `o` be a vertex. The stabilizer `A_o` is finite. We show that `A` is sofic. Then its subgroup `Gamma` is sofic.

*Constants.* Let `E` be a finite symmetric subset of `A` with `1 in E`. As `A_o` is finite, there is an `r` such that only `1 in A` fixes all points of `B(o, r)`. Let `l` be the maximum of the distances from `o` to `eo`, `e in E`, and `m = r + l`.

*(1) There is an `R >= m` such that for every vertex `y` of `G` each isomorphism `B(o, R) -> B(y, R)` agrees on `B(o, m)` with an element of `A`.* (This is known: compare M. de la Salle and R. Tessera, https://arxiv.org/abs/1508.02247, Lemma 5.4.) If not, there are counterexamples `phi_R : B(o, R) -> B(y_R, R)` for all `R >= m`. `A` has finitely many orbits, so after a composition with elements of `A` and for infinitely many `R` the point `y_R = y` is always the same. By a diagonal argument a subsequence converges on every ball, to an automorphism `phi` of `G`. For some `R` in the subsequence `phi_R = phi` on `B(o, m)`, a contradiction.

*Frames.* A *frame* in a graph `H` is a map `psi : B(o, m) -> H` that is the restriction of an isomorphism `B(o, R) -> B(x, R)`, with `x = psi(o)`. By (1) and the choice of `r`, the frames in `G` are the restrictions of the elements of `A`, and different elements give different frames. For `e in E` we call a frame `psi'` an *`e`-successor* of `psi` if `psi'(z) = psi(ez)` for all `z in B(o, r)`; note that `ez in B(o, m)`. In `G` the frame of `a` has exactly one `e`-successor, the frame of `ae`, because an element of `A` is known from its values on `B(o, r)`.

*Finite models.* Let `L = 4l + R`. Call a vertex `x` of a graph `H` *good* if `B(x, L)` is isomorphic to a ball `B(y, L)` in `G`. Such an isomorphism carries the frames of `H` at points with distance at most `4l` from `x` to frames of `G`, and back, with their successors. Let `psi` be a frame at a good vertex. Then:
- `psi` has exactly one `e`-successor `s_e(psi)`, for every `e in E`, and `s_e(psi)` is not `psi` if `e` is not 1;
- if `e, e', ee' in E`, then `s_(ee')(psi)` is an `e'`-successor of `s_e(psi)`;
- if `psi_2` is another frame at a good vertex and `s_e(psi) = s_e(psi_2)`, then `psi_2 = psi`. Here the two base points have distance at most `2l`, and in `G` the equation `ae = a_2 e` gives `a = a_2`.

Let finite graphs `G_n` converge to `G`. Then the proportion of good vertices in `G_n` tends to 1. Let `P_n` be the set of frames in `G_n`. At each vertex there are at most `C` frames, where `C` is the number of automorphisms of `B(o, R)` that fix `o`. The root of `G` is in the orbit of `o` with probability at least `1/k`, so for large `n` at least `|G_n|/(2k)` vertices of `G_n` have a frame. So all but `o(|P_n|)` frames are at good vertices. By the third point `s_e` is injective on these frames, and we extend it to a permutation of `P_n`. As `s_e` is injective, only `o(|P_n|)` frames at good vertices have an `e`-successor at a vertex that is not good. Then `s_e' s_e = s_(ee')` holds outside `o(|P_n|)` frames, and for `e` different from 1 there are only `o(|P_n|)` fixed points. As `E` was arbitrary, `A` is sofic.

**Theorem 2.** Let `s_1, ..., s_r` generate `Gamma`, `r >= 2`; repetitions and `s_i = 1` are allowed. For every `g in Gamma` take a cycle `C_g` with `2r` vertices, in the cyclic order `out_1(g), in_1(g), out_2(g), in_2(g), ..., out_r(g), in_r(g)`. For all `g` and `i` join `out_i(g)` to `in_i(g s_i)` by a new path

`out_i(g) - x_1 - ... - x_i - y - in_i(g s_i)`,

and join a new vertex, a *leaf*, to `y`. The graph is simple and connected. The leaves have degree 1, the vertices `x_j` have degree 2, and all others have degree 3. `Gamma` acts by left multiplication, freely on the vertices, with `4r + r(r+1)/2` orbits of vertices.

Let `phi` be an automorphism. It preserves the leaves, the vertices of degree 2, the vertices `y` (degree 3, next to a leaf), and so the vertices on the cycles (degree 3, not next to a leaf). The edges between vertices of the last kind are the edges of the cycles, so `phi` maps every `C_g` to some `C_g'`. Each vertex `c` of a cycle has one neighbour outside the cycle. If this has degree 2, then `c` is some `out_i`, and `i` is the number of vertices of degree 2 on the path that begins there. If it has degree 3, then `c` is some `in_i`, and `i` is again the number of vertices of degree 2 on the path. So `phi` maps `out_i(g)` to `out_i(g')`, `in_i(g)` to `in_i(g')`, and the end `in_i(g s_i)` of the path to `in_i(g' s_i)`. Let `g' = hg`. Then `phi` is multiplication by `h` on `C_g`, and also on `C_(g s_i)`, and in the same way on `C_(g s_i^-1)`. As the `s_i` generate `Gamma`, `phi` is multiplication by `h` on all cycles, hence on the paths and the leaves. So `Gamma` is the whole automorphism group. The last sentence is Theorem 1.

**Corollary 3.** By Leemann and de la Salle, Corollary 1.3, `Gamma` has a finite generating set for which the stabilizers in the automorphism group of the Cayley graph are finite. Apply Theorem 1. If a unimodular random graph is not a limit of finite graphs, then by the definition of the topology there are a radius `R` and an `eps > 0` such that for every finite graph the frequencies of the balls of radius `R` differ from those of the random graph by at least `eps`. This is the scale in the example. QED
