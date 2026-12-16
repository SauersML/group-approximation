---
rg: 2
id: b1-zero-2-complexes-map-trivially-via-systems
kind: route
title: Solvability of nonsingular systems makes finite pieces of positive Euler characteristic contractible, and a minimal essential map contradicts a count of edge ends
target: b1-zero-2-complexes-map-trivially-into-class-s
requires: [nonsingular-systems-over-groups-are-solvable]
---

This is the proof of Bartholdi, Ionin, Kuzminskiy and Mikhailov (arXiv:2612.22493v1, Sections 2-7),
rewritten in short form after a line-by-line reading. Homology is rational unless marked. "Face"
means 2-cell. `S` is the class of subcomplexes of contractible 2-complexes.

## 1. Three properties of S

- **(a)** `S` is closed under subcomplexes. Clear.
- **(b)** `S` is closed under homotopy equivalence. If `A` lies in a contractible `L` and
  `g: A -> B` is a cellular homotopy equivalence, then `L -> L u_g B` is a homotopy equivalence by
  the gluing lemma. So `L u_g B` is contractible, and it contains `B`.
- **(c)** A finite connected `A` in `S` with `chi(A) > 0` is contractible.
  - Let `A` lie in the contractible `L`. There are no 3-cells, so `H_2(A)` embeds in `H_2(L) = 0`.
    Then `chi(A) = 1 - b_1(A) > 0` gives `H_1(A) = 0`, and the pair sequence gives `H_2(L, A) = 0`.
  - Collapse a maximal tree of `L` that extends one of `A`. Now `pi_1(L)` is `pi_1(A) * F` modulo the
    words of the faces outside `A`, where `F` is free on the edges outside `A`. The exponent rows of
    these words are the relative boundaries of the faces. They are linearly independent because
    `H_2(L, A) = 0`.
  - `nonsingular-systems-over-groups-are-solvable` makes `pi_1(A) -> pi_1(L) = 1` injective. So `A`
    is simply connected with `H_2(A; Z) = 0`, hence contractible.
- A face with constant attaching map would give a finite connected subcomplex with `chi = 2` that is
  not contractible. So no complex in `S` has such a face.

## 2. Reduction to a minimal counterexample

A map is *combinatorial* if it sends open cells homeomorphically onto open cells and respects the
attaching paths, which are edge paths of positive length. A *counterexample* is an essential
combinatorial `f: X -> Y` with `X`, `Y` finite and connected, `H_1(X) = 0` and `Y` in `S`. It is
*reduced* if `Y` has one vertex. Then `X` has a face, since otherwise `X` is a tree.

- **Collapsing.** Let `A` be a contractible subcomplex of `Y`, and let `X_A` be `X` with each
  component of `f^(-1)(A)` collapsed to a point. Then `X_A -> Y/A` is again a counterexample.
  - `Y -> Y/A` is a homotopy equivalence, so `Y/A` is in `S` and the map stays essential.
  - `X -> X_A` is onto on `pi_1`, because connected sets are collapsed. So `H_1(X_A) = 0`.
  - The remaining faces keep their numbers of preimages. Their boundary words lose the edges of `A`
    and stay nonempty by the last item of Section 1. A disc with proper boundary arcs collapsed is
    still a disc, so the new map is combinatorial.
- **Existence.** If part 1 of the claim fails, a reduced counterexample exists. Restrict to a finite
  connected part of `Y`. Replace both complexes by homotopy equivalent simplicial ones, which is
  allowed by (b), and make `f` simplicial. Collapse each simplex of `X` along the fibres of `f`; the
  map stays essential because `f` factors through the quotient. Vertex preimages are connected and
  every edge of the quotient is the image of an edge, so loops lift and `H_1` still vanishes. Then
  collapse a maximal tree of `Y`.
- **Levels.** For `d >= 1` let `Y_d` consist of the vertex, the faces with at least `d` preimages,
  and the edges on their boundaries. Its *length* is the total length of the boundary words of its
  faces.
- **Order.** `f'` is *simpler* than `f` if, at the largest `d` where the levels differ in length or
  number of edges, `Y'_d` is shorter, or has equal length and more edges.
  - There is no infinite descending chain. The top level with a face cannot rise. At that level the
    length stabilizes, and then so does the number of edges, which is at most the length. Repeat for
    the lower levels.
  - So a minimal reduced counterexample exists. Fix one, `f: X -> Y`.

Call the edges of `Y` *letters* and the two ends of an edge its *darts*. A boundary word passing
from one term to the next arrives through a dart `i` and leaves through a dart `j`; this is the
*turn* `{i, j}`. Let `Gamma_d` be the graph on the darts of `Y_d` whose edges are the turns of the
faces of `Y_d`. Then `Gamma_(d+1)` is a subgraph of `Gamma_d`.

- **(L1)** Any `m >= 1` faces of `Y_d` involve more than `m` letters. Otherwise these faces and
  letters form a finite connected `A` with `chi(A) > 0`, which is contractible by (c). Collapsing `A`
  shortens `Y_d` and lengthens no level. A level that keeps its length contained no face and no letter
  of `A`, so it also keeps its number of letters. So the result is simpler.
- **(L2)** Let `i, j` be the darts of a letter `a` of `Y_d`, and let `C` be the component of
  `Gamma_d - i` that contains `j`. Then every neighbour of `i` in `Gamma_d` is in `C`.
  - Split the vertex of `Y` into two vertices joined by a new edge `t`. The darts of `C` go to one
    side and all other darts to the other. Split every vertex of `X` in the same way by labels. This
    is again a counterexample, and `a` now joins the two vertices. Collapse `a`.
  - The effect on words is to insert `t` or its inverse at each turn with exactly one dart in `C`,
    and to delete `a`.
  - For `h >= d` such a turn of `Y_h` is an edge of `Gamma_d`. It is `{i, c}` with `c` in `C`, since
    `C` is a component of `Gamma_d - i`. So it is the turn at `i` of exactly one occurrence of `a`.
    Insertions are therefore matched with distinct deletions.
  - So no level `h >= d` gets longer, and a level of equal length only has `a` renamed `t`. By
    minimality level `d` keeps its length, so every turn at `i` in `Gamma_d` is matched.
- **(L3)** Hence `Gamma_d` has no loops, no component of it has a cut vertex, and the two darts of a
  letter lie in one component. So a component consists of the darts of all letters on some `m >= 1`
  faces. By (L1) it has at least `2m + 2` darts. Removing at most two darts from each component of
  `Gamma_d` leaves at least `2 F_d` darts, where `F_d` is the number of faces of `Y_d`.

## 3. A common order

**Lemma.** Let `Gamma_1`, ..., `Gamma_n` be finite graphs, each a subgraph of the one before, with no
component having a cut vertex. Then the vertices of `Gamma_1` have a total order such that in every
component of every `Gamma_d` each vertex but the first has an earlier neighbour, and each vertex but
the last has a later one.

- **Pendant sets.** Let `D` be connected without cut vertex, `W` a proper subset of its vertices with
  `D[W]` connected. Call a nonempty `U` in `W` *pendant* if at most one vertex of `W - U` has a
  neighbour in `U`. Let `U` be a minimal pendant set.
  - *For `u` in `U`, `W - u` is connected.* First, `W - U` is connected: each of its vertices is
    joined inside it to the only vertex with a neighbour in `U`. If `W - u` were disconnected, some
    component `K` would miss `W - U`, so `K` lies in `U - u`. Only `u` has neighbours in `K` from
    `W - K`, so `K` is a smaller pendant set.
  - *Some vertex of `U` has a neighbour outside `W`.* Otherwise all paths from `U` to the complement
    of `W` pass through one vertex of `W - U`, a cut vertex of `D`; if `W - U` is empty, `D` would be
    disconnected.
- **Colouring.** Turn vertices from white to black one at a time and order them by time. Keep this
  invariant: in every component of every `Gamma_d` the white vertices are connected.
  - Choose the next vertex as follows. Let `U_0` be the set of white vertices and `u_0` in `U_0`. For
    `d >= 1` let `D_d` be the component of `Gamma_d` containing `u_(d-1)`. If it does not exist or
    has no black vertex, stop with `u = u_(d-1)`. Otherwise let `W_d` be its white vertices. The set
    `U_(d-1) n W_d` is pendant in `W_d`, because `D_d` lies in `D_(d-1)`. Take a minimal pendant
    `U_d` inside it and `u_d` in `U_d` with a black neighbour in `D_d`.
  - Suppose it stops with `u = u_m`, and let `D` be a component of `Gamma_d` containing `u`. If
    `d <= m`, then `D = D_d`, the white vertices of `D` without `u` are connected, and `u` has a
    black neighbour in `D_m`, hence in `D`. If `d > m`, then `D` has no black vertex and no cut
    vertex, so again its white vertices without `u` are connected.
  - So the invariant survives. Each `u` that is not first in its component has an earlier neighbour,
    and by the invariant it has a later one unless it is the last white vertex.

## 4. The count

Order the darts of `Y_1` by the Lemma, which applies by (L3). Let `P` be the union of the closed
faces of `X`. Label a dart of `P` by its image. Two darts meeting at a corner of a face are
*partners*, and their labels differ because `Gamma_1` has no loops. A dart is *marked* if it has a
partner with an earlier label and a partner with a later label.

- **(M)** If `i` has both an earlier and a later neighbour in `Gamma_d`, then at least `d` darts
  labelled `i` are marked.
  - Let `a` be the letter of `i`. An occurrence of `a` in a word of `Y_1` is *early* or *late*
    according to its turn at `i`. Add to `Y` a letter `z` and a face with boundary `a z^(-1)`, and
    replace early occurrences of `a` by `z`. In `X`, double each edge over `a` that has both early
    and late passages, fill the bigon, and move the early passages to the copy. Edges with early
    passages only now map to `z`.
  - Let `p` and `q` fold the new bigons of the new complexes `Y'` and `X'` back onto edges. Both are
    homotopy equivalences by the gluing lemma, and `p f' = f q`. So `f'` is again a reduced
    counterexample. The new face has one
    preimage for each marked dart labelled `i`.
  - If there were fewer than `d` of them, the new face would lie in no level `h >= d`. Those levels
    keep their lengths and lose no letters, and level `d` gains a letter. The result would be
    simpler.
- **Conclusion.** Let `P` have `V` vertices, `E` edges and `F` faces.
  - `X` arises from `P` by adding vertices and edges, so `H_1(P)` embeds in `H_1(X) = 0`. Hence
    `V - E + F = b_0(P) + b_2(P) > 0`.
  - Each vertex of `P` is at a corner, where two labels differ. The darts there with the earliest
    label are unmarked, and so are those with the latest. So at most `2E - 2V` darts are marked.
  - Let `I_d` be the darts of `Y_d` that are neither first nor last in their component of `Gamma_d`.
    By (L3), `|I_d| >= 2 F_d`. By (M), a dart `i` lies in at most as many `I_d` as there are marked
    darts labelled `i`. A face of `Y` with `k` preimages lies in exactly `Y_1, ..., Y_k`, so the sum
    of the `F_d` is `F`.
  - Therefore `2F <= 2E - 2V`, which contradicts `V - E + F > 0`. This proves part 1.

## 5. Part 2

- **Asphericity.** Part 1 for the sphere gives `pi_2(Y) = 0`. The universal cover of `Y` is then a
  simply connected 2-complex with `H_2(-; Z) = 0`, so it is contractible.
- **Local indicability.** Let a nontrivial subgroup of `pi_1(Y)` be generated by `s` elements and
  have no quotient `Z`. Its abelianization is finite, so the relations among the generators have `s`
  linearly independent exponent vectors. The presentation complex of `s` such relations is finite
  and connected with `H_1 = 0`. It maps to `Y` by a map that is nontrivial on `pi_1`, contradicting
  part 1.
