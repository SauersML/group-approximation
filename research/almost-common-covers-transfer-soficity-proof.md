---
rg: 2
id: almost-common-covers-transfer-soficity-proof
kind: route
title: Take the fibre product over Y with finite almost covers of Y
target: almost-common-covers-transfer-soficity
requires:
  - soficity-not-visible-in-unlabelled-cayley-graphs
---

`|Z|` is the number of vertices of `Z`. A vertex is *wrong* for a map if the map is not right there. All maps are nowhere folded, so the number of edges at a vertex of `Z` is bounded by a constant that depends only on the target. Hence for each `R` the number of vertices at distance at most `R` from a wrong vertex is at most a
constant times the number of wrong vertices.

**Lemma 1 (fibres have almost equal size).** *Let `q : Z -> Y` be nowhere folded with at most `eps |Z|` wrong vertices, and let `D` be the diameter of the 1-skeleton of `Y`. Then each fibre `q^(-1)(y)` has between `(1/|Y| - D eps) |Z|` and `(1/|Y| + D eps) |Z|` vertices.*

*Proof.* Let `e` be an edge from `y` to `y'`. At each right vertex over `y` there starts a lift of `e`, and different lifts end at different vertices over `y'`, because `q` is injective on links. So `|q^(-1)(y)| <= |q^(-1)(y')| + eps |Z|`. Along a path of length at most `D` this gives a difference of at most `D eps |Z|`
between any two fibres. The mean size is `|Z|/|Y|`. QED

**Lemma 2 (fibre products).** *Let `q_1 : Z_1 -> Y` and `q_2 : Z_2 -> Y` be nowhere folded, with shares `eps_1`, `eps_2` of wrong vertices, and `2 D |Y| eps_1 <= 1`. Let `P` be the fibre product: its cells are the pairs of cells with the same image. Then the projection `P -> Z_1` is nowhere folded, it is right at
`(z_1,z_2)` if `q_2` is right at `z_2`, and the share of vertices `(z_1,z_2)` of `P` with `z_2` wrong for `q_2` is at most `3 eps_2`.*

*Proof.* The link of `P` at `(z_1,z_2)` is the fibre product of the links over the link of `Y`. This gives the first two statements. By Lemma 1 for `q_1`, `P` has at least `(1/|Y| - D eps_1) |Z_1| |Z_2|` vertices, and at most `(1/|Y| + D eps_1) |Z_1| eps_2 |Z_2|` of them have a wrong second
coordinate. The quotient of the two numbers in brackets is at most 3. QED

**Item 1.** Reflexivity and symmetry are clear. Let `Z_1` be an almost common cover of `X` and `Y`, and `Z_2` one of `Y` and `W`, both with a share `eps` of mistakes, `eps` small. Let `P` be the fibre product over `Y`. The map `P -> Z_1 -> X` is nowhere folded. It is right at `(z_1,z_2)` if `z_2` is right for `Y` and `z_1` is right
for `X`. By Lemma 2, used twice with the roles of `Z_1` and `Z_2` exchanged the second time, the share of the other vertices is at most `6 eps`: the count for the vertices `z_1` that are wrong for `X` is the same as for those wrong for `Y`. The same holds for `P -> W`. QED

**Item 2.** Let `X ~ Y` and let `Lambda = pi_1(Y)` be sofic.

*Step 1: finite almost covers of `Y` in which short loops open up.* Fix `r` and `eps`. We need a finite `Z_2` with a nowhere folded map to `Y`, such that all vertices except a share `eps` are right and *`r`-open*: a closed edge path of length at most `r` in `Y` that is not contractible in `Y` does not lift to a closed path at this
vertex. The fundamental group `F` of the 1-skeleton of `Y` is free, and `Lambda` is its quotient by the boundary loops of the 2-cells. As `Lambda` is sofic, there are a finite set `V` and an action of `F` on `V` such that each of finitely many given elements of `F` fixes all but a share `eps'` of the points if it is
trivial in `Lambda`, and moves all but a share `eps'` if it is not. The action belongs to a finite cover of the 1-skeleton. Glue in one 2-cell for each closed lift of the boundary path of a 2-cell, starting at its first corner. The map to `Y` is nowhere folded. A vertex is right unless a 2-cell with a corner there
fails to lift. For the right finite list of elements of `F` and small `eps'` this is `Z_2`.

*Step 2: the fibre product.* There are finitely many closed paths of length at most `r` in `Y`. Those that are contractible have discs of bounded size. So there is an `R = R(r)` such that in each of these discs every vertex is joined to the base point by a path of length at most `R` inside the disc. Let `Z_1` be an almost common cover of `X` and `Y`, and `P` its
fibre product with `Z_2` over `Y`. Let `(z_1,z_2)` be a vertex of `P` such that all vertices of `Z_1` at distance at most `R` from `z_1` are right for `X` and for `Y`, and `z_2` is right and `r`-open. By Lemma 2 and the remark at the beginning, all vertices of `P` except an arbitrarily small share are of this kind: choose first `Z_2` and
then `Z_1`. The map `P -> X` is right there.

*It is also `r`-open there.* Let `gamma` be a closed path of length at most `r` in `X` that lifts to a closed path at `(z_1,z_2)`. Then its image in `Z_1` is a closed path at `z_1`. Let `delta` be the image in `Y`. It lifts to a closed path at `z_2`, so `delta` is contractible in `Y`, and it has a disc of radius at most `R` as above. All
vertices of `Z_1` at distance at most `R` from `z_1` are right for `Y`. So the disc lifts to `Z_1`, starting at `z_1`: lift a tree of shortest paths first and then close the other edges face by face. Its boundary is the image of `gamma` in `Z_1`. Map the lifted disc to `X`: so `gamma` is contractible in `X`.

*Step 3: soficity of `Gamma = pi_1(X,x)`.* Let `V` be the fibre of `P` over `x`. By Lemma 1 it is a positive share of `P`, bounded below. For each element of a finite set `S` in `Gamma` choose a closed path. Lifting it gives a map that is defined and injective on all but a small share of `V`; complete it to a permutation of `V`. If
`s, t, st` are in `S`, the path of `s` followed by the path of `t` is homotopic to the path of `st` by a homotopy of bounded size, which lifts at all but a small share of `V`. So the permutations multiply correctly up to a small share. If `s` is not trivial, its permutation has few fixed points, because most points are
`r`-open for `r` at least the length of the path of `s`. (Whether one gets a homomorphism or an anti-homomorphism depends on the convention and does not matter.) So `Gamma` is sofic. QED

**Item 3.** Let `G` and `G'` be the finitely presented groups of `soficity-not-visible-in-unlabelled-cayley-graphs`: `G` is not sofic, `G'` is residually finite, and for suitable finite generating sets their Cayley graphs, without labels and directions, are isomorphic to one graph `C`. Let `l` be larger than the lengths of all relators in
finite presentations of `G` and `G'` with these generators, `l >= 2`. Let `K` be the complex with the vertices of `C`, one edge from `v` to `w` for each ordered pair of neighbours, and one `k`-gon for each closed edge path of length `k <= l`, where a path has a first vertex. Each automorphism of `C` acts on `K`. `K` is simply connected,
because the bigons identify the two edges between neighbours up to homotopy and the other cells include the relators. `G` and `G'` act on `K`. They move every vertex, so they act freely on edges with their direction and on based paths, hence freely on `K`, and `X = K/G` and `Y = K/G'` are finite complexes with universal cover `K` and
fundamental groups `G` and `G'`. As `G'` is sofic and `G` is not, item 2 excludes `X ~ Y`. QED
