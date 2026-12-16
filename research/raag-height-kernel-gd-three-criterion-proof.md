---
rg: 2
id: raag-height-kernel-gd-three-criterion-proof
kind: route
title: Morse theory gives a free resolution of length 2, and geodesic directions at a far vertex turn a 2-dimensional classifying space into a homotopy retraction onto L
target: raag-height-kernel-gd-three-criterion
requires: [b1-zero-2-complexes-map-trivially-into-class-s]
---

**Notation.** `X` is the universal cover of the Salvetti complex of `A_L`, a CAT(0) cube complex of
dimension `dim L + 1 <= 3`, with vertex set `A_L`. The map `f: X -> R` is affine on cubes and extends
`A_L -> Z`. Fix a non-integer `t` and let `X_t = f^(-1)(t)`, with the cell structure cut out by the
cubes. `H = H_L` acts on `X` freely, permutes the cells of `X_t` freely with finitely many orbits,
and preserves `f`. For a vertex `v`, the descending link and the ascending link are both canonically
`L`: their vertices are labelled by the generators, and `H` preserves labels. (Bestvina--Brady,
Invent. Math. 129 (1997), Section 5 and p. 454.)

## Part 1

- By the Morse lemma (Bestvina--Brady, Lemma 2.5), enlarging a closed interval across one integer
  level `n` attaches, up to homotopy, one cone on a copy of `L` for each vertex `v` with
  `f(v) = n`. These vertices form one free `H`-orbit. By excision the relative homology of the larger preimage
  modulo the smaller one is a direct sum indexed by these vertices, and `H` permutes the summands
  freely and transitively, respecting the labelled links. So it is, in degree `q`, the `Z[H]`-module `H~_(q-1)(L) (x) Z[H]`.
- Here `H~_0(L) = 0`, `H_1(L) = Z^r` and `H_2(L) = 0`. So the relative homology is free of rank `r`
  in degree 2 and zero in all other degrees.
- Start from `X_t` and add integer levels alternately above and below. Extensions by free modules
  split, so in the limit `H_2(X, X_t)` is a free `Z[H]`-module `Phi` and `H_q(X, X_t) = 0` for
  `q != 2`.
- `X` is contractible. So `X_t` is connected, `H_1(X_t) = Phi` and `H_2(X_t) = 0`.
- Let `C_2 -> C_1 -> C_0` be the cellular chain complex of `X_t`. Its terms are free `Z[H]`-modules
  and its first map is injective. Lift a basis of `Phi = H_1(X_t)` to 1-cycles. This gives a map
  `C_2 + Phi -> C_1` that is injective with image all 1-cycles. So

  `0 -> C_2 + Phi -> C_1 -> C_0 -> Z -> 0`

  is a free resolution of length 2.

## Part 2

**The classifying space.** A CW complex is homotopy equivalent to a simplicial complex of the same
dimension (Hatcher, *Algebraic Topology*, Theorem 2C.5). So `H` acts freely and simplicially, as a
deck group, on a contractible simplicial complex `Y` of dimension at most 2. Since `Y` is
contractible and `X_t` is a free `H`-CW complex, there is an `H`-equivariant map `phi: X_t -> Y`.

**Fibres of `phi` are uniformly bounded.** Let `F` be a finite subcomplex of `X_t` whose translates
cover `X_t`. The compact set `phi(F)` lies in a finite subcomplex of `Y`, and `H` permutes the
simplices of `Y` freely. So `T = {h : h phi(F) meets phi(F)}` is finite. If `phi(x) = phi(x')` with
`x` in `hF` and `x'` in `h'F`, then `h^(-1) h'` is in `T`. So `x` and `x'` both lie in the translate by
`h` of the union of `F` and the sets `tau F`, `tau` in `T`. Let `D` be the diameter of that finite
union in the CAT(0) metric of `X`. Then `d(x, x') <= D`.

**Copies of `L` far below a vertex.** Let `v` be a vertex of height `N > t`. For a simplex `sigma`
of `L`, the map `[0, oo)^sigma -> X` that sends an integer point `(n_a)` to `v` times the product of
the `a^(-n_a)` and is linear on unit cubes is an isometric embedding onto a convex set. It is an
orthant of a flat of the clique subgroup of `sigma`, and standard flats are convex subcomplexes. On it
`f = N - sum of the coordinates`. For a point `p` of `L` with barycentric coordinates `(p_a)`, let
`s_N(p)` be the point `(N - t) p` of the orthant of the carrier of `p`. This defines a continuous map
`s_N: L -> X_t`.

**Directions.** The geodesic from `v` to `s_N(p)` is a straight segment in an orthant. Its initial
direction is `e(p)`, the point of `Lk(v, X)` with coordinates `p_a / |p|` on the descending vertices.
The map `e` embeds `L` in the link and does not depend on `v` or `N` once links are identified by
labels. Let `delta(p, q)` be the smaller of `pi` and the angular distance from `e(p)` to `e(q)` in the
link. It is the Alexandrov angle at `v` between the two geodesics, and it is a metric on `L` inducing
the topology of `L`.

**Fibres of `phi s_N` are small.** Let `phi(s_N(p)) = phi(s_N(q))`. Then
`d(s_N(p), s_N(q)) <= D`. Both points are at distance at least `R = (N - t)/sqrt(3)` from `v`, since a
point with at most 3 nonnegative coordinates of sum 1 has norm at least `1/sqrt(3)`. In a CAT(0)
space the Alexandrov angle is at most the Euclidean comparison angle. If `R > D`, that comparison
angle is acute and its sine is at most `D/R`. So `delta(p, q) <= arcsin(D/R)`, which tends to 0 as
`N` grows.

**The retraction.** For a vertex `w` of `L` let `st(w)` be its open star. A point `x` is in `st(w)`
exactly when `w` is a vertex of the carrier of `x`. Let `eta` be a Lebesgue number, for `delta`, of
the cover of `L` by open stars. Choose `N` so that every fibre of `g = phi s_N: L -> Y` has
`delta`-diameter less than `eta`.
- *Small neighbourhoods.* Let `B` be a finite subcomplex of `Y` containing `g(L)`. For `y` in `g(L)`
  the fibre of `y` lies in an open star `st(w)`. Put `V_y = B - g(L - st(w))`. It is open, since `g`
  maps the compact set `L - st(w)` to a closed set, it contains `y`, and `g^(-1)(V_y)` lies in
  `st(w)`. For `y` in `B` outside `g(L)` take `V_y = B - g(L)`.
- *Subdivision.* By the Lebesgue lemma, some iterated barycentric subdivision `B'` of `B` has every
  closed vertex star inside one of the `V_y`. Let `P` be the union of the closed simplices of `B'`
  that meet `g(L)`. It is a finite connected subcomplex of the same subdivision `Y'` of `Y`, because
  `g(L)` is connected and lies in `P`.
- *Vertices.* A vertex `u` of `P` lies in a closed simplex that meets `g(L)`. So `g^(-1)(St(u))` is
  not empty, and it lies in some `st(w)`. Choose such a `w` and put `r(u) = w`.
- *Simplices.* Let `u_0, ..., u_k` span a simplex of `P`. It is a face of a closed simplex that
  contains a point `g(x)`. Then `g(x)` is in every `St(u_i)`, so `x` is in every `st(r(u_i))`. So all
  `r(u_i)` are vertices of the carrier of `x`, and they span a simplex of `L`. Extend `r` linearly.
- *Homotopy.* Let `x` be in `L`, and let `u_0, ..., u_k` be the vertices of the carrier of `g(x)`.
  This carrier meets `g(L)`, so it is in `P`. As before, all `r(u_i)` are vertices of the carrier of
  `x`, so `r(g(x))` lies in the carrier of `x`. The straight-line homotopy inside carriers is
  continuous and joins `r g` to the identity of `L`.

This proves part 2, with `Y'` in the role of `Y`.

## Part 3

`P` is a finite connected subcomplex of a contractible complex of dimension at most 2.
- *Maps.* Let `X_0` be a finite connected 2-complex with `H_1(X_0; Q) = 0` and `u: X_0 -> L` a map. By
  `b1-zero-2-complexes-map-trivially-into-class-s`, `g u: X_0 -> P` is nullhomotopic. So `u`, which is
  homotopic to `r g u`, is nullhomotopic.
- *Asphericity.* Take `X_0` to be the 2-sphere. Then `pi_2(L) = 0`, and `L` has dimension at most 2,
  so its universal cover is contractible.
- *Local indicability.* Let a nontrivial subgroup of `pi_1(L)` be generated by `s` elements and have
  no quotient `Z`. Its abelianization is finite, so its generators satisfy `s` relations with linearly
  independent exponent vectors. The presentation complex of these relations is finite and connected
  with `H_1(-; Q) = 0`. It maps to `L` nontrivially on `pi_1`, a contradiction.
- *Homology.* `H_2(P; Z)` embeds in `H_2(Y; Z) = 0`, since there are no 3-cells. `H_1(P; Z)` is
  isomorphic to `H_2(Y, P; Z)`, a subgroup of a free abelian group, so it is free abelian. The
  homology of `L` is a direct summand of that of `P`.

## Part 4

- By part 1, `cd H <= 2`. By part 3, `H` has no classifying space of dimension at most 2.
- If `cd H <= 1`, then `H` is free (Stallings, Swan) and has a 1-dimensional classifying space. So
  `cd H = 2`.
- `X/H` is a classifying space of dimension at most 3. So `gd H = 3`.
- Let `L` be acyclic and not contractible. If `L` is aspherical and `pi_1(L)` is locally indicable,
  then `pi_1(L)` is finitely generated and perfect, so it is trivial. Then `L` is simply connected and
  acyclic, hence contractible, a contradiction. So part 4 applies.

**Trust surface.** From Bestvina--Brady: the Morse lemma and the description of the links. Standard
and recalled: the Salvetti universal cover is CAT(0) with convex standard flats, the Alexandrov angle
at a vertex is the link distance truncated at `pi`, angles in CAT(0) spaces are at most comparison
angles, equivariant maps from free CW complexes to contractible spaces exist, Hatcher Theorem 2C.5, and the Stallings--Swan theorem.
