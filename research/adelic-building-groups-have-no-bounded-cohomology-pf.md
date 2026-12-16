---
rg: 2
id: adelic-building-groups-have-no-bounded-cohomology-pf
kind: route
title: "Finitely many types of labelled nerves give support control for the flats of an infinite restricted product; then restrict to one flat, whose stabiliser is amenable"
target: adelic-building-groups-have-no-bounded-cohomology
requires: []
---

Notation is as on the claim page. We write [FM] for Monod, [arXiv:2407.01709v3](https://arxiv.org/abs/2407.01709v3), and [Mo] for Monod, *Continuous bounded cohomology of locally compact groups*, Springer Lecture Notes 1758. `W_v` is the spherical Weyl group of `B_v`, and `|W_v| <= k` for all `v`. For the finitely many `v` where `K_v` is not the stabiliser of a vertex we choose any vertex `o_v`; replacing `K_v` by the stabiliser of `o_v` at finitely many places does not change `G`, because both groups are compact and open. So `K_v` is the stabiliser of `o_v` for all `v`. For every `v` fix a chamber `c_v` that contains `o_v`.

All complexes and nerves may have an *index set*: the nerve of a finite family `(A_j)`, `j` in `J`, is the complex on `J` whose simplices are the nonempty `I` in `J` such that the `A_i`, `i` in `I`, have a common point. The same set may occur for several `j`.

## 1. One building

**Lemma 1.** *Let `F` be an apartment of `B_v` and `c` a chamber. There are `k` apartments which all contain `c` and whose union contains `F`.*

*Proof.* (This is in the proof of [FM, Proposition 3.1]; here is a short argument.) The boundary at infinity of `F` has `|W_v|` chambers. For each such chamber `xi` there is an apartment `E_xi` that contains `c` and has `xi` in its boundary (Weiss, *The structure of affine buildings*, Proposition 7.6). We show that the `E_xi` cover `F`; repeat one of them if `|W_v| < k`.

Fix a point `y` in `c` and let `x` be a point of `F`, different from `y`. The directions at `x` form a spherical building, and the directions of `F` at `x` form an apartment in it. (If `x` is not a vertex, this building has a sphere as a join factor. The argument is the same.) In a spherical building every point has an antipode in every given apartment. (Let the point lie in the chamber `D`. A chamber `D'` of the apartment at maximal gallery distance from `D` is opposite to `D`: otherwise some neighbour of `D'` in the apartment is further away. An apartment through `D` and `D'` shows that the antipode lies in `D'`.) So `F` contains a ray `r` from `x` whose direction is opposite to the direction of the segment `[x,y]`. The path that goes from `y` to `x` and then along `r` is a local geodesic, so it is a geodesic ray, because `B_v` is a CAT(0) space. Its end point lies in the closure of some chamber `xi` of the boundary of `F`. The apartment `E_xi` is convex and closed, it contains `y`, and it has this end point in its boundary. In a CAT(0) space there is only one ray from `y` to a given point at infinity. So the ray lies in `E_xi`, and `x` too. ∎

**Lemma 2.** *Let `(A_j)`, `j` in `J`, be a finite family of apartments of `B_v`. Suppose that the union of the family is also the union of a subfamily all of whose members contain a common point `y`. Then the nerve of `(A_j)`, `j` in `J`, is contractible.*

*Proof.* Apartments are convex. So the union contains with every point the segment to `y`, and it contracts to `y` along these segments. (The union is a locally finite complex, so the metric topology is the usual one.) A nonempty intersection of apartments is a convex subcomplex, so it is contractible. The nerve lemma says that the nerve has the homotopy type of the union (Björner, *Homotopy type of posets and lattice complementation*, Lemma 1.1). ∎

## 2. Families of flats

Let `Flats` be the set of all families `F = (F_v)`, `v` in `V`, where `F_v` is an apartment of `B_v` and `o_v` lies in `F_v` for almost all `v`. Let `X` be the set of families of vertices `(x_v)` with `x_v = o_v` for almost all `v`. For `F` in `Flats` let `X_F` be the set of `x` in `X` such that `x_v` lies in `F_v` for all `v`. It is not empty, and the sets `X_F` cover `X`. Different `F` give different `X_F`, because an apartment is determined by its vertices.

Finitely many sets `X_F`, `F` in a finite set `P`, have a common point if and only if for every `v` the apartments `F_v`, `F` in `P`, have a common vertex. Indeed, for almost all `v` one can take `o_v`.

Let `N(Flats)` be the nerve of the cover of `X` by the sets `X_F`.

**Proposition 3 (support control).** *There is a function `phi`, which depends only on `k`, such that every set of `n` elements of `Flats` is contained in a set `Q` of at most `phi(n)` elements of `Flats` for which the nerve of the `X_F`, `F` in `Q`, is contractible.*

*Proof.* Let `F_1, ..., F_n` be given. Put `N = n + kn` and `J = {1, ..., N}`. For every `v` Lemma 1, applied to `F_{1,v}, ..., F_{n,v}` and the chamber `c_v`, gives apartments `F_{n+1,v}, ..., F_{N,v}` which all contain `c_v`, and whose union contains `F_{1,v}, ..., F_{n,v}`. So `F_j = (F_{j,v})_v` is in `Flats` for every `j` in `J`, because `o_v` lies in `c_v`.

*Types.* Let `L_v` be the nerve of the family `F_{1,v}, ..., F_{N,v}`. It is a simplicial complex on the set of labels `J`; every label is a vertex. By Lemma 2 it is contractible. Let `T` be the set of all complexes that occur as `L_v` for some `v`. A complex on `J` is a set of subsets of `J`, so `T` is finite, with at most `2^(2^N)` elements, even if `V` is infinite. We call `L_v` the *type* of `v`.

*Mixed flats.* For every map `f: T -> J` define

    E_f = ( F_{f(L_v), v} )_v .

At the place `v` it uses the flat whose label is chosen by the type of `v`. For almost all `v` the vertex `o_v` lies in all of `F_{1,v}, ..., F_{N,v}`. So `E_f` is in `Flats`. The constant map with value `i` gives `E_f = F_i`. Let `Q` be the set of all `E_f`. It contains the given flats and has at most `phi(n) = N^(2^(2^N))` elements.

*The nerve.* Let `P` be the nerve of the family `(X_{E_f})`, indexed by the maps `f: T -> J`. A nonempty set `S` of maps is a simplex of `P` if and only if for every `v` the apartments `F_{f(L_v), v}`, `f` in `S`, have a common vertex; that is, if and only if the set `{ f(L_v) : f in S }` is a simplex of `L_v`. This condition depends only on the type of `v`. So

    S is a simplex of P   <=>   for every t in T the set { f(t) : f in S } is a simplex of t.

In other words, `P` is the product of the finitely many complexes `t` in `T`, in the category of simplicial complexes: the vertices are the families of vertices, and a set is a simplex if all its projections are simplices.

*Such a product is contractible.* For a simplicial complex `t` let `O(t)` be the simplicial set whose `q`-simplices are the tuples `(a_0, ..., a_q)` such that `{a_0, ..., a_q}` is a simplex of `t`. Its realisation has the homotopy type of `t`. (This is standard. We need only that `P` is acyclic, and for this it is enough that ordered chains compute the homology of a complex, together with the theorems of Eilenberg-Zilber and Künneth.) By the description of `P` we have `O(P) =` product of the `O(t)`, `t` in `T`. The realisation of a finite product of simplicial sets is the product of the realisations (in the category of compactly generated spaces), and each of these is contractible.

*From maps to elements.* Different maps may give the same flat. The map `p: f -> E_f` from the vertices of `P` onto `Q` has the property that `S` is a simplex if and only if `p(S)` is a simplex of the nerve of `Q`. Let `s` be a section of `p`. For every simplex `S` of `P` the set `S` together with `s(p(S))` is a simplex, since it has the same image as `S`. So `s p` is contiguous to the identity, and the nerve of `Q` has the homotopy type of `P`. ∎

**Corollary 4.** *Let `Y` be the simplicial complex of all nonempty finite flat subsets of `X`, that is, of all finite sets that lie in some `X_F`. Then `Y` is uniformly acyclic: its augmented chain complex with real coefficients has a contracting homotopy `h` that is bounded in every degree for the norms of type `l^1`.*

*Proof.* By Proposition 3 and [FM, Theorem 2.1] the complex `N(Flats)` is uniformly acyclic. That theorem says: if every set of `n` vertices lies in an acyclic subcomplex with at most `phi(n)` vertices, then the complex is uniformly acyclic. By [FM, Corollary 3.2] the same holds for `Y`. That corollary says: if the nerve of a cover of a set `X` by nonempty subsets is uniformly acyclic, then so is the complex of all finite subsets of `X` which lie in one member of the cover. Both statements are for arbitrary complexes and covers. ∎

(A set lies in some `X_F` if and only if for every `v` its coordinates at `v` lie in a common apartment. So `Y` is the complex described on the claim page.)

## 3. From the complex to the group

The rest follows Bucher and Monod, and [FM, proof of Theorem B], coordinate by coordinate. The point to watch is always that something holds at almost all places.

**The action.** `G` acts on the countable set `X`, since for `g` in `G` almost all `g_v` fix `o_v`. The stabiliser of `x` in `X` is the product over all `v` of the stabilisers of `x_v` in `G_v`; almost all of these are equal to `K_v`. So it is compact and open in `G`. `G` also acts on `Flats` and on `Y`, and stabilisers of simplices of `Y` are compact and open.

**The resolution.** Let `l^q` be the Banach space of bounded alternating functions on the ordered `q`-simplices of `Y`. It is the dual of the space of `q`-chains. The complex

    0 -> R -> l^0 -> l^1 -> l^2 -> ...

is a resolution, by the dual of `h`. We need a contracting homotopy that respects continuous vectors. Let `K` be the product of all `K_v`, a compact open subgroup. Replace `h` by its average over `K`, that is, by the integral of `a h a^{-1}` over `a` in `K`. On a given simplex this is a finite average, because `K`-orbits in `Y` are finite and `h` of a simplex is a finite chain, with open stabiliser in `K`. The average is again a contracting homotopy with the same bounds, and it commutes with `K`. (It is bounded, perhaps not of norm at most one. This does no harm: one can rescale the norms of the spaces `l^q` one after the other.) So its dual commutes with `K` and maps `K`-continuous vectors to `K`-continuous vectors. As `K` is open, these are the `G`-continuous vectors. Each `l^q` is a relatively injective `G`-module, since `G` acts on the simplices with compact open stabilisers [Mo, Theorem 4.5.2]. Hence [Mo, Theorem 7.2.1]

    H_cb^n(G; R) = H^n of the complex of invariants (l^q)^G .                  (1)

**One flat.** Choose `E` in `Flats` with `o_v` in `E_v` for all `v`. Let `H_v < G_v` be the stabiliser of the apartment `E_v`, and let `H < G` be the stabiliser of `E`. So `H` is closed in `G`, and it is the restricted product of the `H_v` with respect to `H_v ∩ K_v`. Let `l^q_E` be the space of bounded alternating functions on `X_E^{q+1}`. Restriction gives a map of complexes

    (l^q)^G -> (l^q_E)^H .                                                  (2)

*It is bijective.* We use this fact about a strongly transitive type preserving action (Abramenko and Brown, *Buildings*, Proposition 6.6; for groups over local fields Bruhat and Tits I, 7.4.9): if two apartments `A`, `A'` of `B_v` have a common point, then some element of `G_v` maps `A` to `A'` and fixes every point of the intersection.

- *Injective.* Let `s` be a simplex of `Y`. It lies in `X_F` for some `F` in `Flats`. For every `v` there is `g_v` in `G_v` with `g_v F_v = E_v`. For almost all `v` the vertex `o_v` lies in both, and by the fact we can choose `g_v` in `K_v`. So `g = (g_v)` is in `G` and `g s` lies in `X_E`. An invariant function that is zero on `X_E` is zero.
- *Surjective.* Let `f` be in `(l^q_E)^H`. For an ordered simplex `x` of `Y` choose `g` in `G` such that `g x` lies in `X_E`, and put `f(x) = f(g x)`. Suppose that `g' x` lies in `X_E` too. The flats `g^{-1} E` and `g'^{-1} E` both contain `x`. By the fact there is for every `v` an element `q_v` of `G_v` that maps `g_v^{-1} E_v` to `g'_v^{-1} E_v` and fixes every common point. For almost all `v` both `g_v` and `g'_v` fix `o_v`; then `o_v` is a common point, and `q_v` is in `K_v`. So `q = (q_v)` is in `G`, it fixes `x`, and `u = g' q g^{-1}` maps `E` to `E`. So `u` is in `H`, and `u g x = g' q x = g' x`. Hence `f(g' x) = f(g x)`. The extended function is well defined, bounded, alternating and `G`-invariant.

**The end.** `H` acts on the countable set `X_E` with compact open stabilisers, and the complex of all finite subsets of `X_E` is a full simplex, which is uniformly acyclic. As in (1), the complex on the right of (2) computes `H_cb^n(H; R)`. So `H_cb^n(G; R)` is isomorphic to `H_cb^n(H; R)`.

`H` is amenable. The group `H_v` has a compact normal subgroup, the elements that fix `E_v` pointwise. The quotient is a group of automorphisms of the Euclidean complex `E_v`, so it has an abelian subgroup of finite index. So `H_v` is amenable. For a finite subset `S` of `V` let `H_S` be the product of the `H_v`, `v` in `S`, and of the `H_v ∩ K_v` for the other `v`. It is open in `H` and amenable, as the product of a finite number of amenable groups and a compact group. `H` is the increasing union of the `H_S`, so it is amenable. Hence `H_cb^n(H; R) = 0` for `n > 0`. ∎

## Remarks

- *A second proof of Corollary 4, found by the reader.* It uses only [FM, Theorem 2.1]. Let `m` vertices of `Y` be given. The simplices on them lie in at most `2^m` sets `X_F`. Enlarge this family to `Q` by Proposition 3. Add to the `m` vertices one point from every nonempty intersection of the `X_F`, `F` in `Q`, and let `Z` be the result. The union of the full simplices on `X_F ∩ Z`, `F` in `Q`, has the same nerve as `Q`, and all nonempty intersections are simplices. So it is a contractible subcomplex of `Y` with at most `m + 2^(phi(2^m))` vertices. So `Y` itself has support control.
- The bound `phi(n)` is enormous. Only its existence matters.
- The proof uses only that the stabiliser `H` of a flat is boundedly acyclic.
- The set `V` was countable only to have second countable groups. Corollary 4 holds for any set `V`, and also for the full product instead of the restricted one.
- Without a bound on the Weyl groups the argument fails at Lemma 1: the number `N` of labels would depend on `v`. We do not know whether the theorem holds, for example, for the restricted product of `SL_d(Q_p)` over all pairs `(d, p)`.
