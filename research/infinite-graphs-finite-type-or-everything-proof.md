---
rg: 2
id: infinite-graphs-finite-type-or-everything-proof
kind: route
title: "Permute infinitely many loops, or infinitely many equal sets of ends, that run to one end; in a graph they pass through each other, so the permutations multiply without a braid"
target: infinite-graphs-finite-type-or-everything
requires:
  - left-orderable-group-that-is-not-hyperlinear
---

Notation as on the claim page. `E` is the space of ends of `X`, and `E_l` the closed subset of ends that are accumulated by loops. We use from Algom-Kfir and Bestvina, [arXiv:2109.06908](https://arxiv.org/abs/2109.06908):

- (a) `Map(X)` depends only on `X` up to proper homotopy equivalence, also as a topological group; and `X` is determined, up to proper homotopy equivalence, by its rank and the pair `(E, E_l)` (Ayala, Dominguez, Marquez, Quintero). In particular we may assume that `X` is a tree with loops attached at some of its vertices.
- (b) `Map(X)` is a Polish group. For a finite subgraph `K` let `V_K` be the set of all classes `[f]` such that `f` and a representative `g` of the inverse are the identity on `K` and map every component of `X - K` to itself, and such that there are proper homotopies from `fg` and `gf` to the identity that fix `K` pointwise and keep every component of `X - K` in itself. (This is their `U_K`.) The `V_K` are open subgroups and a basis of neighbourhoods of the identity.
- (c) `Map(X)` acts continuously on `E`.

A topological group that is Polish and is embedded as a topological subgroup in a Polish group is closed there. So in case 2 it suffices to find a homomorphism `Sym(N) -> Map(X)` that is a homeomorphism onto its image.

## Finite type

Let `X` have finite type, with rank `n` and `e` ends. By Domat, Hoganson and Kwak ([arXiv:2309.07885](https://arxiv.org/abs/2309.07885), Theorem `thm:PMapRF` of the source) `PMap(X)` is residually finite for finite rank: it is `Out(F_n)` for `e = 0`, and `F_n^(e-1) x| Aut(F_n)` for `e >= 1`. For finite `e` it is countable and has finite index in `Map(X)`. So `Map(X)` is countable and residually finite. If only the rank is finite, their theorem says that `PMap(X)` is residually finite. It is also countable: it is a semidirect product of `Aut(F_n)` and a group of locally constant functions `E -> F_n`, and the compact metrizable space `E` has only countably many open and closed subsets.

`Sym(N)` is not residually finite, since it contains infinite simple groups, for instance the even finitely supported permutations. So the two cases exclude each other.

## Infinite rank

Let `X` be a tree `T` with infinitely many loops. Only finitely many of them are attached at any one vertex. So there are infinitely many different vertices with loops. By the star-comb lemma (Diestel, *Graph Theory*, Lemma 8.2.2), and since `T` is locally finite, `T` contains a *comb*: a ray, and infinitely many disjoint finite paths, possibly of length 0, from the ray to different vertices `v_1, v_2, ...` that carry loops. Number them in the order in which the paths leave the ray. Let `c_k` be one oriented loop at `v_k`, and let `p(j,k)` be the shortest path in `T` from `v_j` to `v_k`. It lies in the comb. For every compact set `K` there is a number `m` such that `p(j,k)` does not meet `K` if `j, k > m`.

For `s in Sym(N)` let `f_s: X -> X` be the identity on `T` and on all loops other than the `c_k`, and let `f_s` map `c_k` to the closed path

    p(k,s(k)) c_(s(k)) p(s(k),k)

at `v_k`. For given `m` there are only finitely many `k` with `k <= m` or `s(k) <= m`. So `f_s` is proper.

*Multiplication.* `f_s f_t` and `f_(st)` agree outside the loops `c_k`. The first maps `c_k` to

    p(k,t(k)) p(t(k),st(k)) c_(st(k)) p(st(k),t(k)) p(t(k),k),

and this path is homotopic to `f_(st)(c_k)` with fixed end points inside the union of `c_(st(k))` and the two paths `p(k,t(k))` and `p(t(k),st(k))`. A given compact set is met by this union only for finitely many `k`. So all these homotopies together are a proper homotopy from `f_s f_t` to `f_(st)`. Since `f_1` is the identity, all `f_s` are proper homotopy equivalences, and `s -> [f_s]` is a homomorphism to `Map(X)`. As `f_s` is the identity on `T`, it fixes all ends. So the image lies in `PMap(X)`.

*Topology.* Let `K` be a finite connected subgraph; these are enough. Choose `m` such that all `c_k` with `k > m` and all `p(j,k)` with `j, k > m` lie in one component of `X - K`. If `s` fixes `1, ..., m`, then `f_s` and `f_(s^(-1))` are the identity on `K` and map every component of `X - K` to itself, and the homotopies above from their products to the identity move only the loops `c_k` with `k > m`, inside this one component. So `[f_s]` is in `V_K`, and the homomorphism is continuous. Conversely let `m` be given, and let `K` be the union of the loops `c_1, ..., c_m`, with a finite tree that connects them. If `[f_s]` is in `V_K`, then `f_s` fixes the free homotopy classes of `c_1, ..., c_m`, so `s` fixes `1, ..., m`, because different `c_k` have different classes in `H_1(X;Z)`. So the homomorphism is injective, and its inverse on the image is continuous. The image is in `PMap(X)`, which is closed in `Map(X)` by (c).

## Finite rank and infinitely many ends

Now let `X` have finite rank `n`, and let `E` be infinite; `E_l` is empty. By (a) we may assume that `X` is a tree `T` with space of ends `E` and with `n` loops at one vertex `*`.

*From homeomorphisms of `E` to `Map(X)`.* For `h in Homeo(E)` let `f_h: T -> T` be a proper map with `f_h(*) = *` that induces `h` on `E`; it exists by Algom-Kfir and Bestvina. If `f, g: T -> T` are two proper maps that fix `*` and induce the same map on `E`, then moving `f(x)` to `g(x)` along the shortest path in `T` is a homotopy that fixes `*`. It is proper: if `x` tends to an end `a`, then `f(x)` and `g(x)` tend to the same end `h(a)`, and so do the shortest paths between them. Extend `f_h` by the identity on the loops at `*`. By this remark `h -> [f_h]` is a homomorphism `Homeo(E) -> Map(X)`. Composed with the action on `E` it is the identity. If `K` is a finite subtree with `*` in it, together with the loops, and `h` maps the ends of every component of `X - K` to themselves, then `f_h` and `f_(h^(-1))` can be chosen such that they are the identity on `K` and map every component of `X - K` to itself. The homotopies along shortest paths from their products to the identity then stay in these components, so `[f_h]` is in `V_K`. So the homomorphism is continuous, and by (c) it is a homeomorphism onto its image.

*From permutations to homeomorphisms.* There are a point `a in E` and disjoint nonempty subsets `A_1, A_2, ...` of `E - {a}` that are open and closed in `E`, are homeomorphic to each other, and converge to `a`: every neighbourhood of `a` contains all but finitely many of them.

- If `E` has infinitely many isolated points, choose a sequence of different isolated points that converges to a point `a`.
- If not, remove the finitely many isolated points. What remains is not empty, compact, metrizable, totally disconnected and without isolated points, so it is a Cantor set, open and closed in `E`. Take a point `a` in it. The Cantor set without `a` is a disjoint union of Cantor sets that are open and closed and converge to `a`.

Fix homeomorphisms `a_k: A_1 -> A_k`. For `s in Sym(N)` let `h_s` be `a_(s(k)) a_k^(-1)` on `A_k` and the identity elsewhere. It is a bijection of `E`, continuous at `a` because `s(k)` tends to infinity with `k`, and so it is a homeomorphism; and `h_s h_t = h_(st)`. If `s` fixes `1, ..., m` for large `m`, then `h_s` moves only points near `a`; and if `h_s` is close to the identity, it maps each of the sets `A_1, ..., A_m` to itself, and so `s` fixes `1, ..., m`. So `Sym(N) -> Homeo(E)` is a homeomorphism onto its image. Together with the first step this proves case 2 of the theorem.

## The corollaries

*Corollary 1.* Every countable group `G` acts faithfully on the countable set `G x N` by left multiplication on the first factor, so it is a subgroup of `Sym(N)`. The group in `left-orderable-group-that-is-not-hyperlinear` is countable and not hyperlinear. (Any other such group will do.) So for infinite type all five statements are false. For finite type `Map(X)` is countable and residually finite, so all its subgroups are sofic and hyperlinear, and a countable group that is not residually finite does not embed. For `PMap(X)` the argument is the same.

*Corollary 2.* A Polish group is called non-archimedean if its open subgroups are a basis of neighbourhoods of the identity. These groups are exactly the closed subgroups of `Sym(N)`, up to isomorphism (Becker and Kechris, *The descriptive set theory of Polish group actions*, Theorem 1.5.1). By (b) `Map(X)` and all its closed subgroups are of this kind. With the theorem the first statement follows, and the second follows from it. For a countable group `G` choose the action on `G x N` above. The identity is the only element that fixes the point `(1,0)`. So the image of `G` in `Sym(N)` is discrete, and discrete subgroups of Polish groups are closed. []
