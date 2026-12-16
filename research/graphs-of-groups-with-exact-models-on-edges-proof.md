---
rg: 2
id: graphs-of-groups-with-exact-models-on-edges-proof
kind: route
title: Finite quotients and amenable groups give models whose K-theory on amenable subgroups is exactly the trace, by Atiyah's L2-index theorem, so edges can be glued
target: amenable-edge-graphs-of-rf-groups-are-mf-with-traces
requires: [mf-with-traces-closed-under-low-dimensional-amalgams]
---

**Notation** as in `mf-with-traces-low-dimensional-amalgams-proof` (called [P] here): `Q` is the universal UHF algebra, `Q_w` its norm ultrapower with trace `tr_w`; a homomorphism `pi : G -> U(Q_w)` is *regular* if `tr_w(pi(g)) = 0` for `g != 1`. A countable group is MF with traces if and only if it has a regular homomorphism.

For an amenable group `A` let `t_A : K_0(C*(A)) -> R` be the map given by the canonical trace. Its values are rational (Lück; see the proof of Theorem B in Schafhauser, arXiv:1807.07381). Rational numbers are elements of `K_0(Q_w)` by constant sequences. A regular `pi : G -> U(Q_w)` is **exact on** an amenable subgroup `A` of `G` if the map `K_0(C*(A)) -> K_0(Q_w)`
induced by `pi|_A` is `t_A`. Exactness does not change if `pi` is conjugated by a unitary of `Q_w`.

## Step 1. Residually finite groups have a regular homomorphism that is exact on every amenable subgroup

Let `G` be countable and residually finite. Choose normal subgroups `N_1 >= N_2 >= ...` of finite index with trivial intersection. The regular representations of `G/N_n` give homomorphisms `G -> U(M_(d_n))`, `d_n = [G : N_n]`, and with unital embeddings `M_(d_n) -> Q` a homomorphism `pi : G -> U(Q_w)`. It is regular: the trace of `g != 1` is `0` as soon as `g` is not in `N_n`.

Let `A` be an amenable subgroup and `x` in `K_0(C*(A))`. The restriction of the regular representation of `G/N_n` to `A` is a multiple of the regular representation `r_n` of the finite group `F_n = A/(A n N_n)`. So the `n`-th coordinate of `K_0(pi|_A)(x)` is `r_n(x)/|F_n|`, where `r_n(x)` is the integer that `x` gets from `r_n : C*(A) -> M_(|F_n|)`. We show:

**(L)** `r_n(x) = |F_n| t_A(x)` for all large `n`.

`A` satisfies the Baum--Connes conjecture (Higson and Kasparov), so `x` is the image under the assembly map `m_A` of some `y` in `K_0^A(X)`, where `X` is a proper `A`-CW-complex with finitely many orbits of cells. Its isotropy groups are finite and form finitely many conjugacy classes. The groups `A n N_n` are normal in `A` and decrease to `1`. So for large `n` the group
`N = A n N_n` meets every isotropy group trivially and acts freely on `X`. Fix such `n` and put `F = F_n`.

Let `res : K_0(C*(A)) -> K_0(C*(N))` be the restriction, induced by the inclusion of `C*(A)` in `M_|F|(C*(N))`. The representation `r_n` is induced from the trivial representation `e` of `N`, so `r_n(x) = e(res x)`. The canonical traces satisfy `t_N(res x) = |F| t_A(x)`. Assembly commutes with restriction to the subgroup `N` of finite index: the `C*(N)`-valued inner product on the module of a cycle is the conditional expectation of the `C*(A)`-valued one, and the operator is the same. So `res x = m_N(z)` for the restriction `z` of `y` in
`K_0^N(X) = K_0(X/N)`. Since `N` acts freely, `e(m_N(z))` is the index of `z` on the compact space `X/N`, and `t_N(m_N(z))` is its `L^2`-index on the covering `X`. By Atiyah's `L^2`-index theorem they are equal (in this form: Chatterji and Mislin, *Atiyah's L2-index theorem*, Enseign. Math. 49, 2003). Hence `r_n(x) = e(res x) = t_N(res x) = |F| t_A(x)`. This is (L), so
`pi` is exact on `A`.

## Step 2. Amenable groups have a regular homomorphism that is exact on every subgroup

Let `G` be countable and amenable. `C*(G) = C*_r(G)` is nuclear and satisfies the UCT, its canonical trace is faithful and amenable, and `t_G` has rational values, so it is a homomorphism `K_0(C*(G)) -> K_0(Q)` compatible with the traces and the units. By Schafhauser, arXiv:1807.07381, Corollary 5.4 (1), there is a unital *-homomorphism `C*(G) -> Q` that preserves the trace and induces `t_G`
on `K_0`. Its restriction to `C*(A)`, for a subgroup `A`, induces `t_G` composed with `K_0(C*(A)) -> K_0(C*(G))`, and this is `t_A`.

## Step 3. Edge groups in the class `𝒜`

Let `A` be in `𝒜` and `pi` any regular homomorphism of a group that contains `A`. By [P], Step 1, the symmetrization `pi^s` maps `[1]` to `1` and kills a complement of the line of `[1]` in `K_0(C*(A)) (tensor) Q`. The standard part of `K_0(pi^s)` is `t_A`, because `pi^s` is regular. So `t_A` kills the same complement, and `pi^s` is exact on `A`.

## Step 4. Gluing

*Conjugacy.* Let `A` be amenable and let `p, q : A -> U(Q_w)` be regular and exact on `A`. Then `p` and `q` are conjugate by a unitary of `Q_w`. This is [P], Step 2, where only the equality of the maps on `K_0` and of the traces is used.

*Amalgams.* Let `pi_i : G_i -> U(Q_w)` be regular, and exact on a common amenable subgroup `A`. By [P], Steps 3 and 4, with `pi_i` in place of `pi_i^s`, there are unitaries `U_1, U_2` in `Q_w` such that `U_1 pi_1 U_1^*` and `U_2 pi_2 U_2^*` agree on `A` and define a regular homomorphism of `G_1 *_A G_2`.

*HNN extensions.* Let `pi : G -> U(Q_w)` be regular, `f : A -> G` injective, `A` amenable, and `pi` exact on `A` and on `f(A)`. Then `pi|_A` and `pi o f` are regular and exact on `A`, hence conjugate, and by [P], Steps 3 and 5, with `pi` in place of `pi^s`, `pi` extends to a regular homomorphism of the HNN extension.

In both cases the restriction of the new homomorphism to each of the old groups is conjugate to the old homomorphism. So it is still exact on every amenable subgroup of an old group on which the old one was exact.

*Graphs.* Choose for every vertex group a regular homomorphism that is exact on the edge groups at this vertex: by Step 1 or Step 2, or by Step 3. The fundamental group of a finite connected graph of groups is obtained from the vertex groups by finitely many amalgams along the edges of a maximal tree, and then by one HNN extension for each remaining edge. Every edge group used is a
subgroup of one or two vertex groups. By the last paragraph the homomorphisms constructed so far are exact on the edge groups that are still to be used. So every step can be carried out. For a countable graph, the fundamental group is the increasing union of the fundamental groups of finite connected subgraphs, and MF with traces passes to such unions.
