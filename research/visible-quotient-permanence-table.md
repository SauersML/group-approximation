---
rg: 2
id: visible-quotient-permanence-table
kind: claim
title: How the largest sofic quotient of a group behaves under products, free and graph products, extensions, wreath products, finite index and limits
distinct_from:
  sofic-radical-soficization: that identifies the sofic radical with the kernel of the map to the largest sofic quotient; this computes it for groups built from other groups.
  mf-radical-product-and-restricted-sum-formulas: that is the row on products for the class of MF groups; here the classes are the sofic and the hyperlinear groups, and there are more operations.
  full-mf-radical-groups-form-an-extension-colimit-class: that is about groups with no visible quotient at all, for MF.
  strong-mf-closure-class-and-soficity: that asks when a new group is completely visible; this asks how much of it is visible.
---

Let `C` be the class of countable sofic groups or the class of countable hyperlinear groups. For a countable group `G` let `R(G)` be the intersection of the kernels of all homomorphisms from `G` to groups in `C`, and `S(G) = G/R(G)`. This is the largest quotient in `C`: every homomorphism from `G` to a group in `C` factors through it. `S` is a functor, and `f(R(G)) <= R(G')` for every
homomorphism `f : G -> G'`.

**Table.** All groups are countable.

| | Operation | What is visible |
|---|---|---|
| 1 | quotient by `M <= R(G)` | `S(G/M) = S(G)` |
| 2 | finite products, restricted sums | `S(G x G') = S(G) x S(G')`, and the same for restricted sums |
| 3 | `H` of finite index in `G`, or `H` normal with amenable quotient | `R(H) = R(G)`: the invisible parts are the same subgroup |
| 4 | directed colimits, with maps `phi_i : G_i -> G` | `R(G)` is the union of the `phi_i(R(G_i))`, and `S(G)` is the colimit of the `S(G_i)` |
| 5 | limits of marked groups `G_n -> G` | a word in `R(G)` lies in `R(G_n)` for all large `n` |
| 6 | free products; graph products over a countable graph | the free product, or graph product, of the `S(G_v)` |
| 7 | amalgams and all other colimits | `S(colim G_i) = S(colim S(G_i))`. For doubles, `S(G *_H G) = S(G *_D G)` when `G` is in `C` and `D` is the dominion of `H` (`sofic-groups-have-nonsurjective-epimorphisms`), and the two copies of `G` in `S(G *_H G)` meet exactly in `D` |
| 8 | `N x| L` with `N` finitely generated and residually finite | `R(N x| L) = R(L)`, and `R(L)` acts trivially on `N` |
| 9 | permutational wreath products `B wr_X L` with `L` transitive on `X` | either no two places of `X` are identified, or `B` is seen only through its abelianization (precise form below) |
| 10 | wreath products `B wr L` with `B` nontrivial, sofic case | `S(B) wr S(L)` if `L` is sofic, and `B^ab wr S(L)` if it is not |

*Row 4 in words.* If something is invisible, finitely many relations are the reason. Let `w` be a word that is invisible in `G = <X | r_1, r_2, ...>`. Then it is already invisible in `<X | r_1, ..., r_m>` for some `m`.

*Row 9, precise form.* Let `W = (sum_X B) x| L`. Write `x ~ y` if `b_x` and `b_y` have the same image in `S(W)` for every `b` in `B`. This is an equivalence relation on `X` that `L` preserves. If it is not equality, then `S(W) = S(B^ab wr_(X/~) L)`.

*Row 10 in words.* If one nontrivial element of the acting group is invisible, all commutators of the lamps become invisible.

**What is not determined.** For an extension `1 -> N -> G -> Q -> 1` one has only `R(N) <= R(G)` and `R(G)N/N <= R(Q)`. For which `N` the part `N ∩ R(G)` is trivial in every `G`, for the class of sofic groups, is answered in `when-a-normal-subgroup-can-be-hidden`: exactly when `N` has trivial centre and all finitely generated groups of automorphisms of `N` are sofic. Both can be trivial when `R(G)` is not: in the wreath products of Kun and Thom (`kun-thom-nonsofic-wreath` for the sofic class, `hyperlinear-rf-gluing-permanence-fails` for the hyperlinear class) `N` is a sum of groups of order 2 and `Q` is residually finite. In row 5, `R(G_n)` may be nontrivial for all `n` when `R(G)` is trivial. Let `Q` be a group outside `C` with distinct nontrivial generators `a_1, ..., a_k`, and mark `Q * <t>`, with `t` of infinite order, by `t, a_1 t^n, a_2 t^(2n), ..., a_k t^(kn)`. By the normal form in free products there is no relation of length less than `n`, so these marked groups converge to a free group.

**Credit.** The table is elementary once the closure theorems for sofic and hyperlinear groups are known. Rows 1, 2 and a part of row 3 have counterparts for MF groups in this graph. We did not find the table in print; row 6 for free products and row 7 are the general behaviour of a reflection onto a subcategory.
