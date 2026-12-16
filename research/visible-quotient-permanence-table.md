---
rg: 2
id: visible-quotient-permanence-table
kind: claim
title: How the largest sofic quotient of a group behaves under products, free and graph products, gluing along finite groups, extensions, wreath products, finite index, small quotients and limits
distinct_from:
  sofic-radical-soficization: that identifies the sofic radical with the kernel of the map to the largest sofic quotient; this computes it for groups built from other groups.
  mf-radical-product-and-restricted-sum-formulas: that is the row on products for the class of MF groups; here the classes are the sofic and the hyperlinear groups, and there are more operations.
  full-mf-radical-groups-form-an-extension-colimit-class: that is about groups with no visible quotient at all, for MF.
  strong-mf-closure-class-and-soficity: that asks when a new group is completely visible; this asks how much of it is visible.
---

Let `C` be the class of countable sofic groups or the class of countable hyperlinear groups. For a countable group `G` let `R(G)` be the intersection of the kernels of all homomorphisms from `G` to groups in `C`, and `S(G) = G/R(G)`. This is the largest quotient in `C`: every homomorphism from `G` to a group in `C` factors through it. `S` is a functor, and `f(R(G)) <= R(G')` for every
homomorphism `f : G -> G'`.

**Table.** All groups are countable.

| | Construction | What is visible | Status |
|---|---|---|---|
| 1 | quotient by `M <= R(G)` | `S(G/M) = S(G)` | proved |
| 2 | finite products, restricted sums | `S(G x G') = S(G) x S(G')`, and the same for restricted sums | proved |
| 3 | `H` of finite index in `G`, or `H` normal with amenable quotient | `R(H) = R(G)`: the invisible parts are the same subgroup | proved |
| 4 | directed colimits, with maps `phi_i : G_i -> G` | `R(G)` is the union of the `phi_i(R(G_i))`, and `S(G)` is the colimit of the `S(G_i)` | proved |
| 5 | limits of marked groups `G_n -> G` | a word in `R(G)` lies in `R(G_n)` for all large `n` | proved |
| 6 | free products; graph products over a countable graph | the free product, or graph product, of the `S(G_v)` | proved |
| 7 | amalgams and all other colimits | `S(colim G_i) = S(colim S(G_i))`. For doubles, `S(G *_H G) = S(G *_D G)` when `G` is in `C` and `D` is the dominion of `H` (`sofic-groups-have-nonsurjective-epimorphisms`), and the two copies of `G` in `S(G *_H G)` meet exactly in `D` | proved; how much the colimit loses is a separate question |
| 8 | `N x| L` with `N` finitely generated and residually finite | `R(N x| L) = R(L)`, and `R(L)` acts trivially on `N` | proved |
| 9 | permutational wreath products `B wr_X L` with `L` transitive on `X` | either no two places of `X` are identified, or `B` is seen only through its abelianization (precise form below) | proved; which places are identified depends on the action |
| 10 | wreath products `B wr L` with `B` nontrivial | `S(B) wr L` if `L` is in `C`, and `B^ab wr S(L)` if it is not | proved |
| 11 | amalgams, HNN extensions and graphs of groups with *finite* edge groups | `S(A *_F B) = S(A) *_F S(B)` if `F` meets neither `R(A)` nor `R(B)`; in general the same construction from quotients of the pieces (precise form below) | proved |
| 12 | quotient by a finite normal subgroup `N`, or by a union of such | `R(G/N) = R(G)N/N` | proved |
| 13 | quotient by a central subgroup `N`, hyperlinear groups | `R(G/N) = R(G)N/N` | proved; the main step is due to Thom |
| 14 | quotient by a central subgroup `N`, sofic groups | the formula of row 13 fails | counterexample, given a preprint; every counterexample gives a hyperlinear group that is not sofic |
| 15 | `1 -> N -> G -> Q -> 1` with `N` amenable | `R(G) = 1` does not give `R(Q) = 1`, and `R(Q) = 1` does not give `R(G) = 1` | counterexamples; for sofic groups by a theorem of Kun and Thom that is proved in Lean here, for hyperlinear groups given preprints |

*Row 4 in words.* If something is invisible, finitely many relations are the reason. Let `w` be a word that is invisible in `G = <X | r_1, r_2, ...>`. Then it is already invisible in `<X | r_1, ..., r_m>` for some `m`.

*Row 9, precise form.* Let `W = (sum_X B) x| L`. Write `x ~ y` if `b_x` and `b_y` have the same image in `S(W)` for every `b` in `B`. This is an equivalence relation on `X` that `L` preserves. If it is not equality, then `S(W) = S(B^ab wr_(X/~) L)`.

*Row 10 in words.* If one nontrivial element of the acting group is invisible, all commutators of the lamps become invisible.

*Row 11, precise form.* Let `G` be the fundamental group of a countable connected graph of countable groups `G_v` with finite edge groups `G_e`. Call a choice of normal subgroups `K_v` of the `G_v` a *visible family* if every `G_v/K_v` is in `C`, and if for every edge `e` the two embeddings of `G_e` pull back the subgroups at its ends to the same subgroup `K_e` of `G_e`.
- There is a smallest visible family `(K_v)`, and `R(G) ∩ G_v = K_v`.
- `R(G)` is the normal closure in `G` of the union of the `K_v`.
- `S(G)` is the fundamental group of the graph of groups with vertex groups `G_v/K_v` and edge groups `G_e/K_e`.

*How to find the family.*
- If no `R(G_v)` meets an edge group in an element other than 1, then `K_v = R(G_v)`.
- If `F` has prime order and lies in `R(A)` or in `R(B)`, then `S(A *_F B) = S(A/<<F>>) * S(B/<<F>>)`, where `<<F>>` is the normal closure in `A` or in `B`.
- For an HNN extension `<A, t | t c t^-1 = f(c), c in F>` take the smallest normal subgroup `K` of `A` with `A/K` in `C` and `f(F ∩ K) = f(F) ∩ K`.
- In general go in rounds. Start with `K_v = R(G_v)`. In each round add to each side of an edge what the other side kills in the edge group, take the normal closure, and add what is hidden in the quotient. For a finite graph this stops after at most `2 sum_e log_2 |G_e|` rounds.

*The two hidden parts are not enough.* There is an amalgam `G = 2V *_F B` with `|F| = 2` and `B` in `C` in which `R(G)` is larger than the normal closure of `R(2V)` and `R(B)`. Here `2V` is Brin's group, which is completely hidden.

*Row 11 in words.* If two groups are glued along a finite piece, what finite models see of the whole is obtained by gluing what they see of the parts, after both sides have agreed on what is left of the common piece.

*Row 13, addition.* The formula also holds if `N` is contained in the hypercenter of `G`. In particular `G/Z(G)` is hyperlinear if `G` is.

*Row 14, precise form.* Suppose that the group `K` in `dyadic-de-cornulier-thom-group-is-nonsofic` is not sofic, as Burton and Juschenko prove in a preprint. Then there is a countable linear group `G`, so `R(G) = 1`, with a central infinite cyclic subgroup `N` such that `G/N` is not sofic. And there is a countable sofic group `G` with infinite cyclic center such that `G/Z(G)` is not sofic. So, given this preprint, the two classes differ in a closure property: hyperlinear groups are closed under division by central subgroups, and sofic groups are not.

*Row 14 in words.* A matrix model can turn the central elements into numbers and then forget the numbers. A permutation has no numbers to forget.

*Row 15, precise form.* Let `A = EL_3(F_2[x_1^(+-1), x_2^(+-1), x_3^(+-1)]) x| SL_3(Z)` and `Gamma = EL_3(F_2[x_1, x_2, x_3])`, the smallest pair of Kun and Thom. The group `A` is residually finite. The wreath product `W = (Z/2) wr_(A/Gamma) A` over the cosets of `Gamma` is not sofic.
- *The kernel and the quotient are visible, the group is not:* `G = W`, with `N` the sum of the groups of order 2 and `Q = A`.
- *The group is visible, the quotient is not:* `G = (Z/2) wr A`, which is residually finite, and `Q = W`. The map `G -> W` adds up the lamps in each coset of `Gamma`, and `N` is its kernel.

So in both halves `N` can be an elementary abelian 2-group, and the visible groups can be residually finite. That `W` is not sofic is proved by Kun and Thom in a preprint (https://arxiv.org/abs/2608.06222, `kun-thom-nonsofic-wreath`). For this pair it is proved in this repository in Lean without hypotheses: `cosetWreath_not_isSofic` in `GroupApproximation/SurjunctiveNonsofic/WreathWitnessEndpoint.lean`. By `hyperlinear-rf-gluing-permanence-fails`, which depends on a preprint of Liu and one of Thom, `W` is not hyperlinear either, and then the same two examples serve for hyperlinear groups.
For sofic groups `N` can even be cyclic: infinite and central in the half where `G` is visible (row 14, given the preprint of Burton and Juschenko), and central of order 2 in the other half (`hill-extensions-over-sl6z-are-nonsofic`, given the preprint named there). For hyperlinear groups row 13 excludes central `N` in the first of these halves. For amenable `Q` row 3 gives `R(G) = R(N)`.

*Why Brin's group `2V` does not free row 14.* `2V` is not hyperlinear (`brin-2v-trivial-maps-to-matrix-ideal-quotients`), and it is simple and not amenable. For sofic groups, every counterexample to `R(G/N) = R(G)N/N` with central `N` gives a hyperlinear group that is not sofic, and such a group does not contain `2V`. In row 15, if `N` is amenable and `G/N` is in `C`, then `G` does not contain `2V`. We do not know whether `2V` lies in a quotient of a sofic group by an amenable normal subgroup. For solvable kernels this is the question whether one group is sofic (`sofic-mod-abelian-iff-free-mod-n-prime-is-sofic`). For hyperlinear groups the formula `R(G/N) = 1` holds for all visible `G` and all `N` with a mean that is invariant under `N` and under conjugation by `G` (`dividing-by-kernels-with-invariant-mean`).

*Status.* "Proved" means a written proof by AI agents that one AI reader has checked. No human expert and no proof assistant has checked the table. In row 15 two facts are in Lean, that `A` is residually finite and that `W` is not sofic, and not the rest of the row.

**What is not determined.** For an extension `1 -> N -> G -> Q -> 1` one has only `R(N) <= R(G)` and `R(G)N/N <= R(Q)`. For which `N` the part `N ∩ R(G)` is trivial in every `G`, for the class of sofic groups, is answered in `when-a-normal-subgroup-can-be-hidden`: exactly when `N` has trivial centre and all finitely generated groups of automorphisms of `N` are sofic. Both can be trivial when `R(G)` is not: in the wreath products of Kun and Thom (`kun-thom-nonsofic-wreath` for the sofic class, `hyperlinear-rf-gluing-permanence-fails` for the hyperlinear class) `N` is a sum of groups of order 2 and `Q` is residually finite. In row 5, `R(G_n)` may be nontrivial for all `n` when `R(G)` is trivial. Let `Q` be a group outside `C` with distinct nontrivial generators `a_1, ..., a_k`, and mark `Q * <t>`, with `t` of infinite order, by `t, a_1 t^n, a_2 t^(2n), ..., a_k t^(kn)`. By the normal form in free products there is no relation of length less than `n`, so these marked groups converge to a free group.

**What was known for rows 11 to 15.** That a group as in row 11 is sofic if all vertex groups are is in L. Ciobanu, D. Holt and S. Rees, *Sofic groups: graph products and graphs of groups*, https://arxiv.org/abs/1212.2739. That a quotient of a hyperlinear group by a central subgroup is hyperlinear is due to A. Thom, *Examples of hyperlinear groups without factorization property*, https://arxiv.org/abs/0810.2180 (Remark 3.4 according to a search result for the arXiv version; the number may differ in the journal). The quotient `G/N` in the first example of row 14 is the group for which Burton and Juschenko prove that it is not sofic; Thom had shown that it is hyperlinear. Two web searches on 2026-12-16 (the queries are in the review) found no formula for the hidden part as in rows 11 to 13 and not the second example in row 14. Only excerpts were read, and no priority is claimed.

**Credit.** The table is elementary once the closure theorems for sofic and hyperlinear groups are known. Rows 1, 2 and a part of row 3 have counterparts for MF groups in this graph. We did not find the table in print; row 6 for free products and row 7 are the general behaviour of a reflection onto a subcategory.
