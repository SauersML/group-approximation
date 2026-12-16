---
rg: 2
id: linear-groups-have-finite-completion-number
kind: claim
title: In SL_3(ℤ) two added elements turn every finite set into a tile; in linear groups with finite largest amenable normal subgroup A, |A| − 1 plus a sum of dimensions minus one is enough
distinct_from:
  tile-cost-gap-for-linear-groups: that is the theorem that in linear groups a bounded number of added elements is enough exactly when the largest amenable normal subgroup is finite; this lowers the number, for instance from three to two for SL_3(ℤ).
  completing-finite-sets-counts-direct-factors: that gives the exact number for products of hyperbolic-type groups with finite kernels; this gives upper bounds for linear groups.
---
**In plain words.** A tile is a finite set whose copies fill a group, without gaps and without overlaps. Take any finite set in the group SL_3(ℤ) of integer 3 × 3 matrices with determinant 1. This page shows that one can always turn it into a tile by adding two elements. Whether one element is always enough is open.

**Definitions.** A finite set T in a group G is a *tile* if G is a disjoint union of left translates cT. The *completion number* k(G) is the smallest number k such that every nonempty finite set F ⊂ G lies in a tile with at most |F| + k elements, and k(G) = ∞ if there is none. A *local field* is ℝ, ℂ, or a locally compact field with a nontrivial discrete absolute value. A homomorphism ρ : G → PGL(W) is *strongly irreducible* if no subgroup of finite index leaves a subspace invariant, except 0 and W. It *has a contracting sequence* if there are s_n in G such that matrices of norm 1 for ρ(s_n) converge to a matrix of rank one.

**Statement.**

1. *(A bound by dimensions.)* Let ρ_j : G → PGL(W_j), j = 1, …, q, q ≥ 1, be strongly irreducible homomorphisms over local fields, with d_j = dim W_j ≥ 2, such that each of them has a contracting sequence. Suppose that their common kernel K is finite. Then k(G) ≤ |K| − 1 + Σ_j (d_j − 1).
2. *(Linear groups.)* Let G be an infinite subgroup of GL_N over any field, and suppose that its largest amenable normal subgroup A is finite. Then k(G) ≤ |A| − 1 + Σ_O (d_O − 1), with the numbers d_O from the proof of `tile-cost-gap-for-linear-groups`, for any choice of the subgroup Γ_0 and of the local fields made there.
3. *(Examples.)* k(SL_3(ℤ)) is 1 or 2. For every d ≥ 2, k(SL_d(ℤ)) ≤ d − 1 if d is odd, and k(SL_d(ℤ)) ≤ d if d is even. For the free group F_2, k(F_2 × SL_3(ℤ)) is 2 or 3.

For d = 2 the bound is sharp: k(SL_2(ℤ)) = 2, see `completing-finite-sets-counts-direct-factors`.

**What is due to whom.** That k(G) is finite for a linear group G exactly when A is finite is the theorem of ga-trees, `tile-cost-gap-for-linear-groups`. Please cite that page for it. The author of this page found it independently at the same time, only for finitely generated groups; that proof was reviewed and is in the history of this page (commit e21dfc9b8). For part 1 ga-trees has the bound Σ_j (d_j − 1) + max(1, 2|K| − 2). The proof here is an addition to that proof and saves one element if K is trivial, and more if K is large.

**Idea.** Take long elements z_1, …, z_L. By ga-trees' proof every element x of the group makes at most d − 1 of them useless, if the matrices have size d: those whose direction lies near one hyperplane. So with d long elements there is always a good one. Now take only d − 1. Then there are elements x without a good one. But such an x is very special: its inverse nearly sends the whole space to one line, and this line is one of finitely many that are known in advance. If x and a neighbour xb were both of this kind, then b would map one of these lines to another, or to itself. The z_i can be chosen such that this does not happen for the finitely many b that matter. So such elements are isolated, and there x can take the role of an element of the given set.

**Open.** Is k(SL_3(ℤ)) one or two?

- *When one is enough.* Let F lie in a subgroup Δ ≠ 1 of SL_3(ℤ), and suppose that Δ and some z in SL_3(ℤ) of infinite order generate their free product Δ * ⟨z⟩. Then F lies in a tile with at most |F| + 1 elements, since a free product with an infinite factor has completion number 1 (`completing-finite-sets-counts-direct-factors`), and a tile of a subgroup is a tile of the group. This does not help for F ⊂ ℤ²: whether SL_3(ℤ) has any subgroup isomorphic to ℤ² * ℤ is an open question (Douba, Kubrak and Tsouvalas, [arXiv 2505.13639](https://arxiv.org/abs/2505.13639); Douba and Tsouvalas, [arXiv 2306.11262](https://arxiv.org/abs/2306.11262), Question 1.1).
- *Why the lower bound for products does not help.* It needs, for every added element z, two elements a and a′ of a fixed finite list such that a and z^{−1}a′z commute. In SL_3(ℤ) there is no such list, because z can be generic.
- *Why this proof does not give one.* With one long element z the bad elements are no longer isolated. Let U be a group of matrices 1 + pξ with a fixed row ξ and with columns p such that ξp = 0. There are elements x such that all elements xu with u in a large part of U are bad for the same z. So one would need a tiling that does not grow only from the inside to the outside.

**What was known.** See `tile-cost-gap-for-linear-groups`. That long elements throw everything outwards is an idea of Akhmedov, used by MacManus and Mineh ([arXiv 2401.09545](https://arxiv.org/abs/2401.09545)). We found no earlier statement on the number of added elements in linear groups (our graph and three web searches, 2026-12-16; a short search only).
