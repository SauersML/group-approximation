---
rg: 2
id: isomorphism-one-relator-solvable-bs-intersections
kind: claim
title: "Given the relative hyperbolicity theorem of arXiv:2612.24512: among one-relator groups, isomorphism with a given group is decidable if any two Baumslag-Solitar subgroups of that group which meet nontrivially generate a solvable group; this property is decidable too"
---

A *Baumslag-Solitar subgroup* is a subgroup isomorphic to `BS(m,n) = ⟨b, s | sb^m s⁻¹ = b^n⟩` for some `m, n ≠ 0`. This includes `Z²`. We say that a torsion-free group has property **(S)** if any two of its Baumslag-Solitar subgroups with nontrivial intersection generate a solvable group. (Applied to one subgroup twice: all of them are solvable, so they are groups `BS(1,n)`.)

**Theorem.** There is an algorithm that takes two finite presentations with one relator each. It decides whether the first group has torsion or property (S). If so, it decides whether the two groups are isomorphic.

The proof uses Theorem A of O. Kharlampovich and A. Miasnikov, *Relative hyperbolicity of one-relator groups, and their Baumslag-Solitar subgroups*, arXiv:2612.24512, a preprint of 15 December 2026. We have read its introduction and the sections on the peripheral family, not the whole proof.

Route: `isomorphism-one-relator-solvable-bs-intersections-proof`.

## Which groups have property (S)

- Groups without Baumslag-Solitar subgroups, so all hyperbolic ones.
- Groups in which maximal abelian subgroups are malnormal (CSA groups). They may contain `Z²`.
- Groups that are hyperbolic relative to subgroups `BS(1,n)`. Compare `isomorphism-relative-to-solvable-bs-decidable`.

These do not have it:

- Groups that contain `F₂ × Z`, for example `BS(m,n)` with `|m|, |n| ≥ 2`: take `⟨x,z⟩` and `⟨y,z⟩`.
- The group of Baumslag and Gersten, `⟨a, s | (sas⁻¹)a(sas⁻¹)⁻¹ = a²⟩`. Let `t = sas⁻¹`. The subgroups `⟨a,t⟩` and `s⟨a,t⟩s⁻¹ = ⟨t, sts⁻¹⟩` are both `BS(1,2)` and share `t`. In a solvable group `BS(1,k) = Z[1/k] ⋊ Z` containing both, `tat⁻¹ = a²` forces `t` outside `Z[1/k]`, and `(sts⁻¹)t(sts⁻¹)⁻¹ = t²` forces `t` inside.

## Where this stands in the isomorphism problem

It is not known whether the isomorphism problem for one-relator groups is decidable (Wikipedia, *One-relator group*, revision 1388796648 of 30 November 2026; survey arXiv:2501.18306). With the theorem above and `isomorphism-with-gbs-one-relator-groups-decidable`, **what is left** are pairs of torsion-free groups that both contain two Baumslag-Solitar subgroups which meet nontrivially and generate a group that is not solvable, and that are both not generalized Baumslag-Solitar groups. (Further known classes are listed on that page.)

## What is ours and what is not

The two large theorems, relative hyperbolicity and the comparison of relatively hyperbolic groups, are by Kharlampovich and Miasnikov and by Dahmani and Touikan. The special case of CSA groups follows at once from the theorem of Dahmani and Groves on toral relatively hyperbolic groups and from Kharlampovich and Miasnikov, *CSA one-relator groups and toral relative hyperbolicity*, arXiv:2612.22503 (14 December 2026), Theorem A; Corollary 21 there decides whether a torsion-free one-relator group is CSA. (Theorem C of the first paper says the same as this Theorem A.) We add property (S), the algorithm that recognizes it, and the check that the groups `BS(1,n)` are admissible as peripheral subgroups. Searched on 16 December 2026: two web searches (excerpts), arXiv:2612.24512 and arXiv:2610.25305 for statements on the isomorphism problem, and this repository. We found no statement of the theorem.

## Attempts, and the next question

**A natural class that is too small.** One would like to say: a one-relator group is hyperbolic relative to its maximal Baumslag-Solitar subgroups, or relative to its maximal generalized Baumslag-Solitar subgroups. The Baumslag-Gersten group shows that this fails. A malnormal family that carries its Baumslag-Solitar subgroups contains the whole group: a member that contains `⟨a,t⟩` meets its conjugate by `s` in `t`, so it contains `s`.

**What the remaining peripheral subgroups look like.** If a torsion-free one-relator group `G = F/⟨⟨w⟩⟩` contains a Baumslag-Solitar subgroup, then `w` has primitivity rank 2, and all these subgroups lie in conjugates of one subgroup `P`, which has two generators and one relator (Louder and Wilton; malnormal by arXiv:2612.24512, Proposition 3.1). An isomorphism between two such groups takes `P` to a conjugate of `P`: each is a two-generator subgroup that is not free, so it lies in a conjugate of the other. So one has to compare two-generator one-relator groups first, and then to solve an orbit problem for their automorphisms. The method of Dahmani and Touikan needs residually finite peripheral subgroups, and `BS(2,3)` and the Baumslag-Gersten group are not residually finite. A replacement for Dehn fillings is needed there.
