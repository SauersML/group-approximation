---
rg: 2
id: group-algebras-that-are-domains-in-no-division-ring
kind: claim
title: "For every prime p there is a finitely presented torsion-free hyperbolic group whose group algebra is a domain over every field and embeds in no division ring over fields of characteristic p (Mghirbi and Douglas)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Nidhal Mghirbi and Seth Douglas, [*Group algebras that are domains but embed in no division ring*](https://arxiv.org/abs/2611.36189), arXiv 2611.36189v1, 26 November 2026, Theorems A and D.

**Statement.** 1. For every prime `p` there is a finitely presented, torsion-free, hyperbolic group `Γ_p`, diffuse in the sense of Bowditch, such that `K[Γ_p]` is a domain for every field `K` and has no injective ring homomorphism to a division ring if `K` has characteristic `p`. Some `w ≠ 1` in `Γ_p` is sent to 1 by every homomorphism from `Γ_p` to the multiplicative group of a division ring of characteristic `p`.
2. There is a diffuse group with three generators and a central element `z` of infinite order such that every homomorphism to the multiplicative group of a division ring of positive characteristic sends `z` to 1, and so does every finite-dimensional linear representation over a field.

**The question it answers.** Problem 1.5 of the Kourovka Notebook (Bokut, 1965): can a group ring have no zero divisors and yet not embed in a skew field? The answer is yes for group algebras over fields of every positive characteristic. The authors say that the question stays open for integral group rings and in characteristic zero, and that Problem 1.6 (Malcev), on right-ordered groups, stays open too.

**What it gives us.** The group `Γ_p` is torsion-free and hyperbolic but not bi-orderable, because the group algebra of a bi-orderable group over any field embeds in a division ring (`malcev-neumann-series-over-bi-ordered-group-is-division-ring`). So for torsion-free hyperbolic groups being a domain is not enough for an embedding. Related: `division-ring-embedding-torsion-free-one-group-tester`.
