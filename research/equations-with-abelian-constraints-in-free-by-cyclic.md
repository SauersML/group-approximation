---
rg: 2
id: equations-with-abelian-constraints-in-free-by-cyclic
kind: claim
title: "If a finitely generated free-by-cyclic group has nontrivial center and virtually cyclic abelianization, then systems of equations with constraints in the abelianization are decidable in it (Ciobanu, Gray and Levine)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Laura Ciobanu, Robert D. Gray and Alex Levine, [*The Diophantine problem with constraints in some free-by-cyclic groups*](https://arxiv.org/abs/2610.29831), arXiv 2610.29831v1, 21 October 2026, Theorems 1.2, 1.6, 1.7 and 1.9 and Corollaries 1.8 and 1.10.

**Statement.** For a group `G` let `DP(G, ab)` be the problem whether a finite system of equations in `G` has a solution whose image in the abelianization satisfies a given finite system of equations there. Let F be a finitely generated free group.
1. If `G` is F-by-cyclic with nontrivial center and virtually cyclic abelianization, then `DP(G, ab)` is decidable. If the abelianization has torsion-free rank at least 3 instead, it is undecidable.
2. `DP(G, ab)` is decidable for `G = <a, b | a^p = b^q>`, `p, q ≥ 2`, so for all torus knot groups and all odd dihedral Artin groups, in particular for the braid group on three strands.
3. `DP(G, ab)` is undecidable for the first hydra group `<a, b, t | t a t^-1 = ab, t b t^-1 = b>`.
4. If `G` is an amalgam of two free groups of finite rank at least one over an infinite cyclic subgroup, then the existential theory of `G` is decidable, and `DP(G, ab)` is decidable if and only if both free groups have rank one.

**The question it answers.** Part 2 answers a question of Ciobanu and Garreta on the braid group on three strands and odd dihedral Artin groups. The authors say that it is open whether the first hydra group has a decidable Diophantine problem without constraints.

**What it gives us.** No page here uses it yet.
