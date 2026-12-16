---
rg: 2
id: norms-in-reduced-group-algebras-can-be-computed
kind: claim
title: "The norm of the reduced C*-algebra is computable for infinite hyperbolic groups, and for finitely generated groups with rapid decay and solvable word problem (Goldbring)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Isaac Goldbring, [*Computable presentations of reduced group C*-algebras of hyperbolic groups*](https://arxiv.org/abs/2610.05986), arXiv 2610.05986v1, 5 October 2026, Theorem 1.2; Isaac Goldbring, [*Computable presentations of reduced group C*-algebras of groups with the rapid decay property*](https://arxiv.org/abs/2610.05990), arXiv 2610.05990v1, 5 October 2026, Theorems 1.1 and 3.1.

**Statement.** The norm on `C*_r(G)` is computable if some algorithm finds, for every element `a` of the group ring of `G` with Gaussian rational coefficients and every `k`, a rational number at distance less than `2^(-k)` from the norm of `a` in `C*_r(G)`.
1. It is computable for every infinite hyperbolic group `G`.
2. Let `G` be finitely generated with property RD (rapid decay). The norm is computable if and only if `G` has solvable word problem.
3. There is a finitely presented group `G` with solvable word problem for which the norm is not computable.

**The question it answers.** Part 1 answers a question of Sinclair. Fritz, Netzer and Thom had proved computability for finitely presented amenable groups with solvable word problem. For part 3 the author knew of no earlier example, even among finitely generated groups.

**What it gives us.** The group of part 3 is not amenable, by the theorem of Fritz, Netzer and Thom, and does not have property RD, by part 2.
