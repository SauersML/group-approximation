---
rg: 2
id: dense-periodic-measures-fail-for-powers-and-products
kind: claim
title: Dense periodic measures of automorphisms of compact abelian groups do not pass to the square of the map or to products, and Hilbert-Schmidt stability does not pass to subgroups of index two
distinct_from:
  amenable-lerf-group-not-permutation-stable: that is a finitely generated group that is not permutation stable; this is about passing to subgroups of finite index, and the groups here are not finitely generated.
---
A topological dynamical system `(G,X)`, with `X` compact, has *dense periodic measures* if every `G`-invariant Borel
probability measure on `X` is a weak-* limit of `G`-invariant probability measures with finite supports.

**Statement.** Let `p` be an odd prime. There are a compact metrizable abelian group `X` and a continuous
automorphism `T` of `X`, with `pX = 0`, such that

1. the action of `Z` on `X` by the powers of `T` has dense periodic measures;
2. the action of the subgroup `2Z`, that is, by the powers of `T^2`, does not;
3. the product of `(X,T)` with the finite system `(Z/3, -1)` does not.

**Consequence.** Let `A` be the Pontryagin dual of `X`. The metabelian group `A x| Z` is Hilbert--Schmidt stable, and its subgroup
`A x| 2Z` of index two is not. So Hilbert--Schmidt stability does not pass to subgroups of finite index.

**The questions it answers.** A. Levit, I. Vigdorovich, *Characters of solvable groups, Hilbert--Schmidt stability and dense
periodic measures*, arXiv:2206.02268, Question 1: "Let H be a finite index subgroup of G. Assume that
the system (G,X) has dense periodic measures. Is the same true for the system (H,X)?" The answer is no, by part 2.

R. Yaari, *Density of finitely supported invariant measures for automorphisms of compact abelian groups*, arXiv:2507.14113,
introduction: "given two abelian group dynamical systems with dense periodic measures, does their product admit dense periodic
measures?" The answer is no, by part 3. Yaari gives a counterexample for general systems.

We found no earlier answers in arXiv and web searches on 2026-12-15.

**Limits.** `A` is not finitely generated as a module over `Z[t,t^(-1)]`, so `A x| Z` is not finitely generated. If the dual
module is finitely generated, every power of the automorphism has dense periodic measures (Yaari, Theorem 1.1), so for `G = Z` the
answer to Question 1 is then yes, and so is the answer to the product question if both dual modules are finitely generated. For `Z^d`, `d >= 2`, with the descending chain condition, Question 1 is not settled here. Whether stability passes to
subgroups of finite index of finitely generated groups is not settled here.
