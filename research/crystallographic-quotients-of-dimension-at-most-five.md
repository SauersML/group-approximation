---
rg: 2
id: crystallographic-quotients-of-dimension-at-most-five
kind: claim
title: Proper cocompact algebraic actions whose nonsolvable part has dimension at most five are virtually polycyclic
---
**Statement.** Let `G` be a real algebraic group, `H` an algebraic subgroup that contains a maximal reductive subgroup of `G`, and `Γ` a subgroup of `G` that acts properly discontinuously and with compact quotient on `X = G/H`. Suppose that `Γ` has a virtually solvable normal subgroup `N` of Hirsch length

`h(N) >= dim X - 5`.

Then `Γ` is virtually polycyclic.

**Two special cases.**

1. (`N = 1`.) If `dim X <= 5`, then `Γ` is virtually polycyclic.
2. (`G = Aff(R^n)`.) This is [[auslander-conjecture-for-large-solvable-radical]].

**Relation to the literature.** Case 1 without the bound on `dim X` is Conjecture 2 of G. Tomanov, https://arxiv.org/abs/1507.08179, and a form of Question 1 of K. Dekimpe and N. Petrosyan, https://arxiv.org/abs/1007.2749. Known were:

* `dim X <= 3` (Dekimpe and Petrosyan, Theorem 3.7);
* all dimensions, if the simple factors of `G` have real rank at most `1` (both papers);
* `X = R^n` with affine action and `n <= 6` (Abels, Margulis and Soifer), and affine actions on nilpotent groups of dimension at most `6` (Dekimpe and Petrosyan).

**Earlier claims without proof.** For `dim X <= 4` Tomanov announced case 1 in the same paper ("The proof will appear elsewhere"). The survey of Danciger, Drumm, Goldman and Smilga, https://arxiv.org/abs/2002.09520, p. 66, credits that paper with case 1 for `dim X <= 5`; the paper itself treats dimension `5` only for affine actions. So case 1 is not claimed here as a new statement. We found no proof in print for `dim X = 4` or `5` (this graph, arXiv, web and Zenodo, 2026-12-16), and we give one.

**Why five.** After division by the solvable radical, a counterexample is a group `Λ` of cohomological dimension `m = dim X_1` that is discrete in a semisimple group `L`, and `L` acts faithfully on `R^m` in such a way that every element has the eigenvalue `1`. So `m <= dim L/K`. For `m <= 5` this leaves only five pairs: `SL_3` on `3+1` and `3+1+1`, `SL_4` and `Sp_4` on `4+1`, and `SO(3,2)` on `5`. They are excluded by three known ideas: the theorem of Abels, Margulis and Soifer for `SO(3,2)`, the rigidity of lattices for `3+1+1`, and the dynamics of an element and a conjugate of its inverse for the three cases `3+1` and `4+1`. In dimension `6` three pairs resist; they are listed under Attempts in [[auslander-conjecture-affine-crystallographic-groups]].
