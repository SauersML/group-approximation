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

**Known or announced before.** Let `m = dim X`. Case 1 without a bound on `m` is Conjecture 2 of G. Tomanov and a form of Question 1 of K. Dekimpe and N. Petrosyan.

| Case | Who | What is in print | Where |
|---|---|---|---|
| `m <= 3` | Dekimpe, Petrosyan | statement and proof | https://arxiv.org/abs/1007.2749, Theorem 3.7 |
| `m = 4` | Tomanov | announced: "The proof will appear elsewhere"; we found no proof | https://arxiv.org/abs/1507.08179, p. 2 |
| `m = 5` | credited to Tomanov by Danciger, Drumm, Goldman, Smilga | the credit only; the paper cited there claims `m <= 4`; we found no proof | https://arxiv.org/abs/2002.09520, p. 66 |
| all `m`, simple factors of `G` of real rank at most `1` | Dekimpe, Petrosyan; Tomanov | statement and proof | https://arxiv.org/abs/1007.2749, Theorem 3.1; https://arxiv.org/abs/1507.08179, Theorem 1.2 |
| `X = R^n`, affine action, `n <= 6` | Fried, Goldman (`n <= 3`); Tomanov (`n <= 5`); Abels, Margulis, Soifer (`n <= 6`) | statement and proof | Adv. Math. 47 (1983), 1–49; https://arxiv.org/abs/1507.08179, Theorem 4.5; https://arxiv.org/abs/2011.12788, https://doi.org/10.1007/s00222-026-01465-x |
| affine actions on nilpotent groups of dimension at most `6` | Burde, Dekimpe, Deschamps (at most `5`); Dekimpe, Petrosyan (`6`) | statement and proof | https://arxiv.org/abs/math/0409476; https://arxiv.org/abs/1007.2749, Theorem 3.6 |

So the statement of case 1 is not new. What this page adds is a written proof for `m = 4` and `m = 5` in the general form, for all homogeneous spaces `X`. Searched on 2026-12-16: this graph, arXiv, web, Zenodo, citation lists.

**Why five.** After division by the solvable radical, a counterexample is a group `Λ` of cohomological dimension `m = dim X_1` that is discrete in a semisimple group `L`, and `L` acts faithfully on `R^m` in such a way that every element has the eigenvalue `1`. So `m <= dim L/K`. For `m <= 5` this leaves only five pairs: `SL_3` on `3+1` and `3+1+1`, `SL_4` and `Sp_4` on `4+1`, and `SO(3,2)` on `5`. They are excluded by known ideas: the theorem of Abels, Margulis and Soifer for `SO(3,2)` (by Tomanov's account first proved by Margulis in a preprint of 1991), the rigidity of lattices for `3+1+1`, and, for the three cases `3+1` and `4+1`, a fixed point argument or the dynamics of an element and a conjugate of its inverse. Dimension `6` is treated in [[crystallographic-quotients-of-dimension-six]].
