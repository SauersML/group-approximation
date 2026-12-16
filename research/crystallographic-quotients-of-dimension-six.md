---
rg: 2
id: crystallographic-quotients-of-dimension-six
kind: claim
title: Proper cocompact algebraic actions whose nonsolvable part has dimension at most six are virtually polycyclic
---
**Statement.** Let `G` be a real algebraic group, `H` an algebraic subgroup that contains a maximal reductive subgroup of `G`, and `Γ` a subgroup of `G` that acts properly discontinuously and with compact quotient on `X = G/H`. Suppose that `Γ` has a virtually solvable normal subgroup of Hirsch length at least `dim X - 6`. Then `Γ` is virtually polycyclic.

In particular `Γ` is virtually polycyclic if `dim X <= 6`. For affine actions see [[auslander-conjecture-solvable-part-misses-six]].

**Known or announced before.** The table in [[crystallographic-quotients-of-dimension-at-most-five]] lists what is in print for `dim X <= 5`. For `dim X = 6` the known cases are affine actions on `R^6` (Abels, Margulis and Soifer, https://arxiv.org/abs/2011.12788), affine actions on nilpotent groups of dimension `6` (Dekimpe and Petrosyan, https://arxiv.org/abs/1007.2749, Theorem 3.6), and groups `G` whose simple factors have real rank at most `1` (Dekimpe and Petrosyan, Theorem 3.1 there, and Tomanov, https://arxiv.org/abs/1507.08179, Theorem 1.2). For general `X` of dimension `6` we found no earlier statement (searches on 2026-12-16: this graph, arXiv, web, Zenodo, citation lists).

**Why six.** The semisimple groups that fit are `SL_5` on `5+1`, `SO(3,2)` on `5+1`, `SL_4` and `Sp_4` on `4+1+1`, `SL_3 × SL_2` on `3+2+1`, and `SL_3 × SO(2,1)` on `3+3`. The proof uses the theorem of Margulis on lattices for `SO(3,2)` and `Sp_4`, and three dynamical lemmas for the rest: [[opposite-translations-exclude-proper-actions]], [[two-neutral-directions-exclude-proper-actions]] and [[proper-actions-have-discrete-lorentz-part]]. The theorem of Abels, Margulis and Soifer for `n = 6` is not used, so the proof contains another proof of it. It does use their earlier theorem on `SO(3,2)` acting on `R^5`, through [[crystallographic-quotients-of-dimension-at-most-five]]. In dimension `7` the groups `SO(4,3)` and `G_2` on `R^7` appear, which are open also for affine actions.
