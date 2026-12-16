---
rg: 2
id: op-growth-gap-conjecture
kind: claim
root: true
title: A finitely generated group whose growth is strictly slower than exp of the square root of n is virtually nilpotent
---

**OPEN, not continued.** This is Grigorchuk's gap conjecture. With `e^{n^β}` in place of `e^{√n}` it is called `C(β)`. It is not known for all groups for any `β > 0`.

Source: R. Grigorchuk, *On the reduction of Gap Conjecture to certain classes of groups and around*, arXiv:2611.16279v1 (12 Nov 2026), Conjecture 1. Status checked on 2026-12-16.

## What is known

- Residually nilpotent groups: true (residually-nilpotent-groups-below-exp-sqrt-growth-are-polynomial).
- Residually soluble groups: `C(β)` for every `β < 1/4` (arXiv:2511.07018).
- Groups acting faithfully on a rooted tree of bounded degree: `C(β)` for some `β > 0` that depends on the degree. Residually finite groups: `C(β)` for some `β > 0`, if Babai's conjecture on diameters of finite simple groups is true (Eberhard, Maini, Sabatini and Tracey, arXiv:2604.15303, Corollary 1.11 and Theorem 1.10).
- All groups: growth at most `n^{(log log n)^c}` for a small `c > 0` implies virtually nilpotent (Shalom and Tao).
- Reduction: `C(β)` holds for all groups if it holds for just-infinite groups and for the groups called (GAPSY) in arXiv:2611.16279 (Corollary 3.6 there). The same paper says that an earlier and stronger reduction, Theorem 7.5 of arXiv:1202.6044, has a gap.
- Cancellative semigroups: a gap `C(β)` for groups gives a gap at `β/(1+β)` for semigroups, by op-monoid-growth-bounds-growth-of-quotient-group.

## Attempts

1. **Removing the (GAPSY) groups from the reduction** (2026-12-16; a sketch, not refereed).
   - *What was tried.* Let `G` be finitely generated, not virtually nilpotent, of growth strictly below `e^{√n}`, and suppose that no finitely generated subgroup of `G` has a just-infinite quotient that is not virtually abelian. Then the virtually nilpotent quotients of `G` have unbounded Hirsch length: a kernel `N` with a quotient of largest Hirsch length would be finitely generated and infinite, it would have a virtually abelian just-infinite quotient, and this gives a virtually nilpotent quotient of `G` of larger Hirsch length. If the irreducible crystallographic quotients of `G` had bounded dimension, then one subgroup of finite index would act trivially on all of them. This subgroup would have torsion-free nilpotent quotients of unbounded Hirsch length, against the theorem for residually nilpotent groups. So `G` maps onto irreducible crystallographic groups `E` of arbitrarily large dimension `D`.
   - *The count.* If `E` has a nonzero translation `t` of word length `m`, then `D` conjugates `g_stg_s^{-1}` with `|g_s| < s` are linearly independent, because the span of the conjugates by the ball of radius `j` grows with `j` until it is everything. Their partial products are `2^D` different elements of length at most `D(D+m)`. So growth at most `e^{n^β}` with `β < 1/2` forces `m ≥ cD^{1/β−1}`.
   - *Where it breaks.* Nothing excludes irreducible crystallographic quotients in which every nonzero translation is longer than every fixed power of `D`. A translation of length at most `2 diam(P) + 1` always exists, where `P` is the point group, so this is a question on diameters. It is polynomial in `D` if the diameters of the simple composition factors of `P` are, which is Babai's conjecture for alternating and classical groups of large rank. So this route meets the same obstacle as arXiv:2604.15303.
   - *What would revive it.* Only one short nonzero translation is needed, not a bound for the diameter. It would be enough to show, for a finitely generated irreducible crystallographic group of dimension `D` with point group involving large alternating groups, that two different words of length polynomial in `D` agree in `P` and differ in `E`, or that `P` itself has `e^{D^c}` elements of length polynomial in `D`.
