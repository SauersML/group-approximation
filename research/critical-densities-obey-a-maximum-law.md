---
rg: 2
id: critical-densities-obey-a-maximum-law
kind: claim
title: "The critical density of an intersection, or of a commutator, of two normal subgroups in a random group is the larger of the two"
distinct_from:
  words-that-normally-generate-random-groups: "that bounds, and sometimes computes, the critical density of one normal subgroup by its growth; this says how critical densities of different normal subgroups are related"
---

**Setting.** `F` is the free group on `M >= 2` generators and `Q_d` its quotient by `(2M-1)^(dl)` independent random reduced words of length `l`, where `l → ∞` through the odd numbers. For a normal subgroup `N` of `F` let the *critical density* `c*(N)` be the infimum of all `d > 0` such that `N` maps onto `Q_d` with probability tending to `1`. More relators keep `N` onto, so this
holds for every `d > c*(N)`. One has `c*(F) = 0`, `c*(1) = 1/2` (Gromov), and `c*(N)` can only become smaller when `N` becomes larger.

**Theorem (maximum law).** For all normal subgroups `N_1, N_2` of `F`:

```text
c*( N_1 ∩ N_2 )  =  c*( [N_1, N_2] )  =  max( c*(N_1), c*(N_2) ) .
```

**In terms of quotients.** At every density `d > 0`, with probability tending to `1`, the relations of the random group kill the image of `F` in `F/N_1 × F/N_2` exactly when they kill both factors. And for any `N`, the groups `F/N` and `F/[N,N]` die at the same density. So every finite term of the derived series and of the lower central series of `N` has the same critical density as `N`.

**Example: Brunnian words.** Let `M >= 3` and let `B` be the group of all words that become trivial when any one of the generators is set equal to `1`. So `B` is the intersection of the normal closures `N_i` of the single generators. All `N_i` have the same critical density `c`, given by the formula in `words-that-normally-generate-random-groups`; for `M = 3` it is
`0.0935`. So `c*(B) = c`: *as soon as each single generator normally generates the random group, the Brunnian words do so together.* The growth formula, `1` minus the growth exponent, gives a strictly larger number for `B`. So it is not exact for `B`.

**Same Cayley graph, different critical density.** Let `Σ` be Rattaggi's group with 10 generators: torsion-free, acting freely and transitively on the vertices of a product of a 12-valent and an 8-valent tree, with a simple subgroup of index 4 (https://arxiv.org/abs/math/0411546). It has the same Cayley graph as `F_6 × F_4`, the product of two free groups. So the two kernels in `F_10` have the
same number of reduced words of every length, and the growth formula gives `0.2170` for both. But `F_6 × F_4` dies under random relations at density `0.1239`, and `Σ` dies at every positive density. *So growth does not determine critical densities, and neither does the geometry of the quotient.* A group with few quotients dies at once, a product of free groups lives longer.
This pair was found by the referee.

**What it says.** For each `d > 0` the normal subgroups `N` with `c*(N) < d` form a filter: closed under finite intersections, and upwards. So they are the open normal subgroups of a group topology on `F`, one for each density, and a basis of neighbourhoods of `1`. If `F/N` has a nontrivial image under the relations at density `d` with probability not tending to `0`, then `N` is not open.

**How hard it is.** The law is three lines once one has the question. We have not found the statement (searched 2026-12-16).
