---
rg: 2
id: herzog-schoenheim-solvable-quotient-criterion
kind: claim
title: If the maximal indices of a normal subgroup with solvable quotient are sparse, distinct-index coset partitions come from the quotient
---
A **distinct-index partition** of a finite group is a partition into at least two left cosets of subgroups with pairwise different indices. The conjecture [[herzog-schoenheim-conjecture]] says that there are none.

For a finite group `N` let `δ(N)` be the density of the set of integers that are divisible by the index of some proper subgroup of `N` (equivalently, of some maximal subgroup), with `δ(1) = 0`. For a finite group `G` let `Π(G)` be the product of `p/(p-1)` over the primes `p` dividing `|G|`.

**Statement.** Let `G` be a finite group and `N` a normal subgroup with `G/N` solvable and

`Π(G) · δ(N) <= 1`.

Then every subgroup that occurs in a distinct-index partition of `G` contains `N`. Hence `G` satisfies the Herzog–Schönheim conjecture if `G/N` does.

**Remarks.** The number of subgroup indices of `G/N` plays no role, only the primes. In this the criterion differs from that of Owens and Hart, https://arxiv.org/abs/2612.23369 (14 December 2026), Theorems 3.1 and 4.1, where `J(N) - 1` is multiplied by the number of subgroup indices of `G/N`, or by a weighted sum over these indices (which is below `p/(p-1)` when `G/N` is a `p`-group); theirs in turn does not ask `G/N` to be solvable. The case where `N` is a normal Sylow subgroup for the largest prime `p` has `δ(N) = 1/p` and `Π(G) <= ∏_{j=2}^p j/(j-1) = p`; by induction this gives the theorem of Berger, Felzenbaum and Fraenkel on pyramidal groups (groups with a Sylow tower in which the largest prime comes first). The counting is a variant of the one in M. Menon's proof for solvable groups, https://arxiv.org/abs/2611.11002.
