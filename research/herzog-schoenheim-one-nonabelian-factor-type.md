---
rg: 2
id: herzog-schoenheim-one-nonabelian-factor-type
kind: claim
title: The Herzog-Schönheim conjecture holds for solvable extensions of groups built from one simple group S, on the primes of Aut S
---
**Statement.** Let `S` be a nonabelian finite simple group, not isomorphic to `A_5`. Let `G` be a finite group with a normal subgroup `N` such that all composition factors of `N` are isomorphic to `S`, the quotient `G/N` is solvable, and every prime divisor of `|G|` divides `|Aut S|`. Then in every partition of `G` into at least two cosets of subgroups, two of the subgroups have the same index.

**Examples.** All groups `Aut(S) ≀ K` and `S × K` with `K` solvable and `|K|` divisible only by primes dividing `|Aut S|`; all groups between `S^k` and `Aut(S^k)` with solvable image in `Sym(k)`, when `|Aut S|` is divisible by all primes up to `k`. (`Out(S)` is solvable by the classification of finite simple groups.) There is no bound on the degree of `K` in the first family, on the order of `K`, or on the number of its subgroup indices.

**Dependence.** The input [[simple-groups-maximal-index-density]] uses the classification of finite simple groups. The proof also uses the theorem for solvable groups [[herzog-schoenheim-finite-solvable-groups]], a preprint, for the quotient `G/N`. If `G/N` is supersolvable, the refereed theorem of Berger, Felzenbaum and Fraenkel suffices.

**What was known (checked 2026-12-16).** Almost simple groups, and extensions of one simple group by a group of prime-power order: Owens and Hart, https://arxiv.org/abs/2612.23369 (14 December 2026), by a different criterion. The case `S = A_5` is left out because the criterion used here gives `5/4` instead of a number `<= 1`; groups all of whose composition factors are `A_5` are covered by [[herzog-schoenheim-isomorphic-composition-factors]].
