---
rg: 2
id: herzog-schoenheim-isomorphic-composition-factors
kind: claim
title: The Herzog-Schönheim conjecture holds for every finite group whose composition factors are all isomorphic
artifacts: [research/artifacts/op-rings/simple_density_check.py]
---
**Statement.** Let `G` be a finite group all of whose composition factors are isomorphic to one simple group `S`. Then the sum `J(G)` of `1/m` over the set of all indices `m` of subgroups of `G` is less than `2`. Consequently, in every partition of `G` into at least two cosets of subgroups, two of the subgroups have the same index.

This covers all direct powers `S^k`, and all groups obtained from `S` by repeated extension, for instance iterated wreath products of copies of `S` (with `S` acting as a transitive permutation group), with no bound on `k` or on the number of steps. For `S` of prime order these are the `p`-groups, where the result is old.

**What was known (checked 2026-12-16).** The case `G = S` is the theorem of Garonzi and Margolis, https://arxiv.org/abs/2509.25118. Their Remark 5.1 names direct products of simple groups as a class that their method cannot reach, because `J` is unbounded there. The statement here shows that `J` stays below `2` when the factors are equal. Direct products of *different* simple groups remain open in general; for some of them see [[herzog-schoenheim-large-largest-prime]]. Owens and Hart, https://arxiv.org/abs/2612.23369 (14 December 2026), treat almost simple groups and extensions of one simple group by a group of prime-power order. Searches on the web and arXiv on 2026-12-16 found no earlier result for direct powers.
