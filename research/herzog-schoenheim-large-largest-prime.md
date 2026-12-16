---
rg: 2
id: herzog-schoenheim-large-largest-prime
kind: claim
title: The Herzog-Schönheim conjecture holds when the largest prime p of |G| is large and divides every nonabelian composition factor
---
**Statement.** There is an absolute constant `p_0` such that the following holds. Let `G` be a finite group, and let the largest prime divisor `p` of `|G|` satisfy `p >= p_0`. Suppose that every nonabelian composition factor of `G` has order divisible by `p`. Then in every partition of `G` into at least two cosets of subgroups, two of the subgroups have the same index.

There is no condition on the number, the isomorphism types or the arrangement of the composition factors. The class contains the direct products of simple groups with the same largest prime `p >= p_0`, for example `A_p^k × L_2(p)^m`, and all solvable groups with `p >= p_0`. No value of `p_0` is computed.

**Dependence.** The classification of finite simple groups; the bounds on maximal subgroups in Garonzi and Margolis, https://arxiv.org/abs/2509.25118, and Häsä (cited there); the prime gap theorem of Baker, Harman and Pintz; and, for a solvable quotient, [[herzog-schoenheim-finite-solvable-groups]], which is a preprint.

**Limits.** For small `p` the inequality behind the proof is false. For `p = 7` the simple groups `L_2(7)`, `L_2(8)`, `A_10` already bring the indices `8, 9, 10`, and the multiples of `7, 8, 9, 10` have density `41/105`, while the bound needed is `8/35`. If there are nonabelian composition factors of order prime to `p`, the union bound used in the quotient fails; see the attempts in [[herzog-schoenheim-conjecture]].

Searches on the web and arXiv on 2026-12-16 found no earlier result of this kind.
