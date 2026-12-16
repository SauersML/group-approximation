---
rg: 2
id: higman-groups-on-five-or-more-generators-are-sofic
kind: claim
title: Higman's groups on five or more generators, and all their Baumslag--Solitar generalizations, are sofic
distinct_from:
  higman-group-is-sofic: that is the four-generator group, the only one of Higman's cyclic groups this leaves undecided.
  triangular-conjugate-bs-chains-are-sofic: those are chains whose conjugators come from later generators, with no closed cycle; here the relations close up in a cycle.
---
**Theorem.** Let `k >= 5`, and for `i` in `Z/k` let `m_i`, `n_i` be nonzero integers. Then the group

`Hig = < a_1, ..., a_k | a_i a_(i+1)^(m_i) a_i^(-1) = a_(i+1)^(n_i), i in Z/k >`

is sofic. In particular:

* Higman's group `H_k = < a_1, ..., a_k | a_i^(-1) a_(i+1) a_i = a_(i+1)^2, i in Z/k >` is sofic for every `k >= 5`;
* so is the cyclic amalgam `Hbar_k(BS(1,m))` of Kassabov, Kuperberg and Riley for every `k >= 5` and `m` nonzero.

**Where this leaves the cyclic family with base two.** `H_1`, `H_2` and `H_3` are trivial (Higman). `H_k` is sofic for
`k >= 5`. So `H_4`, Higman's four-generator group, is the only member whose soficity is open
(`higman-group-is-sofic`). Like `H_4`, the groups `H_k` with `k >= 5` are infinite and have no nontrivial finite
quotient, so having no finite quotients is no obstruction here.

**Sources for context.** Kassabov--Kuperberg--Riley, arXiv:1712.07191 (2017), say that soficity of `Hbar_k(BS(1,m))` was
unknown for `m >= 2` and every `k >= 4`. Horbez and Huang, arXiv:2206.00884, study the groups `Hig` with `|m_i|` different from `|n_i|`
and record that Higman's groups have been considered as candidates for nonsofic groups. On 2026-12-15 we
found no earlier proof of the theorem and no later result on `H_4`; Fisher, Gardam and Sánchez-Peralta, arXiv:2611.34571
(November 2026), still say that as far as they know the soficity of `H_4` is open.
