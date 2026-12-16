---
rg: 2
id: eight-regions-from-three-separations
kind: route
title: Five groups and three direct products realize all combinations
target: sofic-hyperlinear-mf-and-mf-with-traces-have-eight-regions
requires: [finitely-presented-sofic-mf-group-without-traces, finitely-presented-kazhdan-mf-with-traces-nonsofic-group, finitely-presented-sofic-non-mf, fp-surjunctive-mf-nonhyperlinear-group, fc-central-quotients-of-rf-groups-are-mf-with-traces]
---

**The implications.** A permutation matrix has normalized trace equal to its fraction of fixed points, so sofic groups are hyperlinear. The other two implications are proved at the end of the
route of the last requirement.

**Counting.** A group that is not hyperlinear is neither sofic nor MF with traces: two combinations, MF or not. A hyperlinear group that is not MF is not MF with traces: two combinations, sofic or not.
For a hyperlinear MF group the implications say nothing about the other two properties: four combinations. Together eight.

**Closure.** All four classes are closed under subgroups. The hyperlinear groups and the MF groups are closed under direct products of two groups: tensor two models in the first case, and in the second case embed
`G_1 x G_2` in the unitary group of the direct sum of two norm coronas, which embeds in a norm corona. So a direct product of two groups is hyperlinear, or MF, if and only if both factors are. If a factor is not sofic, then
the product is not sofic. If a factor is not MF with traces, then the product is not MF with traces.

**The groups.**

- `Z` is residually finite. The regular representations of its finite quotients show that it is sofic and MF with traces.
- `P` is the group of the first requirement: sofic, hence hyperlinear, MF, not MF with traces.
- `K` is the group of the second requirement: MF with traces, hence hyperlinear and MF, and not sofic.
- `E` is the group of the third requirement: sofic, hence hyperlinear, and not MF, hence not MF with traces.
- `D` is the group `D_6` of the fourth requirement: MF and not hyperlinear, hence neither sofic nor MF with traces.
- `K x P` is hyperlinear and MF. It contains `K`, so it is not sofic. It contains `P`, so it is not MF with traces.
- `K x E` is hyperlinear. It contains `K`, so it is not sofic. It contains `E`, so it is not MF.
- `D x E` contains `D`, so it is not hyperlinear, and `E`, so it is not MF.

`P`, `K`, `E` and `D` are finitely presented by the requirements, and a direct product of two finitely presented groups is finitely presented.
