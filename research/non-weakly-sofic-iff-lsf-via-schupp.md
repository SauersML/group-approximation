---
rg: 2
id: non-weakly-sofic-iff-lsf-via-schupp
kind: route
title: Embed the whole countable non-example in a two-generator simple group, with no locality step
target: non-weakly-sofic-iff-non-finite-field-linear-sofic-group
requires: [fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic, countable-group-embeds-in-two-generator-simple-group]
---

"LSF" means linear sofic over finite fields: embeddable in a metric ultraproduct of groups `GL_(n_i)(F_(q_i))`, for some sequence of finite fields and sizes, with the lengths
`rank(A - 1)/n_i`. The numbers are those of the target.

**(4) => (1).** Trivial.

**(1) => (2).** `GL_n(F_q)` is a finite group and `rank(A - 1)/n` is an invariant length on it. So an LSF group embeds in a metric ultraproduct of finite groups with invariant lengths, and is
weakly sofic. So a countable group that is not weakly sofic is not LSF.

**(2) => (3).** Let `Gamma` be a countable group that is not LSF. By `countable-group-embeds-in-two-generator-simple-group`, `Gamma` embeds in a two-generator simple group `S`. A subgroup of an
LSF group is LSF, by restriction of the embedding. So `S` is not LSF.

**(3) => (4).** Let `S` be a two-generator simple group that is not LSF. By `fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic`, a finitely generated simple weakly sofic group is LSF. So
`S` is not weakly sofic. QED

**What this repairs (2026-12-15).** The older route `non-weakly-sofic-iff-non-finite-field-linear-sofic-group-proof` first passes to a finitely generated subgroup by a diagonal argument that
does not control the separation constants. As written that step does not follow: the constants can tend to `0` along the chain of subgroups, and the limit map kills every element for which they do. The step is not
needed, because the embedding theorem holds for every countable group. The gap and the repair were found by the referee `ga-cite-exist-ref-7`.
