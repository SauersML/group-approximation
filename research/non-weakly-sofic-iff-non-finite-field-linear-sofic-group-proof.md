---
rg: 2
id: non-weakly-sofic-iff-non-finite-field-linear-sofic-group-proof
kind: route
title: Linear soficity over finite fields gives weak soficity; conversely embed a non-example in a two-generator simple group and apply the finitely generated theorem
target: non-weakly-sofic-iff-non-finite-field-linear-sofic-group
requires: [fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic, countable-group-embeds-in-two-generator-simple-group, simple-group-psl-width-is-finite-field-linear-soficity]
artifacts: [research/artifacts/fg-simple-weak-soficity-finite-field-linear-2026-09-13.md]
---

Section 4 of the artifact, with step 3 corrected. "LSF" means linear sofic over finite fields.

1. **(4) => (1)** is trivial.
2. **(1) => (2).** LSF implies weakly sofic. `GL_n(F_q)` is finite and the normalized rank length is bi-invariant, so
   an LSF embedding is an embedding into a metric ultraproduct of finite groups with invariant lengths (definition
   bullet on `simple-group-psl-width-is-finite-field-linear-soficity`). So a non-weakly-sofic group is not LSF.
3. **(2) => (3).**
   - Let `Gamma` be a countable group that is not LSF. By `countable-group-embeds-in-two-generator-simple-group`
     (Schupp), which holds for every countable group, `Gamma` embeds in a two-generator simple group `S`. LSF passes to
     subgroups, so `S` is not LSF.
4. **(3) => (4).** By `fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic`, a finitely generated simple weakly
   sofic group is LSF. So `S` is not weakly sofic.

**Corrected 2026-12-15.** Until that day step 3 first passed to a finitely generated subgroup by a diagonal argument that did not control the separation
constants. The review filed under this route's name has the verdict "gap" and is about that earlier text. The present text removes the step, as that review
proposes, and is now the same argument as `non-weakly-sofic-iff-lsf-via-schupp`, which has its own review with the verdict "correct".
