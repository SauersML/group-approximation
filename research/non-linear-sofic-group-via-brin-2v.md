---
rg: 2
id: non-linear-sofic-group-via-brin-2v
kind: route
title: "The elementary group over the group ring of Brin's group 2V is not linear sofic over C"
target: non-linear-sofic-group
requires: [el-over-2v-group-ring-not-char-zero-linear-sofic]
---

`EL_m(F_q[2V])`, `q = 2^20`, `m` large, is countable, and it is not `C`-linear sofic by the required claim. That is the statement of `non-linear-sofic-group` with `F = C`.

**Independence.** This route does not use the internality theorem for commutants of Kazhdan groups. Like every complete route given here over `C`, it uses `char-two-elementary-rank-models-give-unitary-models`.

**Credit.** The step from rank to unitary models, and the use of the group ring of a nonhyperlinear perfect group, are from *A group which is not linearly sofic*, GPT-6.3 Astra with Gabor Elek, https://github.com/GaborElek/non-linearly-sofic, 14 December 2026.
