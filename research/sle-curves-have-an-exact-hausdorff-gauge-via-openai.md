---
rg: 2
id: sle-curves-have-an-exact-hausdorff-gauge-via-openai
kind: route
title: "OpenAI: an exact Hausdorff gauge for SLE"
target: sle-curves-have-an-exact-hausdorff-gauge
requires: []
---
**By citation.** OpenAI, [*An explicit exact Hausdorff gauge for SLE*](https://github.com/openai/math/tree/main/preprints/An-explicit-exact-Hausdorff-gauge-for-SLE-September-26-2026), 26 September 2026, Theorem 1.1 and Corollary 1.2. The first paper on this,
OpenAI, [*An exact Hausdorff gauge for SLE*](https://github.com/openai/math/tree/main/preprints/An-exact-Hausdorff-gauge-for-SLE-September-25-2026), 25 September 2026,
has in its Theorem 1.1 a gauge with the same property that is given by integrals and an infimum, not by a closed formula.

- Second paper, of 26 September: "The stopped-law, mass, and covering arguments below do not import a proof result from the companion. The relation between the two exact gauges remains open."
- "The event is for the fixed value of" kappa.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/230.md)): that the measure with the gauge of the theorem is positive. The scope page does not name the finiteness. We did not run it.

**What we checked.** The statements, in the two papers themselves (PDFs at commit `d8a83e9` of openai/math, read on
2026-12-16). The proofs were not read here.
