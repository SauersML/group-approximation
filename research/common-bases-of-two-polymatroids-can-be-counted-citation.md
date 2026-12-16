---
rg: 2
id: common-bases-of-two-polymatroids-can-be-counted-citation
kind: route
title: "Citation of OpenAI, An FPRAS for Common Integer Polymatroid Bases with Binary Capacities, the main theorem"
target: common-bases-of-two-polymatroids-can-be-counted
requires: []
---

**By citation.** OpenAI, [*An FPRAS for Common Integer Polymatroid Bases with Binary Capacities*](https://github.com/openai/math/tree/main/preprints/An-FPRAS-for-Common-Integer-Polymatroid-Bases-with-Binary-Capacities-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-FPRAS-for-Common-Integer-Polymatroid-Bases-with-Binary-Capacities-October-5-2026/polymatroid-fpras.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The Lean proof of this family (`lean/docs/114.md`) covers the common bases of two matroids of equal rank, the theorem of an earlier paper of OpenAI. Integer polymatroids are not covered.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** For the bases of one matroid N. Anari, K. Liu, S. Oveis Gharan and C. Vinzant had such an algorithm. For common bases of two matroids of rank `R` Anari, Oveis Gharan and Vinzant had one whose time contains a factor `2^(O(R))`. M. Dyer, R. Kannan and J. Mount, and M. Cryan and Dyer treated tables with given row and column sums under further conditions.
