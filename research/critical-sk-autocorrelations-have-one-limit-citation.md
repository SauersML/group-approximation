---
rg: 2
id: critical-sk-autocorrelations-have-one-limit-citation
kind: route
title: "Citation of OpenAI, Functional universality of critical SK autocorrelations, the theorem on functional universality"
target: critical-sk-autocorrelations-have-one-limit
requires: []
---

**By citation.** OpenAI, [*Functional universality of critical SK autocorrelations*](https://github.com/openai/math/tree/main/preprints/Functional-universality-of-critical-SK-autocorrelations-October-5-2026), 5 October 2026, the theorem on functional universality.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Functional-universality-of-critical-SK-autocorrelations-October-5-2026/critical-sk-autocorrelations.pdf

**Statement used.** The theorem on functional universality in the first paper; the main theorem of the second, which is linked on the claim page.

**Status of the source (checked 2026-12-16).** Two preprints, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for any of them. The Lean proofs of this family (`lean/docs/227.md`) cover other theorems on the same dynamics, among them bounds for the mixing time at this temperature, between `n^(2/3 - e)` and `exp(e n)` for every `e > 0`. The limits of this page are not covered.

**What we checked.** The theorems and the parts of the introductions on history, in the LaTeX source. The proofs were not read here.

**Credit, as the paper gives it.** The model is due to D. Sherrington and S. Kirkpatrick (1975). A. Billoire and I. A. Campbell (2011) tested the form `n^(-1/3) F(t/n^(2/3))` numerically. H. Du and B. Huang (2026) described the law of the overlap at this temperature, which the paper's description of the limit follows. The Gaussian estimates come from OpenAI's *Critical slowing down in the Sherrington-Kirkpatrick model* (24 September 2026) and *Critical mixing in the Sherrington-Kirkpatrick model* (25 September 2026); the second paper uses these, the first paper and OpenAI's *A spectral gap throughout the high-temperature Sherrington-Kirkpatrick phase* (24 September 2026).
