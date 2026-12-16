---
rg: 2
id: graph-property-thresholds-have-log-square-width-citation
kind: route
title: "Citation of OpenAI, A Sharp Threshold Bound for Monotone Graph Properties, both theorems of the introduction"
target: graph-property-thresholds-have-log-square-width
requires: []
---

**By citation.** OpenAI, [*A Sharp Threshold Bound for Monotone Graph Properties*](https://github.com/openai/math/tree/main/preprints/A-Sharp-Threshold-Bound-for-Monotone-Graph-Properties-September-25-2026), 25 September 2026, both theorems of the introduction.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Sharp-Threshold-Bound-for-Monotone-Graph-Properties-September-25-2026/paper.pdf

**Statement used.** Both theorems, and for hypergraphs the main theorem of the second paper with its corollary on thresholds.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof is in the repository for the bound on the width for graphs, with the constant `2^19` (`lean/docs/186.md`). Hypergraphs and the bound for general `f` are not covered. We did not run it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** E. Friedgut and G. Kalai (1996) proved the width `O(1/log n)` and conjectured both exponents. J. Bourgain and Kalai (1997) had the width `C (log n)^(-2+eta)` for graphs, for every `eta > 0`, and for hypergraphs an estimate at `p = 1/2` that is as close to the conjectured one. Kelman, Kindler, Lifshitz, Minzer and Safra had the estimate for graphs at `p = 1/2` up to a factor `(log log n)^2`.
