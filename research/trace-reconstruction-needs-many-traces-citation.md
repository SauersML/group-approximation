---
rg: 2
id: trace-reconstruction-needs-many-traces-citation
kind: route
title: "Citation of OpenAI, Quantitative lower bounds for trace reconstruction, both theorems of the introduction"
target: trace-reconstruction-needs-many-traces
requires: []
---

**By citation.** OpenAI, [*Quantitative lower bounds for trace reconstruction*](https://github.com/openai/math/tree/main/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026), 24 September 2026, both theorems of the introduction.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf

**Statement used.** Both theorems are the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof is in the repository and covers both theorems (`lean/docs/122.md`). The algorithm is not covered. We did not run it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** V. Levenshtein (2001) studied reconstruction from several outputs of a channel; Batu, Kannan, Khanna and McGregor (2004) the model with independent deletions. The best lower bound before was about `n^(3/2)` (Z. Chase). That `exp((log n)^C)` traces are enough is due to Burudgunte, Valiant and Wang (preprint, 2026).
