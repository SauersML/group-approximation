---
rg: 2
id: exponential-time-hypothesis-is-false-citation
kind: route
title: "Citation of OpenAI, The Exponential Time Hypothesis is False, Theorem 1.1"
target: exponential-time-hypothesis-is-false
requires: []
---

**By citation.** OpenAI, [*The Exponential Time Hypothesis is False*](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026), 25 October 2026, Theorem 1.1.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf

**Statement used.** Theorem 1.1 is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof is in the repository, for exact counting on a deterministic machine, with `(log log n)^2` in place of `log log n` in the exponent (`lean/docs/378.md`). That is still `2^(o(n))`. We did not run it.

**What we checked.** The statement and the introduction, in the LaTeX source. The proof was not read here.

**Context, from the repository (history.md, 26 October 2026), not from the paper.** An independent group led by R. Impagliazzo, R. Paturi and R. Williams "will examine and explain the proof".
