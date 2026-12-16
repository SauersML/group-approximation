---
rg: 2
id: matrix-multiplication-exponent-is-nine-fourths-citation
kind: route
title: "Citation of OpenAI, The matrix multiplication exponent is nine fourths, Theorem 1.1 and its first corollary"
target: matrix-multiplication-exponent-is-nine-fourths
requires: []
---

**By citation.** OpenAI, [*The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), 24 November 2026, Theorem 1.1 and its first corollary.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf

**Statement used.** Theorem 1.1 is the first sentence of the target, the corollary after it the second.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof is in the repository and covers the exponent `9/4` over every field (`lean/docs/379.md`). The lower bound `n^(9/4)/2` for each `n`, the second sentence of the target, is not covered. We did not run it.

**What we checked.** The statement and the introduction, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The upper bound over the complex numbers is an earlier paper of OpenAI, *An Upper Bound of 9/4 for the Matrix Multiplication Exponent*, 2 October 2026. Over every field it is due to Amanov, van den Berg and Zuiddam, following Lu's extension to arbitrary characteristic.
