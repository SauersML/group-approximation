---
rg: 2
id: trace-reconstruction-in-quasipolynomial-time-citation
kind: route
title: "Citation of OpenAI, Uniform quasipolynomial-time trace reconstruction, the main theorem"
target: trace-reconstruction-in-quasipolynomial-time
requires: []
---

**By citation.** OpenAI, [*Uniform quasipolynomial-time trace reconstruction*](https://github.com/openai/math/tree/main/preprints/Uniform-quasipolynomial-time-trace-reconstruction-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Uniform-quasipolynomial-time-trace-reconstruction-October-5-2026/uniform-trace-reconstruction.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The Lean proof of this family (`lean/docs/122.md`) is about lower bounds for the number of traces. The algorithm is not covered.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The question in this form is due to T. Batu, S. Kannan, S. Khanna and A. McGregor (2004). That quasipolynomially many traces are enough for fixed `p` was proved by A. Burudgunte, P. Valiant and H. Wang (2026), on whose method the paper builds; new are the algorithm and its time. Before that the best general bound was `exp(O(n^(1/5) (log n)^5))` traces (Z. Chase).
