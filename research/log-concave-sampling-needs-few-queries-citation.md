---
rg: 2
id: log-concave-sampling-needs-few-queries-citation
kind: route
title: "Citation of OpenAI, Subpolynomial query complexity for well-conditioned log-concave sampling, the main theorem"
target: log-concave-sampling-needs-few-queries
requires: []
---

**By citation.** OpenAI, [*Subpolynomial query complexity for well-conditioned log-concave sampling*](https://github.com/openai/math/tree/main/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026), 26 September 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/article.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof in the repository (`lean/docs/139.md`) covers both bounds. We did not run it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** Before, the best exponent of `d` for fixed accuracy was `1/6`, up to logarithmic factors and for the expected number of gradients, in a paper of F. Chen, S. Chewi, J. Lu and M. Zhang (2026). The lower bound follows a method of S. Chewi, J. de Dios Pont, J. Li, C. Lu and S. Narayanan, who already had growth like `log d` at some fixed accuracy.
