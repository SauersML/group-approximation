---
rg: 2
id: random-3-sat-threshold-is-computable-citation
kind: route
title: "Citation of OpenAI, Computing the Random 3-SAT Threshold, the main theorem"
target: random-3-sat-threshold-is-computable
requires: []
---

**By citation.** OpenAI, [*Computing the Random 3-SAT Threshold*](https://github.com/openai/math/tree/main/preprints/Computing-the-Random-3-SAT-Threshold-September-27-2026), 27 September 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Computing-the-Random-3-SAT-Threshold-September-27-2026/article.pdf

**Statement used.** The main theorem of the first paper; the main theorems of the two others are linked on the claim page.

**Status of the source (checked 2026-12-16).** Three preprints, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for any of them. A Lean proof in the repository (`lean/docs/235.md`) covers the theorem on the threshold, the variance for `k >= 4`, and for `k = 3` the lower bound and an upper bound of order `n log n`. The upper bound of order `n` for `k = 3` is not covered. We did not run it.

**What we checked.** The theorems and the parts of the introductions on history and consequences, in the LaTeX source. The proofs were not read here.

**Credit, as the paper gives it.** That the threshold exists is due to G. Carenini, to whom the papers give the priority; Carenini also has the upper bound `n^(1 + 2/k)`, up to a constant, for the variance. E. Friedgut, with an appendix by Bourgain, proved a sharp transition whose place might depend on `n`; J. Ding, A. Sly and N. Sun found the threshold for all large `k`. The lower bound for the variance follows from a theorem of D. B. Wilson (2002). M. Mezard and R. Zecchina predicted a value, later computed as about 4.267, for `k = 3`.
