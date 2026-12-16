---
rg: 2
id: little-memory-costs-samples-in-regression-citation
kind: route
title: "Citation of OpenAI, Subsphere methods for memory-sample lower bounds in noiseless Gaussian regression, the main theorem and its corollary"
target: little-memory-costs-samples-in-regression
requires: []
---

**By citation.** OpenAI, [*Subsphere methods for memory-sample lower bounds in noiseless Gaussian regression*](https://github.com/openai/math/tree/main/preprints/Subsphere-methods-for-memory-sample-lower-bounds-in-noiseless-Gaussian-regression-September-27-2026), 27 September 2026, the main theorem and its corollary.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Subsphere-methods-for-memory-sample-lower-bounds-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf

**Statement used.** Theorem and corollary are the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof in the repository (`lean/docs/140.md`) covers the bound with some absolute constant in place of `2^(-16)`, and also memory of at most `A d^2` bits for every fixed `A`, with a constant that depends on `A`. We did not run it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** That a small memory can force many samples was shown by R. Raz (2016) for learning parities, after a question of J. Steinhardt, G. Valiant and S. Wager. V. Sharan, A. Sidford and G. Valiant (2019) had a bound of the order `d log r` for the accuracy `d^(-r)` and measurements with a small error, with at most `d^2/4` bits.
