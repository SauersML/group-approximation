---
rg: 2
id: disordered-ising-correlations-fluctuate-citation
kind: route
title: "Citation of OpenAI, Logarithmic Relative Fluctuations in the Weakly Disordered Planar Ising Model, the main theorem"
target: disordered-ising-correlations-fluctuate
requires: []
---

**By citation.** OpenAI, [*Logarithmic Relative Fluctuations in the Weakly Disordered Planar Ising Model*](https://github.com/openai/math/tree/main/preprints/Logarithmic-Relative-Fluctuations-in-the-Weakly-Disordered-Planar-Ising-Model-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Logarithmic-Relative-Fluctuations-in-the-Weakly-Disordered-Planar-Ising-Model-October-5-2026/critical-relative-second-moment-weak-random-bond-ising.pdf

**Statement used.** The main theorem, with its assumption, is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The Lean proof of this family (`lean/docs/218.md`) covers another result: it compares conditional Ising probabilities on finite graphs for two mixtures of boundary conditions. The theorem of this page is not covered.

**What we checked.** The theorem and the parts of the introduction on history, in the LaTeX source. The proof was not read here. For the assumption we read the beginning of the section on the reference measure.

**Credit, as the paper gives it.** The exponent was predicted: R. Shankar (1987) predicted the factor `(log r)^(1/4)` in the second moment, and A. W. W. Ludwig (1990) studied logarithmic corrections to the moments. Vik. S. Dotsenko and Vl. S. Dotsenko (1983) predicted a double logarithm in the specific heat, and B. N. Shalaev (1984) that the leading critical exponents do not change. L. Chayes and K. Shtengel (1999) proved that at the self-dual point the magnetization is zero and that mean correlations have algebraic lower bounds.
