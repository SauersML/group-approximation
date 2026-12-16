---
rg: 2
id: o4-lattice-mass-gap-has-exact-asymptotics-citation
kind: route
title: "Citation of OpenAI, Exact mass asymptotics for the two-dimensional O(4) lattice model, the main theorem"
target: o4-lattice-mass-gap-has-exact-asymptotics
requires: []
---

**By citation.** OpenAI, [*Exact mass asymptotics for the two-dimensional O(4) lattice model*](https://github.com/openai/math/tree/main/preprints/Exact-mass-asymptotics-for-the-two-dimensional-O4-lattice-model-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exact-mass-asymptotics-for-the-two-dimensional-O4-lattice-model-October-5-2026/exact-mass-o4.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The Lean proof of this family (`lean/docs/215.md`) covers exponential decay of correlations for `O(n)` models with `n >= 3`; it says itself that the spectral gap of the `O(4)` model is not included.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** P. Hasenfratz, M. Maggiore and F. Niedermayer (1990) derived the exact ratio of the mass to the scale of the renormalization group from the expected integrability of the continuum theory. An earlier paper of OpenAI gives the order `sqrt(b) e^(-pi b)` up to constant factors; the proof uses it, and it was not read here.
