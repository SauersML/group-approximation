---
rg: 2
id: triangular-hilbert-transform-is-bounded-on-l3-citation
kind: route
title: "Citation of OpenAI, Annular variation of the triangular Hilbert transform at the symmetric point, the theorem on annular variation and its consequences"
target: triangular-hilbert-transform-is-bounded-on-l3
requires: []
---

**By citation.** OpenAI, [*Annular variation of the triangular Hilbert transform at the symmetric point*](https://github.com/openai/math/tree/main/preprints/Annular-variation-of-the-triangular-Hilbert-transform-at-the-symmetric-point-October-5-2026), 5 October 2026, the theorem on annular variation and its consequences.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Annular-variation-of-the-triangular-Hilbert-transform-at-the-symmetric-point-October-5-2026/annular-variation.pdf

**Statement used.** The theorem on annular variation, and the consequences that the introduction names.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof in the repository (`lean/docs/082.md`) covers the bound for the supremum over all truncations, which OpenAI had first in *The maximal triangular Hilbert transform at the symmetric point* (24 September 2026). The variation for `r > 2` is not covered, and the note does not mention the convergence or the trilinear form. We did not run it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The bound for the trilinear form is a problem of C. Thiele in a problem collection of L. Grafakos and others (2017). C. Demeter and Thiele met the operator in their work on two commuting transformations. V. Kovac, Thiele and P. Zorin-Kranich had bounds for a model with one structured function. For truncations P. Durcik, Kovac and Thiele had bounds that grow with the quotient `t/s`, after earlier ones of Zorin-Kranich.
