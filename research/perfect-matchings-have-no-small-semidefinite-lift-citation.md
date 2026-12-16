---
rg: 2
id: perfect-matchings-have-no-small-semidefinite-lift-citation
kind: route
title: "Citation of OpenAI, Exponential PSD rank of positively shifted matching matrices, the main theorem and its corollary"
target: perfect-matchings-have-no-small-semidefinite-lift
requires: []
---

**By citation.** OpenAI, [*Exponential PSD rank of positively shifted matching matrices*](https://github.com/openai/math/tree/main/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026), 5 October 2026, the main theorem and its corollary.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/shifted-matching-psd.pdf

**Statement used.** The theorem and the corollary are the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The Lean file of this family (`lean/docs/126.md`) proves weaker bounds: for every fixed `C` the rank and the size of every exact lift are larger than `n^C` for all large even `n`. The exponential bound is not covered. We did not run it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** For linear programs the exponential bound is due to T. Rothvoss, for the shifted matrix with nonnegative factors to G. Braun and S. Pokutta. For semidefinite programs with symmetry it was known (Braun and others). J. Lee, P. Raghavendra and D. Steurer developed the general method.
