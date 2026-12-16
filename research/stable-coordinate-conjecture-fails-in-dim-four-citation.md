---
rg: 2
id: stable-coordinate-conjecture-fails-in-dim-four-citation
kind: route
title: "Citation of OpenAI, A stable coordinate that is not a coordinate in four variables, main theorem and corollary of the introduction"
target: stable-coordinate-conjecture-fails-in-dim-four
requires: []
---

**By citation.** OpenAI, [*A stable coordinate that is not a coordinate in four variables*](https://github.com/openai/math/tree/main/preprints/A-stable-coordinate-that-is-not-a-coordinate-in-four-variables-October-5-2026), 5 October 2026, main theorem and corollary of the introduction.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-stable-coordinate-that-is-not-a-coordinate-in-four-variables-October-5-2026/stable-coordinate-four-variables.pdf

**Statement used.** The target is the main theorem with its corollary.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. According to their page `lean/docs/049.md` the Lean files cover this theorem with the statement on the fibres. They also give, for every `n >= 4`, a polynomial in `n` variables that is not a coordinate although the quotient by it is a polynomial ring in `n - 1` variables; these are counterexamples to the Abhyankar--Sathaye conjecture, and that page does not call them stable coordinates. We did not run them.

**What we checked.** The statement and the introduction, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The proof adapts the method of an earlier OpenAI paper on affine-space cancellation and the filtrations of Kaliman and Makar-Limanov.
