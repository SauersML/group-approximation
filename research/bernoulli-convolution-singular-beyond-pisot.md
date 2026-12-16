---
rg: 2
id: bernoulli-convolution-singular-beyond-pisot
kind: claim
title: The Bernoulli convolution with ratio 1/beta is singular for every Salem number beta of degree four in (1,2) (OpenAI)
---

**ESTABLISHED (literature import)** by `bernoulli-convolution-singular-beyond-pisot-citation`. The result is OpenAI's, not ours.

For `0 < lambda < 1` let `nu_lambda` be the law of the random series `sum of (+-1) lambda^n` with independent fair signs.

1. If `beta` in `(1,2)` is a Salem number of degree four, then `nu_(1/beta)` is singular with respect to Lebesgue measure.
2. It is also singular at the reciprocal of one specified root of an explicit polynomial of degree 31, a root that is neither Pisot nor Salem.

The paper also proves a criterion for every `lambda` in `(1/2,1)` (below `1/2` the measure is always singular): `nu_lambda` is singular exactly when `lambda` has one-sided approximations, at a fixed geometric
rate, by members of explicitly defined finite sets of algebraic units.

**What it gives us.**

- `nu_lambda` is the stationary measure of the random walk `x -> lambda x + 1`, `x -> lambda x - 1` on the line, so this is about random walks on finitely
  generated groups of affine maps. Being singular is not a matter of Pisot numbers alone.
- A lesson on tests: by Salem, the Fourier transform of `nu_(1/beta)` tends to zero whenever `beta` is not Pisot. So a measure on the line can pass this
  test for smoothness and be singular.

**What it does not say.** The criterion is not an algorithm for a given `lambda`; the abstract says so. It does not say which Salem numbers of higher degree give singular measures.

Source: OpenAI, *Arithmetic classification and non-Pisot singularity for Bernoulli convolutions*, 3 October 2026, https://github.com/openai/math/tree/main/preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026
