---
rg: 2
id: matrix-multiplication-exponent-is-nine-fourths
kind: claim
title: The exponent of square matrix multiplication is 9/4 over every field (OpenAI)
---

**ESTABLISHED (literature import)** by `matrix-multiplication-exponent-is-nine-fourths-citation`. The result is OpenAI's, not ours.

Over every field `F` the infimum of the numbers `t` such that two `n x n` matrices can be multiplied with `O(n^t)` arithmetic operations is `9/4`.
The lower bound holds for each size: every formal arithmetic circuit over `F` that multiplies two `n x n` matrices, `n >= 2`, has at least
`n^(9/4)/2` multiplication or division gates, not counting multiplication by constants.

**What it gives us.**

- Exact cost of linear algebra: for arithmetic circuits the inverse and the determinant have the same exponent `9/4` (Strassen; Baur and Strassen). Rank and the solution of one linear system can be
  computed with every exponent above `9/4`. For one linear system it is an open question whether that much is needed, and for rank we know no such lower bound.
- The conjecture that the exponent is `2` is false. Estimates that assume it have to be redone.
- In practice nothing changes: the algorithms with small exponent are not usable for sizes that occur.

**What it does not say.** The lower bound is for formal arithmetic circuits. It does not bound algorithms that use the bits of the entries, for example over a finite field.

Source: OpenAI, *The matrix multiplication exponent is nine fourths*, 24 November 2026, https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026
