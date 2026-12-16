---
rg: 2
id: local-smoothing-conjecture-holds
kind: claim
title: Sogge's local smoothing conjecture holds in every dimension, and with it the Kakeya conjecture and the interior of the restriction range (OpenAI)
---

**ESTABLISHED (literature import)** by `local-smoothing-conjecture-holds-citation`. The result is OpenAI's, not ours.

Let `n >= 2`, `2 <= p < infinity`, `eps > 0`, and `s = max(0, (n-1)/2 - n/p)`. For the half-wave operator `U(t) = exp(-i t sqrt(-Laplace))` on `R^n`

    || U(t) f || in L^p(R^n x [1,2])  <=  C || (1 - Laplace)^((s+eps)/2) f || in L^p(R^n),   with C depending on n, p, eps.

The paper deduces the Bochner--Riesz conjecture, the Fourier restriction estimates for the sphere in the interior of the conjectured range, and the Kakeya maximal conjecture. In particular every set in `R^n`
that contains a unit segment in every direction has Hausdorff dimension `n`.

**What it gives us.**

- One reference for Sogge's local smoothing conjecture in `R^n`, the Bochner--Riesz conjecture and the Kakeya maximal conjecture, which can be struck from old lists, and for the restriction conjecture
  except on the boundary of its range.
- For groups we see no direct use yet. Over finite fields the Kakeya statement is a theorem of Z. Dvir (2009). Other groups in place of `R^n` are not treated in the paper.

**What it does not say.** The boundary of the restriction range is not claimed, and nothing is said on Kakeya-type sets in other groups.

Source: OpenAI, *Local smoothing for the Euclidean wave equation*, 25 October 2026, https://github.com/openai/math/tree/main/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026
