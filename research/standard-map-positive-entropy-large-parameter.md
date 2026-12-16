---
rg: 2
id: standard-map-positive-entropy-large-parameter
kind: claim
title: The standard map of the torus has positive entropy with respect to area for every sufficiently large parameter (OpenAI)
---

**ESTABLISHED (literature import)** by `standard-map-positive-entropy-large-parameter-citation`. The result is OpenAI's, not ours.

Let `m` be the normalized Lebesgue area on the torus `R^2/Z^2`. For real `k` the *standard map* is the area-preserving map

`f_k(x, y) = (x + y + k sin(2 pi x), y + k sin(2 pi x))` modulo `Z^2`.

**Theorem.** There is `k_0 > 0` such that the entropy of `f_k` with respect to `m` is positive for every `k >= k_0`. Equivalently, for every such `k` the largest Lyapunov exponent of `f_k` is positive on a set of
positive area.

A corollary in the paper: for every such `k` there is an invariant set `E` of positive area on which `f_k` is ergodic, with one positive and one negative exponent almost everywhere. `E` is, up to null sets, a disjoint union of finitely
many pieces of equal area that `f_k` permutes cyclically, and if there are `N` pieces, then `f_k^N` is Bernoulli on each of them.

**What it gives us.**

- Sinai's conjecture asks for a set of parameters of positive measure. The theorem gives all parameters from some point on.
- The entropy is taken for area and for the exact sine map. The introduction contrasts this with earlier results on topological entropy, on invariant sets of full Hausdorff dimension, and on perturbed or noisy maps.
- No page of ours uses it so far.

**What it does not say.** The theorem gives no value of `k_0` and says nothing about small parameters. The introduction says that ergodicity, positive exponents almost everywhere and a uniform lower bound for the entropy are not claimed.

Source: OpenAI, *Positive Metric Entropy for the Standard Map at Large Parameters*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Positive-Metric-Entropy-for-the-Standard-Map-at-Large-Parameters-September-23-2026
