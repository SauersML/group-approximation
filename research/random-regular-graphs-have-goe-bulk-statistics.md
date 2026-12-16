---
rg: 2
id: random-regular-graphs-have-goe-bulk-statistics
kind: claim
title: "For every d >= 3 the eigenvalues of a random d-regular graph near a fixed energy inside the spectrum are spaced like those of a real symmetric Gaussian matrix (OpenAI)"
---

**ESTABLISHED (literature import)** by `random-regular-graphs-have-goe-bulk-statistics-citation`. The result is OpenAI's, not ours.

Fix `d >= 3`. Let `A` be the adjacency matrix of a uniformly random simple `d`-regular graph on `n` labelled vertices, with eigenvalues `lambda_1, ..., lambda_n`, and let `rho_d(t) = d sqrt(4(d-1) - t^2) / (2 pi (d^2 - t^2))` be the Kesten--McKay density on `|t| < 2 sqrt(d-1)`.

**Theorem.** Fix `E` with `|E| < 2 sqrt(d-1)`. As `n` tends to infinity through all sizes for which such graphs exist, the random point set of the numbers `n rho_d(E) (lambda_i - E)` has the same limit in law as the point set of the numbers `(n/pi) mu_i`, where `mu_1, ..., mu_n` are the eigenvalues of a
normalized GOE matrix of size `n`. (GOE: real symmetric, independent centred Gaussian entries on and above the diagonal, with variance `1/n` off the diagonal and `2/n` on it.)

**With weak disorder:** [*Fixed-energy universality for weak Anderson disorder on random regular graphs*](https://github.com/openai/math/tree/main/preprints/Fixed-energy-universality-for-weak-Anderson-disorder-on-random-regular-graphs-October-5-2026), 5 October 2026. For `0 < kappa < 2 sqrt(d-1)` there is `w_0 > 0`, depending on `d` and `kappa`, such that the same holds for `A + w D` with every fixed
`0 < w < w_0` and every fixed `E` with `|E| <= 2 sqrt(d-1) - kappa`; here `D` is independent of the graph and diagonal, with independent entries uniform on `[-1,1]`, and `rho_d` is replaced by the density of states of the corresponding operator on the `d`-regular tree.

**What it does not say.** It is about one energy inside the spectrum at a time. It says nothing on single graphs, for example Cayley graphs, and nothing on strong disorder.

Source: OpenAI, *GOE bulk universality for fixed-degree random regular graphs*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/GOE-bulk-universality-for-fixed-degree-random-regular-graphs-September-23-2026
