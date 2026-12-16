---
rg: 2
id: l1-has-metric-markov-cotype-two
kind: claim
title: "The space l^1 has metric Markov cotype two, so Lipschitz maps from any subset of a Hilbert space into l^1 extend with a universal loss (OpenAI)"
---

**ESTABLISHED (literature import)** by `l1-has-metric-markov-cotype-two-citation`. The result is OpenAI's, not ours.

A metric space `X` has metric Markov cotype two with constant `C` (Mendel and Naor) if for all `n, t >= 1`, every stochastic `n x n` matrix `A = (a_ij)` that is reversible for a probability vector `pi`, and all points
`x_1, ..., x_n` of `X` there are points `y_1, ..., y_n` of `X` with

    sum_i pi_i d(x_i,y_i)^2 + t sum_ij pi_i a_ij d(y_i,y_j)^2  <=  C^2 sum_ij pi_i ((A + A^2 + ... + A^t)/t)_ij d(x_i,x_j)^2.

**Theorem.** The real space `l^1` has this property with `C = 12 sqrt(21)`.

**Corollary.** There is a universal constant `K` such that for every real Hilbert space `H`, every subset `S` of `H` and every Lipschitz map `f : S -> l^1` there is an extension
`F : H -> l^1` of `f` with `Lip(F) <= K Lip(f)`.

**What it gives us.**

- The corollary with `S` an orbit: if a group acts by affine isometries on a Hilbert space `H`, every Lipschitz map from one orbit to `l^1` extends to `H` with the universal loss `K`. (`S` is arbitrary in the corollary.)
- The property does not pass to subspaces: a closed subspace of `l^1` fails it for every finite exponent (Mendel and Naor, with a construction of Kalton). So one must keep the full `l^1` as the target.

**What it does not say.** The constants are not claimed to be good. The paper speaks of `l^1`, real and complex; it does not state the result for `L^1` of an interval.

Source: OpenAI, *Metric Markov Cotype Two of l1*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Metric-Markov-Cotype-Two-of-l1-October-5-2026
