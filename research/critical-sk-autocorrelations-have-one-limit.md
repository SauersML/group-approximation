---
rg: 2
id: critical-sk-autocorrelations-have-one-limit
kind: claim
title: "In the Sherrington-Kirkpatrick model at inverse temperature 1 the spin autocorrelation n^(1/3) C(s n^(2/3)) converges in law to a random function of s, with the same law for Gaussian and for random-sign couplings (OpenAI)"
---

**ESTABLISHED (literature import)** by `critical-sk-autocorrelations-have-one-limit-citation`. The result is OpenAI's, not ours.

Let `J_ij = J_ji` for `i < j` be independent, all standard Gaussian or all uniform on `{-1, 1}`. Let `pi` be the probability measure on `{-1, 1}^n` with weights `exp(n^(-1/2) sum over i < j of J_ij s_i s_j)`. In the heat-bath dynamics each spin is renewed at rate one from its conditional law under `pi`, given the other spins. For given `J` let

    C(t) = (1/n) sum over i of the mean of s_i(0) s_i(t),        A_n(s) = n^(1/3) C(s n^(2/3))   for s > 0,

where the dynamics starts from `pi`. So `A_n` is a function of `s` that depends only on `J`.

**Theorem.** As `n` tends to infinity, `A_n` converges in law, uniformly for `s` in compact subsets of `(0, infinity)`, to a random continuous function. Its law is the same for the two kinds of couplings and is not concentrated on one function. Almost surely the limit is not zero, is nonnegative and nonincreasing, and tends to 0 as `s` tends to infinity.

**Start from the uniform law.** [*Universality of critical quench autocorrelations in the Sherrington-Kirkpatrick model*](https://github.com/openai/math/tree/main/preprints/Universality-of-critical-quench-autocorrelations-in-the-Sherrington-Kirkpatrick-model-October-5-2026), 5 October 2026: let the dynamics start from the uniform law on `{-1, 1}^n`, and let `B_n(s, t)` be `n^(-2/3)` times the sum over `i` of the mean of `s_i(s n^(2/3)) s_i((s + t) n^(2/3))`, for given `J`. Then `(A_n, B_n)` converges jointly in law, uniformly on compact sets of `s, t > 0`, to a limit `(A, B)` with the same law for both kinds of couplings. As `s` tends to infinity, `B(s, t)` tends to `A(t)` in probability, uniformly for `t` in compact subsets of `(0, infinity)`.

**What it does not say.** The theorems are for the temperature 1 without magnetic field, and for these two laws of the couplings only.

Source: OpenAI, *Functional universality of critical SK autocorrelations*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Functional-universality-of-critical-SK-autocorrelations-October-5-2026
