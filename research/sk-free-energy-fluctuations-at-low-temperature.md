---
rg: 2
id: sk-free-energy-fluctuations-at-low-temperature
kind: claim
title: "Below the critical temperature and without external field the variance of the log partition function of the Gaussian Sherrington-Kirkpatrick model with n spins, divided by n^(1/3), tends to a positive constant, and its normalized fluctuations have a limit law (OpenAI)"
---
**ESTABLISHED (literature import)** by `sk-free-energy-fluctuations-at-low-temperature-via-openai`. The theorem is due to
OpenAI, [*The low-temperature Sherrington–Kirkpatrick free-energy limiting law*](https://github.com/openai/math/tree/main/preprints/The-low-temperature-Sherrington-Kirkpatrick-free-energy-limiting-law-September-24-2026), 24 September 2026.

The exponent alone is already in OpenAI, [*The low-temperature Sherrington–Kirkpatrick fluctuation scale*](https://github.com/openai/math/tree/main/preprints/The-low-temperature-Sherrington-Kirkpatrick-fluctuation-scale-September-24-2026), 24 September 2026.

**In plain words.** In this model of a magnet every pair of spins has its own random interaction. The free energy per spin is almost the same for almost all large samples; Parisi's formula gives its limit. How much does the total free energy still differ from sample to sample? Below the critical temperature physicists had predicted a size of `n^(1/6)`. This is right, and the differences, divided by their typical size, follow for large `n` a law that depends at most on the temperature.

**Statement.** Let `g_ij`, `i < j <= n`, be independent standard Gaussian variables, `b > 1` fixed, and `F_n` the logarithm of the sum over `s` in `{-1, 1}^n` of `exp(b n^(-1/2) sum over i < j of g_ij s_i s_j)`. Then for `n` to infinity through all integers

1. `n^(-1/3) Var(F_n)` tends to a constant with `0 < constant < oo`, which depends on `b`;
2. `(F_n - E F_n)/sqrt(Var F_n)` converges in distribution to a probability law, which may depend on `b`, with mean zero and variance one that has a finite exponential moment near zero.

The critical inverse temperature is `b = 1` in this normalization.

**History, as told in the papers.** The scale was predicted by Crisanti, Paladin, Sommers and Vulpiani, after work of Kondor, and by a calculation of Parisi and Rizzo that needs an unproved matching assumption. For `b < 1` Aizenman, Lebowitz and Ruelle proved Gaussian fluctuations of order one. At `b = 1` Du and Huang found the variance `(1/6) log n + O(1)` and a Gaussian limit. For the variance at fixed `b > 1` Chatterjee had an upper bound of the order `n/log n`,
and Aronow and Lopatto, in September 2026, a lower bound of the order `n^(4/15)` and an upper bound of the order `n^(7/15)`. Both papers of OpenAI extend the method of Aronow and Lopatto, and both use a theorem of Lopatto, of July 2026, on the structure of the Parisi measure at each fixed `b > 1`.

**What it gives us.** No page here depends on it yet. How fast local updates reach equilibrium in the same model is in `sk-heat-bath-dynamics-mixing-by-temperature`.

**Not said.** The limit law is described by its moments; it is not identified with a known law. Its moments and the constant are given by convergent series of averages over finite systems (Proposition 1.3); no number is computed. The theorem is for a fixed temperature; nothing is said that is uniform for `b` close to one or for large `b`.
