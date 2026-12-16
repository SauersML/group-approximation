---
rg: 2
id: directional-escape-zero-one-dependent-environment
kind: claim
title: "For a uniformly elliptic nearest-neighbour walk in a stationary, ergodic, finite-range dependent random environment on Z^d, d >= 3, escape in a fixed direction has probability 0 or 1 (OpenAI)"
---

**ESTABLISHED (literature import)** by `directional-escape-zero-one-dependent-environment-citation`. The result is OpenAI's, not ours.

A random environment on `Z^d` gives every point a random row of probabilities for the steps to its `2d` neighbours. The environment is chosen once, and then a walk `X_0 = 0, X_1, X_2, ...` moves in it. All probabilities here are averaged over the environment.

**Theorem.** Let `d >= 3`. Let the environment be stationary, ergodic, uniformly elliptic (all these probabilities are larger than a fixed positive number) and finite-range dependent: two collections of rows, also infinite ones, are independent if their distance is larger than a fixed number. Then for every
fixed real vector `v` that is not 0 the probability that `X_n . v` tends to `+infinity` is 0 or 1.

**For independent rows** with one common law it is enough that all step probabilities are positive, without a uniform bound: [*A directional zero-one law under strict ellipticity*](https://github.com/openai/math/tree/main/preprints/A-directional-zero-one-law-under-strict-ellipticity-September-23-2026), 23 September 2026.

**What it does not say.** The theorem does not say which of the two values occurs, and it is not about dimension 2.

Source: OpenAI, *A directional zero-one law for finite-range-dependent random environments*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/A-directional-zero-one-law-for-finite-range-dependent-random-environments-October-5-2026
