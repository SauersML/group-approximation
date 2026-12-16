---
rg: 2
id: little-memory-costs-samples-in-regression
kind: claim
title: "Learning a direction in R^d from exact Gaussian linear measurements with probability 2/3 and o(d^2) bits of memory takes at least c d log(1/e) samples for angle e <= 1/10, d large (OpenAI)"
---

**ESTABLISHED (literature import)** by `little-memory-costs-samples-in-regression-citation`. The result is OpenAI's, not ours.

An unknown unit vector `s` in `R^d` is observed through pairs `(X_t, <X_t, s>)`, `t = 1, 2, ..., T`, where the `X_t` are independent standard Gaussian vectors. A learner reads the pairs one after the other. Between two of them it keeps only one of at most `2^M` states; apart from that its computations are not limited, and it may use random numbers that are independent of the data. It
may stop early. From its last state, the time at which it stopped and new random numbers it gives a unit vector.

**Theorem.** Let `M = M(d)` with `M(d)/d^2 -> 0`. There is a `d_0`, depending on this function only, such that for all `d >= d_0`, all `0 < e <= 1/10` and every such learner: if `s` is uniform on the sphere and the answer has angle at most `e` to `s` with probability at least 2/3, then

    T  >=  2^(-16) d log_2(1/e).

The same bound holds if the probability of success is at least 2/3 for every single `s`.

**What it gives us.**

- *Without a limit on the memory `d` samples are enough:* `d` independent Gaussian vectors are almost surely a basis, so that the `d` products determine `s` exactly.

**What it does not say.** It is a bound on the number of samples, not an algorithm.

Source: OpenAI, *Subsphere methods for memory-sample lower bounds in noiseless Gaussian regression*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Subsphere-methods-for-memory-sample-lower-bounds-in-noiseless-Gaussian-regression-September-27-2026
