---
rg: 2
id: trace-reconstruction-needs-many-traces
kind: claim
title: "To recover a binary word of length n from random subwords one needs more samples than any power of n (OpenAI)"
---

**ESTABLISHED (literature import)** by `trace-reconstruction-needs-many-traces-citation`. The result is OpenAI's, not ours.

Fix a deletion probability `0 < q < 1`. A trace of a word `x` of `n` bits is the random word that is left when every bit is deleted independently with probability `q`.

**Theorem.** For every fixed success probability `s > 0`, every method that recovers each `x` with probability at least `s` from independent traces needs `n^(c log log n)` of them, for some `c > 0` and all large `n`. The
time for the computation is not restricted. More exactly, if `q` may depend on `n` and `q^3 log n -> infinity`, then `n^(c log(q^3 log n))` traces are needed eventually, for each `c < 1/(4 log 2)` (natural logarithms).

**Theorem.** For fixed `q` the smallest total variation distance between the trace laws of two different words of length `n` tends to zero faster than every power of `n`.

**What it gives us.**

- The question whether polynomially many traces are enough is answered, no.
- What is left open: the logarithm of the necessary number of traces is at least of order `(log n)(log log n)` and at most a fixed power of `log n`. OpenAI has an algorithm that also runs in time `exp((log n)^C)`, if the probability `1 - q` is a known rational number,
  [*Uniform quasipolynomial-time trace reconstruction*](https://github.com/openai/math/tree/main/preprints/Uniform-quasipolynomial-time-trace-reconstruction-October-5-2026).

**What it does not say.** It is about the worst word, not about a typical one. For deletion probabilities that tend to zero like a power of `n` polynomially many traces are enough.

Source: OpenAI, *Quantitative lower bounds for trace reconstruction*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026
