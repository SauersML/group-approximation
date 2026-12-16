---
rg: 2
id: trace-reconstruction-in-quasipolynomial-time
kind: claim
title: "For every fixed known rational retention probability a binary string can be reconstructed from random deletion traces with quasipolynomially many traces and in quasipolynomial time (OpenAI)"
distinct_from:
  trace-reconstruction-needs-many-traces: "That page is the lower bound: more than polynomially many traces are needed. This one is the upper bound with an algorithm."
---

**ESTABLISHED (literature import)** by `trace-reconstruction-in-quasipolynomial-time-citation`. The result is OpenAI's, not ours.

A trace of a binary string arises when each position is kept independently with probability `p` and the kept bits are written one after the other. Let `n >= 2`, let `p` in `(0,1]` be rational, `q = 1 - p`, and let `L` be the number of binary digits of numerator and denominator of `p`. All logarithms are natural. Put

    X = 1 + log n / (1 + log(1/q))   (X = 1 if q = 0),        B(n,p) = p^(-1) (log n) X^2 (1 + log X)^6.

**Theorem.** There are absolute constants `C, c` and one randomized Turing machine that, given `n` and `p` and at most `M = ceil(exp(C B(n,p)))` independent traces of any string `x` of length `n`, returns `x` with probability at least 2/3 and always stops after at most `(n + L + M)^c` steps.

For fixed `p < 1` the exponent `B(n,p)` is of the order `(log n)^3 (1 + log log n)^6`, so that the number of traces and the time are quasipolynomial in `n`. If `q <= n^(-e)` for a fixed `e > 0`, the number of traces is polynomial in `n` and the time polynomial in `n + L`.

**What it does not say.** Length and `p` must be known. For fixed `p` strictly between 0 and 1 no polynomial number of traces is enough: `trace-reconstruction-needs-many-traces`.

Source: OpenAI, *Uniform quasipolynomial-time trace reconstruction*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Uniform-quasipolynomial-time-trace-reconstruction-October-5-2026
