---
rg: 2
id: polynomial-threshold-functions-sensitivity-via-openai
kind: route
title: "OpenAI: average sensitivity of polynomial threshold functions"
target: polynomial-threshold-functions-are-not-sensitive
requires: []
---
**By citation.** OpenAI, [*Average sensitivity of polynomial threshold functions*](https://github.com/openai/math/tree/main/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026), 25 September 2026, Theorem 1.

- "The constant is independent of both d and n. In particular, the degree may grow with the dimension."
- That the order is best possible for `1 <= d <= sqrt(n)` is explained after the theorem, with functions of `x_1 + ... + x_n`: "Thus the order" `d sqrt(n)` "is sharp throughout this degree range". The paper also notes there that the average sensitivity is at most `n` for every `f`.
- On the conjecture: the theorem "makes no assertion about exact maximizers."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/127.md)): the bound `8 d sqrt(n)`. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
