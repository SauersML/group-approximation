---
rg: 2
id: randomized-quantum-query-gap-is-quartic
kind: claim
title: "For total Boolean functions the randomized query complexity is at most a constant times the fourth power of the quantum one, and no smaller power will do (OpenAI)"
---

**ESTABLISHED (literature import)** by `randomized-quantum-query-gap-is-quartic-citation`. The result is OpenAI's, not ours.

For `f : {0,1}^n -> {0,1}`, defined on all inputs, let `R(f)` and `Q(f)` be the least numbers of queries to input bits with which a randomized, or a quantum, algorithm computes `f` with error at most `1/3` on every input. Then

    R(f) = O((1 + Q(f))^4)   for all f,

and the exponent `4` is best possible. The upper bound was known (Aaronson, Ben-David, Kothari, Rao and Tal, 2021). New is that no smaller exponent will do: for every `k >= 2` there are functions `F_m`, `m` a large power of 4, with `Q(F_m) <= C sqrt(m) (log m)^b` and `R(F_m) >= c m^(2 - 1/k) / (log m)^2`, where `C, b, c > 0` depend on `k`.

**What it gives us.**

- For every `e > 0` there are total functions with `R` larger than `Q^(4 - e)`. Proof: up to powers of `log m`, `F_m` has `R` at least `m^(2 - 1/k)` and `Q` at most `m^(1/2)`, and `(2 - 1/k)/(1/2) = 4 - 2/k`.
- The conjecture `R(f) = O(Q(f)^3)` is false (take `k = 3`: the exponent is `10/3`).

**What it does not say.** Only queries are counted, not time. For functions defined on a part of the inputs the gain can be exponential, as was known.

Source: OpenAI, *A Nearly Quartic Separation Between Randomized and Quantum Query Complexity*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/A-Nearly-Quartic-Separation-Between-Randomized-and-Quantum-Query-Complexity-October-5-2026
