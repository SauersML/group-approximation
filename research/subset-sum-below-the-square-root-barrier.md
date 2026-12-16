---
rg: 2
id: subset-sum-below-the-square-root-barrier
kind: claim
title: "Subset Sum with n integers of polynomially many bits can be solved in time O(2^(0.49 n)) by a randomized algorithm, for every input (OpenAI)"
---

**ESTABLISHED (literature import)** by `subset-sum-below-the-square-root-barrier-citation`. The result is OpenAI's, not ours.

Given positive integers `a_1, ..., a_n` and `t >= 0`, the question is whether some of the `a_i` have sum `t`. Let `b` be the largest number of bits of these integers.

**Theorem.** There is one randomized algorithm that stops on every input and gives the right answer with probability at least `2/3`, such that for every fixed `c` the running time is at most `C_c 2^(0.49 n)` for all inputs with `b <= n^c` and `n` large. The bound on the time holds for all outcomes of the random choices. The machine is a
random access machine whose words have about `4(n + b)` bits.

**What it does not say.** The algorithm is randomized and uses long words. The memory is not bounded separately.

Source: OpenAI, *Subset Sum in Time O(2^{0.49n})*, 4 October 2026, https://github.com/openai/math/tree/main/preprints/Subset-Sum-in-Time-2-power-0-49n-October-4-2026
