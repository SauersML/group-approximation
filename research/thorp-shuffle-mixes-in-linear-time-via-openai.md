---
rg: 2
id: thorp-shuffle-mixes-in-linear-time-via-openai
kind: route
title: "OpenAI: the Thorp shuffle mixes in the order given by counting coins"
target: thorp-shuffle-mixes-in-linear-time
requires: []
---
**By citation.** OpenAI, [*Optimal-order mixing of the Thorp shuffle*](https://github.com/openai/math/tree/main/preprints/Optimal-order-mixing-of-the-Thorp-shuffle-September-26-2026), 26 September 2026, Theorem 1.1.

- Part 1: the distance between the law of `1600 d` rounds and `U_n` tends to `0` as `d` tends to infinity.
- Part 2: "For every integer t >= 0," the distance of the law of `t` rounds from `U_n` is at least `1 - 2^(t n/2)/n!`.
- "Consequently the mixing time at distance 1/4 satisfies" `t_mix(d) >= (2/n) log_2(3 n!/4) = 2d - O(1)` and
  `t_mix(d) = Theta(d)`.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/238.md)): the theorem with `1600 d` rounds and the lower bound, and several supporting estimates. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
