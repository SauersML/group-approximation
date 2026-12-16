---
rg: 2
id: mean-payoff-games-in-quasipolynomial-time-via-openai
kind: route
title: "OpenAI: a deterministic quasipolynomial algorithm for mean-payoff games"
target: mean-payoff-games-in-quasipolynomial-time
requires: []
---
**By citation.** OpenAI, [*Deterministic quasipolynomial-time mean-payoff games*](https://github.com/openai/math/tree/main/preprints/Deterministic-quasipolynomial-time-mean-payoff-games-September-25-2026), 25 September 2026, Theorem 1.1 and
Section 7, and OpenAI, [*Randomized quasipolynomial-time mean-payoff games*](https://github.com/openai/math/tree/main/preprints/Randomized-quasipolynomial-time-mean-payoff-games-September-25-2026), 25 September 2026, Theorem 1.1.

- "A uniform deterministic algorithm returns exactly the set" of vertices from which the first player can force a nonnegative mean payoff, "for every
  game specified above. For an absolute constant C > 0, the complete computation uses at most `2^(C (log_2(L+2))^2)` bit operations".
- The values and strategies are in Section 7. The randomized algorithm is correct with probability at least `7/8`, and its answer can be checked in polynomial time.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/104.md)): the randomized algorithm only, and an example against a step proposed by Truffet. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
