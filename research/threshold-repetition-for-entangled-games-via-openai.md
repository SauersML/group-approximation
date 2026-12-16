---
rg: 2
id: threshold-repetition-for-entangled-games-via-openai
kind: route
title: "OpenAI: exponential concentration of the number of wins for entangled players in arbitrary finite games"
target: threshold-parallel-repetition-for-entangled-games
requires: []
---
**By citation.** OpenAI, [*Threshold parallel repetition for finite-dimensional entangled games*](https://github.com/openai/math/tree/main/preprints/Threshold-parallel-repetition-for-finite-dimensional-entangled-games-September-25-2026), 25 September 2026.

- Theorem 1.1 is the statement, with `Pr[W_k >= ceil((v + delta) k)] <= exp(- kappa_0 delta^5 k / (1 + log d))`, `d = |A||B|`.
  "The same inequality holds for the supremum over those strategies."
- Corollary 5.2 is the bound with `delta^3`, Corollary 6.1 the two-sided form.

The two remarks under "What it gives us" are ours and short.
- Winning all `k` rounds implies winning at least `(v + delta) k` of them.
- If a game has commuting-operator value `1`, then `k` independent copies of nearly optimal strategies win all `k` rounds with
  probability close to `1`. The entangled value of the separating game is at most `1/2`; if it is `0`, all repetitions have
  entangled value `0`.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/277.md)): the same statement with `delta^13` in place of `delta^5`; the bound with `delta^3` is not in it. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
