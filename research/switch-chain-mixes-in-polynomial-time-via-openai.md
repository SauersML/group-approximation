---
rg: 2
id: switch-chain-mixes-in-polynomial-time-via-openai
kind: route
title: "OpenAI: polynomial mixing of the switch chain for simple graphs"
target: switch-chain-mixes-in-polynomial-time
requires: []
---
**By citation.** OpenAI, [*Polynomial mixing of the switch chain for every graphical degree sequence*](https://github.com/openai/math/tree/main/preprints/Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026), 25 September 2026, Theorem 1.1, and Corollary 1.2 for the exact algorithm.

"For every n >= 4 and every graphical degree vector" the mixing time at distance `1/4` is at most `2 n^8`. The target has the chain and the bound for the gap as the paper defines them.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/131.md)): the theorem, not the exact algorithm. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
