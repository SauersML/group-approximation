---
rg: 2
id: one-tape-time-in-two-fifths-power-space-via-openai
kind: route
title: "OpenAI: one-tape time in two-fifths-power space"
target: one-tape-time-fits-in-two-fifths-power-space
requires: []
---
**By citation.** OpenAI, [*Simulating One-Tape Time in Two-Fifths-Power Space*](https://github.com/openai/math/tree/main/preprints/Simulating-One-Tape-Time-in-Two-Fifths-Power-Space-September-25-2026), 25 September 2026, Theorem 1.

- The theorem allows more general initial contents of the tapes, if one can compute each symbol in small space ("access condition"). For ordinary inputs this holds: "Ordinary input access satisfies it for every cap".
- If the machine halts after `t` steps and `t` is not given, the same bound holds with `t + 2` in place of `T`.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/137.md)): both statements of the theorem. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
