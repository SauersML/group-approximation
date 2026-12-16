---
rg: 2
id: spin-one-heisenberg-chain-has-a-gap-via-openai
kind: route
title: "OpenAI: the spin-one Haldane gap on even rings"
target: spin-one-heisenberg-chain-has-a-gap
requires: []
---
**By citation.** OpenAI, [*The periodic spin-one Haldane gap*](https://github.com/openai/math/tree/main/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026), 24 September 2026, Theorem 1.1.

- The theorem has the two bounds of the target and says that "the ground state is unique for every even L >= 60".
- That all even `L >= 4` have a common positive bound is said after the theorem: "each of the finitely many remaining finite-dimensional Hamiltonians has a positive gap above its full ground sector."
- The proof uses finite certificates that come with the source as files. We did not check them.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list names no Lean proof for it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
