---
rg: 2
id: pcp-for-ppad-conjecture-via-openai
kind: route
title: "OpenAI: the PCP-for-PPAD conjecture with quasilinear size"
target: pcp-for-ppad-conjecture
requires: []
---
**By citation.** OpenAI, [*The PCP-for-PPAD conjecture: a quasilinear reduction*](https://github.com/openai/math/tree/main/preprints/The-PCP-for-PPAD-conjecture-a-quasilinear-reduction-September-25-2026), 25 September 2026, Theorem 1.3 (Quasilinear PCP for PPAD).
The quotations are from the abstract.

- "There are fixed positive rational constants" `e` and `d` "and a deterministic polynomial-time reduction that transforms an End-of-Line instance of binary length N into a generalized circuit of total binary length N(log N)^O(1)."
- The values can be read "regardless of which gates fail". "Such assignments always exist, with one fixed polynomial bound on their encoding length."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list names no Lean proof for it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
