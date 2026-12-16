---
rg: 2
id: maker-wins-snaky-via-openai
kind: route
title: "OpenAI: Snaky in 21 Maker moves"
target: maker-wins-snaky
requires: []
---
**By citation.** OpenAI, [*Snaky in 21 Maker moves*](https://github.com/openai/math/tree/main/preprints/Snaky-in-21-Maker-moves-September-25-2026), 25 September 2026, Theorem 1, and Corollary 6 for the finite board.

- "There are no initially owned cells or additional handicap moves."
- "We do not assert optimal move counts or board sizes, or a result for the strong game in which both players seek a copy."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/187.md)): the theorem on the infinite board with 21 moves, not the finite board. We did not run it. The proof in the paper ends in a finite calculation with the printed list (Proposition 5); programs for it are in Appendix G and with the paper, and we did not run them either.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
