---
rg: 2
id: halving-lines-are-fewer-by-a-power-via-openai
kind: route
title: "OpenAI: a power saving for planar halving lines"
target: halving-lines-are-fewer-by-a-power
requires: []
---
**By citation.** OpenAI, [*A power saving for planar halving lines*](https://github.com/openai/math/tree/main/preprints/A-power-saving-for-planar-halving-lines-September-25-2026), 25 September 2026, Theorem 1.1 for halving lines and Corollary 1.3 for the subsets of `k` points.

"The proof is nonquantitative: it supplies neither a numerical value of" `c` "nor effective values of C and" the smallest `n`.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/183.md)): the theorem on halving lines, and a bound of the same form for the changes at each level, in general position. The title of the scope page names `k`-sets, but its text does not state the bound with `k`. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
