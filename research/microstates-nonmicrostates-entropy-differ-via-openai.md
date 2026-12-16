---
rg: 2
id: microstates-nonmicrostates-entropy-differ-via-openai
kind: route
title: "OpenAI: a tuple with finite microstates entropy at least 1/2 below its nonmicrostates entropy"
target: microstates-and-nonmicrostates-entropy-can-differ
requires: []
---
**By citation.** OpenAI, [*A finite-entropy separation of microstates and nonmicrostates free entropy*](https://github.com/openai/math/tree/main/preprints/A-finite-entropy-separation-of-microstates-and-nonmicrostates-free-entropy-September-25-2026), 25 September 2026, Theorem 1.1.

> There exist an integer n >= 2 and a bounded self-adjoint tuple X = (X_1, ..., X_n) in a von Neumann algebra with faithful
> normal tracial state such that -infinity < chi(X) <= chi*(X) - 1/2 < infinity.

This is the target. The question is Voiculescu's; Guionnet stated the finite form (cited there as [4], Conjecture 7.1). The
inequality `chi <= chi*` is due to Biane, Capitaine and Guionnet.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/298.md)): the theorem as stated. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
