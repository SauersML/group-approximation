---
rg: 2
id: hilbert-transform-along-lipschitz-directions-via-openai
kind: route
title: "OpenAI: a uniform Hilbert transform estimate for Lipschitz directions"
target: hilbert-transform-along-lipschitz-directions
requires: []
---
**By citation.** OpenAI, [*A uniform Hilbert transform estimate for Lipschitz directions*](https://github.com/openai/math/tree/main/preprints/A-uniform-Hilbert-transform-estimate-for-Lipschitz-directions-September-25-2026), 25 September 2026, Theorem 1.1, which has `K = 1`, and the scaling after it.

- "Theorem 1.1 gives an affirmative answer with a strong" `L^2` "bound."
- "The supremum in the theorem is outside the norm, so its first assertion is a uniform operator bound for each inner truncation."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/083.md)): the uniform bound for segments up to `1/(10^6 K)`, and for fields with `K = 1` the bound for the limit. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
