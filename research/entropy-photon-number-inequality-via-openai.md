---
rg: 2
id: entropy-photon-number-inequality-via-openai
kind: route
title: "OpenAI: the entropy photon-number inequality"
target: entropy-photon-number-inequality
requires: []
---
**By citation.** OpenAI, [*The entropy photon-number inequality*](https://github.com/openai/math/tree/main/preprints/The-entropy-photon-number-inequality-September-24-2026), 24 September 2026, Theorem 1.1 (Entropy photon-number inequality).

- The theorem is the inequality of the target, for all `n >= 1` and all `t` in `[0, 1]`. "The joint input is" the product of the two states; "no independence assumption is made among the modes within either state."
- Corollary 1.2 is the consequence for thermal attenuators, Corollary 7.1 the one for the broadcast channel.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/273.md)): the inequality, not the consequences for channels. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
