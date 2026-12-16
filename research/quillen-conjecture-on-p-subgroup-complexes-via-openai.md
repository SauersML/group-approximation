---
rg: 2
id: quillen-conjecture-on-p-subgroup-complexes-via-openai
kind: route
title: "OpenAI: rational homology of the complex of elementary abelian p-subgroups detects the p-core"
target: quillen-conjecture-on-p-subgroup-complexes
requires: []
---
**By citation.** OpenAI, [*Rational homology and Quillen's conjecture*](https://github.com/openai/math/tree/main/preprints/Rational-homology-and-Quillens-conjecture-September-24-2026), 24 September 2026, Theorem 1.1.

> For every finite group G and every prime p, if O_p(G) = 1, then H~_*(A_p(G); Q) is nonzero.

Here reduced homology is augmented, as the paper says. This is the target. The paper builds on reductions by Aschbacher and
Smith, by Piterman and Smith, and by Piterman, which it quotes. The converse on the target page is Quillen's.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list names no Lean proof for it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
