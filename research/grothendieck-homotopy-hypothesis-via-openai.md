---
rg: 2
id: grothendieck-homotopy-hypothesis-via-openai
kind: route
title: "OpenAI: elementary expansions of cellular infinity-groupoids are weak equivalences"
target: grothendieck-homotopy-hypothesis
requires: []
---
**By citation.** OpenAI, [*The Grothendieck homotopy hypothesis via elementary expansions*](https://github.com/openai/math/tree/main/preprints/The-Grothendieck-homotopy-hypothesis-via-elementary-expansions-September-24-2026), 24 September 2026.

- Theorem 1.1 is part 1: "Fix any Grothendieck coherator C. Let X be a cellular C-infinity-groupoid, let n >= 0, and let
  a: D_n -> X be any cell. In the pushout square [...] the map i: X -> X^+ is a weak equivalence."
- Corollaries 5.1 and 5.2 are part 2; the second applies Henry's comparison with spaces.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/312.md)): part 1. The semi-model structure and the comparison with spaces are not included. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
