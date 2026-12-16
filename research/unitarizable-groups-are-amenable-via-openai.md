---
rg: 2
id: unitarizable-groups-are-amenable-via-openai
kind: route
title: "OpenAI: a non-amenable group has a representation with bound 1 + ε that is not similar to a unitary one"
target: unitarizable-groups-are-amenable
requires: []
---

**By citation.** OpenAI, [*Unitarizability implies amenability for discrete groups*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Unitarizability-Implies-Amenability-for-Countable-Groups-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "A discrete group is amenable if and only if it is unitarizable. For every discrete nonamenable group `G` and every `ε > 0`, there are a complex Hilbert space `K` and a representation `π : G → GL(K)` with `|π| ≤ 1 + ε` that is not similar to a unitary representation. If `G` is countable, `K` may be chosen separable."

**Lean.** OpenAI's list of formal proofs names a Lean proof of both parts ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/251.md), statement file `DixmierAllDiscrete.lean`). A second statement file, `Dixmier.lean`, gives for countable groups a separable space with the bound 101. We did not run them.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
