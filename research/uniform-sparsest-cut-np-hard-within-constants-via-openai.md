---
rg: 2
id: uniform-sparsest-cut-np-hard-within-constants-via-openai
kind: route
title: "OpenAI: constant-factor hardness of uniform sparsest cut, with rational capacities and unit demands"
target: uniform-sparsest-cut-np-hard-within-constants
requires: []
---

**By citation.** OpenAI, [*Constant-factor hardness of uniform sparsest cut*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Constant-factor-hardness-of-uniform-sparsest-cut-September-24-2026/Constant-factor-hardness-of-uniform-sparsest-cut-September-24-2026.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every fixed real constant `C > 1`, there is a polynomial-time reduction from 3CNF satisfiability to finite undirected graphs with nonnegative rational capacities and exactly unit demands, together with a positive rational threshold `a`, such that the formula is satisfiable ⟹ `Φ(G) ≤ a`, the formula is unsatisfiable ⟹ `Φ(G) > Ca`."

**Lean.** OpenAI's list has a [scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/117.md) on uniform sparsest cut. It is about the integrality gap of a semidefinite relaxation, from another paper, and says that it is not a theorem on hardness. For the theorem here the list names no Lean proof (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
