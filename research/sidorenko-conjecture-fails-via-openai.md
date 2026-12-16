---
rg: 2
id: sidorenko-conjecture-fails-via-openai
kind: route
title: "OpenAI: a triple system on thirteen points against Sidorenko's inequality"
target: sidorenko-conjecture-fails
requires: []
---

**By citation.** OpenAI, [*A counterexample to Sidorenko's conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `H` be the incidence graph of the 22 triples on 13 points in Table 1. This bipartite graph has 35 vertices and 66 edges. There is a finite simple undirected graph `G` with at least one edge such that `t(H, G) < p(G)^66`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/161.md), statement file `SidorenkoCounterexample.lean`). We did not run it. The forcing conjecture is outside it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
