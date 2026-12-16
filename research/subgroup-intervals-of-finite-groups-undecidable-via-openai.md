---
rg: 2
id: subgroup-intervals-of-finite-groups-undecidable-via-openai
kind: route
title: "OpenAI: intervals built from permutation sets of unknown sizes encode Diophantine equations"
target: subgroup-intervals-of-finite-groups-undecidable
requires: []
---

**By citation.** OpenAI, [*Finite congruence lattices: characterization and undecidability*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Finite-Congruence-Lattices-Characterization-and-Undecidability-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "(ii) There is no deterministic Turing machine that, given the order table of a finite nonempty lattice, always halts and decides `R(L)`. (iii) There is a nonrepresentable finite lattice `L_0` of minimum cardinality, specified by the finite formulas in Section 17. Every finite lattice of smaller cardinality is representable, and `|L_0| > 7`. (iv) Given the order table of a finite nonempty lattice `L`, it is undecidable whether `L ≅ [H, G]` for some finite group `G` and subgroup `H ≤ G`, where `[H, G]` is the full subgroup interval." `R(L)` means that `L` is the congruence lattice of a finite algebra.

**Lean.** OpenAI's list of formal proofs names a Lean proof of part (i) of the theorem, the criterion by coloured graphs ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/206.md), statement file `FiniteCongruenceGraph.lean`). It says that the undecidability and the subgroup intervals are outside it. We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
