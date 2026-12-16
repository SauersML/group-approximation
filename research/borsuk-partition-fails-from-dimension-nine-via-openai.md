---
rg: 2
id: borsuk-partition-fails-from-dimension-nine-via-openai
kind: route
title: "OpenAI: the lines in four-space cannot be covered by ten sets of smaller diameter"
target: borsuk-partition-fails-from-dimension-nine
requires: []
---

**By citation.** OpenAI, [*A nine-dimensional counterexample to Borsuk's covering assertion*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 7.1.

**The theorem in the source.** Theorem 1.1: "The compact set `X = {uu^T : u ∈ R^4, ‖u‖ = 1} ⊂ {A ∈ Sym_4(R) : tr A = 1}`, with the Frobenius metric, has diameter `√2` and cannot be covered by ten subsets of diameter strictly less than `√2`." Corollary 7.1: "For every integer `d ≥ 9`, there is a compact subset of `R^d` of diameter `√2` that cannot be covered by `d + 1` subsets of strictly smaller diameter."

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/156.md), statement file `BorsukNine.lean`). We did not run it. The higher dimensions are outside it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
