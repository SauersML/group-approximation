---
rg: 2
id: honeycomb-self-avoiding-walks-have-exponent-3-4-via-openai
kind: route
title: "OpenAI: mass and covering exponents for fixed-length honeycomb walks"
target: honeycomb-self-avoiding-walks-have-exponent-3-4
requires: []
---

**By citation.** OpenAI, [*Mass and covering exponents for fixed-length honeycomb walks*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Mass-and-covering-exponents-for-fixed-length-honeycomb-walks-September-26-2026/main.pdf), 26 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in part: "For every `δ > 0` and `k > 0`, there are constants `C_{δ,k} < ∞` and `n_0(δ, k)` such that, for every integer `n ≥ n_0(δ, k)`, an event of `P_n`-probability at least `1 − C_{δ,k} n^{−k}` has all the following properties: `n^{3/4−δ} ≤ D(γ) ≤ n^{3/4+δ}`", followed by the two bounds for mass and covering on the page of the claim. Here `P_n` is the uniform law on self-avoiding walks with `n` steps from a fixed vertex, and `D` is the diameter.

**Lean.** OpenAI's list links a Lean page at this topic, but that page names neither this theorem nor its paper. It ([page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/237.md)) is about four of the companion papers: it has the weight of crossing a strip, of order `h^{-1/4}` (statement file `CriticalStripMass.lean`), and says that the laws for lengths are outside. We did not run these files.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, and the introduction, in the paper itself. Of the companion papers the theorems named on the page of the claim were read, not their proofs. The proof of the theorem was not read here.
