---
rg: 2
id: anderson-model-ac-spectrum-weak-disorder-via-openai
kind: route
title: "OpenAI: absolutely continuous spectrum for weak-disorder Anderson models in dimensions at least three"
target: anderson-model-ac-spectrum-weak-disorder
requires: []
---

**By citation.** OpenAI, [*Absolutely Continuous Spectrum for Weak-Disorder Anderson Models in Dimensions at Least Three*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolutely-Continuous-Spectrum-for-Weak-Disorder-Anderson-Models-in-Dimensions-at-Least-Three-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in part: "for every fixed `0 < λ < λ_d`, almost surely `I_d ⊂ σ(H_{λ,ω})`, `χ_{I_d}(H_{λ,ω}) ℓ^2(Z^d) ⊂ H_ac(H_{λ,ω})`. In particular, the spectral restriction to `I_d` is purely absolutely continuous and `χ_{I_d}(H_{λ,ω}) ≠ 0`." The interval is `(-6 + e/2, -6 + e)` for `d = 3`, with a fixed small `e`, and `(-2d + 1/200, -2d + 1/100)` for `d ≥ 4`.

**Lean.** OpenAI's list names no Lean proof of this result (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. Corollary 1.2 and its short proof were read too.
