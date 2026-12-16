---
rg: 2
id: eventual-categoricity-holds-for-aecs-via-openai
kind: route
title: "OpenAI: one threshold decides the categoricity of abstract elementary classes, in ZFC"
target: eventual-categoricity-holds-for-aecs
requires: []
---

**By citation.** OpenAI, [*Eventual categoricity for abstract elementary classes*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Eventual-Categoricity-for-Abstract-Elementary-Classes-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.2.

**The theorem in the source.** Theorem 1.2: "For every infinite cardinal `λ` there is a cardinal `µ(λ) ≥ λ` such that the following holds for every AEC `K` with `LS(K) ≤ λ`: `(∃κ ≥ µ(λ) K is categorical in κ) ⟹ ∀κ′ ≥ µ(λ) K is categorical in κ′`."

**Lean.** OpenAI's scope page for this family says that the eventual-categoricity theorem is not included in its Lean proof ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/240.md)); only the companion on the threshold is.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
