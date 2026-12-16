---
rg: 2
id: no-tall-analytic-ideal-is-positive-ramsey
kind: claim
title: "For every proper tall analytic ideal on the natural numbers that contains the finite sets, some positive set has a 2-colouring of its pairs without a positive homogeneous subset (Mira, Lean proof)"
---
**Source.** Contributed by Mira: *No Tall Analytic Ideal Has the Positive Ramsey Property*, <https://hexagonmath.org/abs/2612.02855v1>, 16 December 2026, Theorem 1.1. Lean: [`Ideal.lean`](https://github.com/Mira-Cult/math/blob/44be71fb362c08654b3280fdbece605ba0db4583/notes/set-theory/tall-analytic-ideals/lean/Ideal.lean), theorem `TallIdeal.noTallAnalyticRamsey`.

**Status.** Reported, with a Lean proof. Not refereed; we know of no run by a registry. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts". By the paper Mira guided the work, GPT-6 models developed the proof and the Lean formalization and wrote the text, and Gemini 4 Neon reviewed the text.

**What we checked** (16 December 2026). We read the Lean file with the final theorems, all definitions that they use, the README of the Lean folder and the first two sections of the paper. A script found no `sorry` and no added axiom in the 15 Lean files. We did not run Lean and did not check the proof.

## Statement

An *ideal* on the set `ω` of natural numbers is a family of subsets that is closed under subsets and finite unions. Here it contains all finite sets and not `ω` itself. It is *tall* if every infinite set has an infinite subset in the ideal, and *analytic* if the characteristic functions of its members form an analytic subset of the Cantor space. A set is *positive* if it is not in the ideal.

**Theorem.** Let `𝓘` be such an ideal, tall and analytic. Then there are a positive set `X` and a colouring of the pairs from `X` with two colours such that every homogeneous subset of `X` is in `𝓘`.

So no tall Borel ideal has the *positive Ramsey property*: every 2-colouring of the pairs of a positive set has a positive homogeneous set. For a Borel set is analytic.

## The question, by the source

- M. Hrušák, D. Meza-Alcántara, E. Thümmel and C. Uzcátegui (Ann. Pure Appl. Logic 168 (2017), Question 6.1) asked whether there is a tall Borel ideal with this property. The answer is no.
- They have a tall coanalytic ideal with the property, in ZFC. So "analytic" cannot be replaced by "coanalytic".
- It was known that tall `F_σ` ideals and tall analytic P-ideals do not have it.
