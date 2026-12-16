---
rg: 2
id: no-loop-conjecture-fails-for-artin-algebras
kind: claim
title: "Reported: some finite-dimensional algebra over F_2 of finite global dimension has a simple module L with Ext^1(L,L) nonzero, so the no loop conjecture is false for Artin algebras (Tang)"
---
**Source.** Contributed by Qiyue Tang: *A counterexample to the no loop and strong no loop conjectures*, <https://hexagonmath.org/abs/2612.01270v1>, 11 December 2026, Theorem 1.1 and Corollary 1.2.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, and we know of no Lean proof. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts". By the source GPT-6-Pro and GPT-6.2-Astra were used. The contributor writes: "I do not seek to assert ownership of the results or claim priority", and welcomes anyone who checks the arguments.

**What we checked** (16 December 2026). We read the introduction and the construction in Section 2. We did not check the proof and did not run the SageMath program in the appendix.

## Statement

**Theorem 1.1.** There are a finite-dimensional algebra `A` over the field with two elements, of finite global dimension, and a simple right `A`-module `L` of dimension 3 with `End_A(L)` the field with 8 elements and `Ext^1_A(L, L) ≠ 0`.

**Corollary 1.2.** Two conjectures are false for Artin algebras `A` and simple modules `S`:

- the *no loop conjecture*: if `A` has finite global dimension, then `Ext^1_A(S, S) = 0`;
- the *strong no loop conjecture*: if `S` has finite projective dimension, then `Ext^1_A(S, S) = 0`.

The corollary follows in one line: `L` has finite projective dimension because `A` has finite global dimension.

## What was known, by the source

- K. Igusa (1990) proved the first conjecture over algebraically closed fields.
- K. Igusa, S. Liu and C. Paquette (2011) proved the second for finite-dimensional algebras over algebraically closed fields, and for simple modules of dimension one over any field.
- In the example the endomorphism field is larger than the ground field, and the Frobenius map twists the radical layer. Over the algebraic closure `L` splits into three simple modules with extensions between different ones only.
