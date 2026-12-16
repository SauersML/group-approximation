---
rg: 2
id: weak-normalization-implies-strong-via-openai
kind: route
title: "OpenAI: the Barendregt-Geuvers-Klop conjecture for beta reduction"
target: weak-normalization-implies-strong-in-type-systems
requires: []
---
**By citation.** OpenAI, [*Weak and strong normalization in pure type systems*](https://github.com/openai/math/tree/main/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026), 25 September 2026, Theorem 1.

> Let P = (S, A, R) be any pure type system. If every legal expression of P, in every valid context, is weakly beta-normalizing, then
> every such expression is strongly beta-normalizing. No functionality assumption is imposed on A or R.

This is the target.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/245.md)): the theorem as stated. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
