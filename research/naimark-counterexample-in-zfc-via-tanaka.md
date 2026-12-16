---
rg: 2
id: naimark-counterexample-in-zfc-via-tanaka
kind: route
title: "Tanaka: start from the CAR algebra and join the irreducible representations by unitaries built from shells and rank-one defects"
target: naimark-problem-has-a-counterexample-in-zfc
requires: []
---

**By citation.** Ryotaro Tanaka, *A separably representable counterexample to Naimark's problem in ZFC*, [arXiv:2609.26930v1](https://arxiv.org/abs/2609.26930v1), 22 September 2026.

**The theorem in the source.** Abstract: "We construct in ZFC a unital, simple, infinite-dimensional C*-algebra whose nonzero irreducible representations form a single unitary equivalence class, but which admits a faithful representation on a separable
Hilbert space." The normalized trace of the CAR algebra extends uniquely to a state of this algebra; the extension "is tracial, and its GNS representation is separable and faithful". So the trace `τ` is faithful (the kernel of its GNS
representation is the set of `a` with `τ(a*a) = 0`).

**More than the target.** The abstract also says that every irreducible representation of this algebra acts on a space of density `2^{ℵ_0}`, and that the continuum hypothesis is equivalent to the existence of a counterexample of norm density `ℵ_1`.

**Lean.** We know of no formal proof of this paper. OpenAI's proof of the same existence statement has one (`naimark-problem-has-a-counterexample-in-zfc-via-openai`).

**Who.** One named author. We know of no journal version.

**What we checked.** The abstract. The paper itself was not read here. OpenAI's paper cites it for the same statement (its reference 10, Theorems 1.1, 4.1 and 5.3).
