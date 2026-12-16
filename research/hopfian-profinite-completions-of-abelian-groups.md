---
rg: 2
id: hopfian-profinite-completions-of-abelian-groups
kind: claim
title: "The profinite completion of an abelian group A is topologically Hopfian if and only if A/pA is finite for every prime p; so a residually finite Hopfian group can have a non-Hopfian profinite completion: Kourovka 6.30 (Brescia, Ingrosso, Trombetti)"
---
**Source.** M. Brescia, E. Ingrosso and M. Trombetti, *Hopficity of profinite completions of abelian groups*, [arXiv:2607.19193v1](https://arxiv.org/abs/2607.19193v1), 21 July 2026, Main Theorem.

**Status.** Preprint. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 6.30 as solved by it. The proof is short; the route below writes it out in our words.

## Statement

A group is *Hopfian* if every surjective endomorphism is injective. A profinite group is *topologically Hopfian* if this holds for continuous endomorphisms.

**Theorem.** Let `A` be an abelian group and `Â` its profinite completion. The following are equivalent:

1. `Â` is topologically Hopfian;
2. `A/pA` is finite for every prime `p`;
3. every Sylow pro-`p` subgroup of `Â` is topologically finitely generated.

**Example.** Let `q_1, q_2, ...` be different odd primes and `G` the direct sum of the groups `Z[1/q_i]`. Then `G` is residually finite and Hopfian, and its profinite completion is not topologically Hopfian, because `G/2G` is infinite.

## What it answers

Problem 6.30 (O. V. Mel'nikov): is the profinite completion of a residually finite Hopfian group Hopfian in the topological sense? Not always, by the example.
