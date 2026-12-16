---
rg: 2
id: nilradical-kourovka-6-29
kind: claim
title: Some finite group is the group of topological automorphisms of a compact group but not the automorphism group of any discrete group (Kourovka 6.29, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 13 December 2026:
[record](https://nilradical.ai/results/kourovka-6-29/),
[Lean theorem `K629.kourovka_6_29`](https://github.com/alunik/kourovka-lean/blob/052b8f6d86626f152580e437ca15ba5ca5cd2004/Kourovka/Problem629/K629/Theorem.lean#L76),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/docs/walkthroughs/6.29.md).
Their record gives credit for earlier work to I. J. Leary (the compact group), D. M. Appleby (the extended Clifford group), D. J. S. Robinson (groups with prescribed automorphism group).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a compact Hausdorff group `K` whose group of topological automorphisms `Aut(K)` is finite, and no abstract group has an automorphism group isomorphic to `Aut(K)`.

**In the written sketch only:** `Aut(K)` can be the group of all maps `v ↦ Bv + b` of the plane over the field with 7 elements with `det B = ±1`, of order 49 · 672 = 32928. `K` is an extension of this plane by the circle. (This is the group of the Lean proof; the final statement does not name it.)

## The question

Kourovka Notebook 6.29 (arXiv:1401.0300v52), O. V. Mel'nikov, 1978: let a finite group `A` be the group of all topological automorphisms of a locally compact group. Is `A` then also the automorphism group of a discrete group? It is so for cyclic `A` (Wille, 1963). **Answer: no,** as printed, and the group can be compact.

## The idea

In `K` the commutator of two vectors is their determinant, as a 7th root of unity on the circle. The circle has only two automorphisms, so an automorphism of `K` can multiply determinants only by 1 or -1. A discrete group `H` with the same automorphism group would also contain the plane, with commutators `c^det`. But in a discrete centre one can always repair the map `v ↦ 2v`, which multiplies determinants by 4, to an automorphism of `H`. And 4 is not 1 or -1 modulo 7.

## What it means for us

- **More than asked:** the example is compact, and discrete groups of every size are excluded.
- **Our pages:** none directly. `Aut(K)` is known in quantum information as the extended Clifford group in dimension 7 modulo phases (Appleby, arXiv:quant-ph/0412001).
- **Next question:** for which primes `p` does the same happen with `p` in place of 7? For `p = 5` the last step fails, because 4 = -1. We have not checked the other steps.
