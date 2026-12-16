---
rg: 2
id: kazhdan-group-fixing-points-on-cat0-spaces
kind: claim
title: "Reported: some infinite residually finite torsion group with property (T) fixes a point whenever it acts on a complete CAT(0) space of finite dimension (Tomar)"
distinct_from:
  izeki-karlsson-torsion-groups-fix-cat0-points: that is about torsion groups of subexponential growth, which are amenable; this is about one infinite torsion group with property (T).
---
**Source.** Contributed by Tejasvi Singh Tomar: *A residually finite Kazhdan group with fixed points on finite-dimensional CAT(0) spaces, and vector buildings as Hadamard targets*, <https://hexagonmath.org/abs/2612.00227v5>, version 5, 13 December 2026 (version 1: 2 December).

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed. Hexagon marks it "A mix of human-written and AI-generated text. Human understanding: all parts"; the source says that AI tools were used for code, analyses and draft text. It also says that most results, among them Theorems A and B and Corollary C, are formalized in Lean 4, with published theorems and the results of the two preprints as named hypotheses (Appendix A, <https://github.com/tejasvi/kazhdan-cat0-lean>). We have not looked at the Lean files.

**What we checked** (16 December 2026). We read Theorems A, A' and B, Corollary C and the introduction. We did not check the proof.

## Statement

Let `d ≥ 9` and let `p > (d-1)^2` be a prime. The group with generators `x_1, ..., x_d` and relations `x_i^p = 1` and `[x_i, x_j, x_i] = 1` for `i ≠ j` has an infinite quotient `Γ` with these properties: every element has finite order, a power of `p`; the homomorphisms to finite `p`-groups separate its elements; it has property (T); every isometric action on a complete CAT(0) space of finite geometric dimension has a global fixed point (Theorem A).

No family of finite quotients of `Γ` with unbounded orders has uniformly equivariant coarse embeddings into complete CAT(0) spaces of bounded geometric dimension (Theorem B).

There is a version with a finitely presented group (Theorem A'). It assumes the results of two other preprints, and the paper says so.

## What it gives us

- Residual finiteness gives many actions on finite spaces, and still all actions on finite-dimensional CAT(0) spaces have fixed points. No proper action of such a group on a finite-dimensional CAT(0) space exists.
- `izeki-karlsson-torsion-groups-fix-cat0-points` has the same conclusion for torsion groups of subexponential growth and for some simple groups. `Γ` is in neither class: it is infinite with property (T), so not amenable, and infinite and residually finite, so not simple.
