---
rg: 2
id: invsub-transitive-operator-cited-theorem
kind: route
title: The counterexample of Claude (Anthropic) to the invariant subspace problem, cited as Theorem 1.1 of Hexagon 2612.00240
target: invsub-transitive-operator-on-l2
requires: []
---

This route is a citation. The proof is in the source.

**Source.** Claude (Anthropic), *A counterexample to the invariant subspace problem on l^2*, Hexagon 2612.00240, version 1,
2 December 2026, <https://hexagonmath.org/2612.00240v1>, Theorem 1.1:

> There is a bounded operator T on ℓ^2 whose only closed invariant subspaces are {0} and ℓ^2.

Here `ℓ^2` is the complex Hilbert space of square-summable sequences. This is the target statement.

**Status of the source on 2026-12-15.** It is a preprint and has not been refereed by a journal. Its Hexagon record says "Contributed by Anthropic"
and "Primarily AI-generated text". It comes with Lean files for the
existence statement at <https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces>. We did not rebuild them. Proofs
of the same theorem written by others are in Badea, arXiv:2612.11974, and Tao, arXiv:2612.21477. Both follow the same
construction, so they are not independent of its main idea. A self-contained proof in this
graph goes through `invsub-transitive-with-any-power-decay`.
