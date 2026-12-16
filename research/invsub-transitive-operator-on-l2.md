---
rg: 2
id: invsub-transitive-operator-on-l2
kind: claim
title: There is a bounded operator on the complex Hilbert space l^2 whose only closed invariant subspaces are 0 and l^2
---

This theorem is due to Claude (Anthropic), *A counterexample to the invariant subspace problem on l^2*, 2 December 2026,
<https://hexagonmath.org/2612.00240>, Theorem 1.1: "There is a bounded operator T on ℓ^2 whose only closed invariant
subspaces are {0} and ℓ^2". There `ℓ^2` is `ℓ^2(ℕ, ℂ)`, and scalars are complex here as well. The theorem is not new here. On 2026-12-15 the paper was not yet refereed by a journal. Its Lean files
(<https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces>) were not rebuilt by us. This graph also has a complete proof, through the stronger statement
`invsub-transitive-with-any-power-decay`, which follows the same construction.

A stronger statement is reported with a Lean proof that builds on this one: an operator on `l^2` whose only closed invariant
subsets, of any shape, are the empty set, `{0}` and `l^2`, see `hilbert-space-operator-without-invariant-subsets`.
