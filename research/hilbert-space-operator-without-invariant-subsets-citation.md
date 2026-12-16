---
rg: 2
id: hilbert-space-operator-without-invariant-subsets-citation
kind: route
title: "Import Viana Reis' operator without closed invariant subsets (Lean proof recorded by the Palomar registry, not run by us)"
target: hilbert-space-operator-without-invariant-subsets
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Solution.allHypercyclic` and `Solution.onL2` in `lean/Challenge.lean` and `lean/Solution.lean`, github.com/lua-vr/invariant-subsets at commit `878d080521badc354244d03cf5a2959fcb11b9ae`, registered as PALOMAR-2026-12-05-000022, version 1. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

**From the Lean statement to the claim.** The statement file imports only Mathlib. `L2` is Mathlib's space `lp (fun _ : ℕ => ℂ) 2`. `AllHypercyclic` asks for a continuous linear map `T` for which the set of all `T^n x` with `n ≥ 0` is dense for every `x ≠ 0`; this is point 1. `OnL2` asks for a continuous linear map `T` such that every closed set `C` with `T x ∈ C` for all `x ∈ C` is empty, `{0}` or everything; this is point 2.
