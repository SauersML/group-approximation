---
rg: 2
id: no-tall-analytic-ideal-is-positive-ramsey-citation
kind: route
title: "Import the Lean proof that no tall analytic ideal has the positive Ramsey property (not run by us)"
target: no-tall-analytic-ideal-is-positive-ramsey
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `TallIdeal.noTallAnalyticRamsey` in [`Ideal.lean`](https://github.com/Mira-Cult/math/blob/44be71fb362c08654b3280fdbece605ba0db4583/notes/set-theory/tall-analytic-ideals/lean/Ideal.lean) at commit `44be71fb362c08654b3280fdbece605ba0db4583`, with the definitions in `Ideal/Basic.lean`. By the README of the Lean folder the results use only a subset of `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statement to the claim.** The theorem says that there is no `I : Set (Set ℕ)` with all four properties:

- `Law I`: `ℕ` is not in `I`, `I` is closed under subsets and unions of two sets, and contains every finite set.
- `Tall I`: every infinite set has an infinite subset in `I`.
- `AnalyticSet (codes I)`: the set of all `x : ℕ → Bool` with `{i | x i = true}` in `I` is analytic in Mathlib's sense, for the product topology.
- `Ramsey I`: for every `s` not in `I` and every `c : ℕ → ℕ → Bool` there are `t ⊆ s` not in `I` and a colour `b` with `c i j = b` for all `i < j` in `t`. A colouring of the pairs from `s` gives such a `c` by `c i j =` colour of `{i, j}` for `i < j` and any value elsewhere, and every `c` gives a colouring. `pairRamsey_iff` in `Ideal/Pairs.lean` proves this equivalence.

So for an ideal with the first three properties the fourth fails. This is the claim.
