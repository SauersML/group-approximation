---
rg: 2
id: fifth-dimension-subgroup-and-exponent-three
kind: claim
title: "If G/[G,G] is a finite 3-group whose cubes form a cyclic group, for example of exponent 3, then the fifth dimension subgroup of G is γ_5(G) (Vorobev, Lean proof)"
---
**Source.** Stanislav Vorobev, *Fifth dimension subgroups: D₅ = γ₅ when G/γ₂ is finite of exponent 3, candidates for a counterexample, and a reduction of Kourovka 20.84*, registered on 23 October 2026 as [PALOMAR-2026-10-23-000007](https://palomar-registry.org/entry?id=PALOMAR-2026-10-23-000007&version=1). Lean: [`Challenge.lean`](https://github.com/ispacex/group-dimension/blob/533dc1c66d26de4863983fc303382151a593df3a/Challenge.lean), theorems `D_five_eq_gamma_five_of_exp_three` and `D_five_eq_gamma_five_of_cubes_cyclic`. They are Theorems 6.6 and 6.8 of Vorobev's paper *On the inclusion D_5(G) ⊆ γ_4(G): reductions, the Lie-ring proof, and evidence* (2026).

**Status.** Reported, with a Lean proof. The registry records a check by two Lean kernels, con-ron and nanoda. By the entry Claude Opus 5.5 wrote the Lean code under the direction of the author. By `formalization.yaml` the author did not review the Lean proofs line by line, and no human expert has reviewed the Lean code.

**What we checked** (16 December 2026). We read the Lean statements with all definitions. A script found the same statements in the proof file and no `sorry` in the 52 other Lean files. We did not run Lean, did not check the proof, and did not read the paper.

## Statement

For a group `G` let `Δ` be the augmentation ideal of `Z[G]`. The *`n`-th dimension subgroup* is `D_n(G) = {g : g - 1 ∈ Δ^n}`. It contains `γ_n(G)`, the `n`-th term of the lower central series, with `γ_1(G) = G`.

**Theorem.** Let `G` be a group such that `G/γ_2(G)` is a finite 3-group and the cubes in `G/γ_2(G)` form a cyclic group. Then `D_5(G) = γ_5(G)`. In particular this holds if `G/γ_2(G)` is finite and `x^3 = 1` for all its elements.

**Consequence.** If such a group is nilpotent of class at most 4, then `D_5(G) = 1`, because `γ_5(G) = 1`.

## What it says about Kourovka 20.84

Problem 20.84 of the [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026 (E. Rips) asks: does there exist a nilpotent group of class 3 with a non-trivial fifth dimension subgroup? By the consequence there is none among the groups above. The source leaves the problem open. It has since been answered: by Artur Tursunbaev ([arXiv 2612.21283](https://arxiv.org/abs/2612.21283), version 2 of 15 December 2026) `D_5(G) ⊆ γ_4(G)` for every group `G`, so no nilpotent group of class 3 has a nontrivial fifth dimension subgroup; see `plotkin-conjectures-on-dimension-subgroups`. That paper names an earlier answer on GitHub, "Fifth Dimension Subgroup", 2026.

**Also in the source, under assumptions.** The source writes the problem as: is `D_5(G) ⊆ γ_4(G)` for every group `G`? It proves in Lean that this holds if and only if `D_5(Q) = 1` for every finite 2-group `Q` of class exactly 3. The proof assumes three statements that the source calls classical and does not prove: `D_3(G) = γ_3(G)` for all `G`; Passi's theorem that `g ∈ D_4(G)` implies `g^2 ∈ γ_4(G)`; and a theorem of Gruenberg on finite 2-group quotients of finitely generated nilpotent groups. The route below does not cover this part.
