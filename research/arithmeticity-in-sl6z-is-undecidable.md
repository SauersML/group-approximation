---
rg: 2
id: arithmeticity-in-sl6z-is-undecidable
kind: claim
title: "Reported: no algorithm decides whether finitely many matrices that generate a Zariski-dense subgroup of SL_6(Z) generate a subgroup of finite index (Peng)"
---
**Source.** Contributed by Xuyang Peng: *Undecidability of arithmeticity for Zariski-dense subgroups of SL_6(Z)*, <https://hexagonmath.org/abs/2612.02544v1>, 15 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source names GPT-6.3 Astra as the author of proofs and text.

**What we checked** (16 December 2026). We read Theorems 1.1 and 1.2, Corollaries 1.3 and 6.1 and the introduction. We did not check the proof.

## Statement

There is a number `k` for which no algorithm decides, for `k` matrices in `SL_6(Z)` that are promised to generate a Zariski-dense subgroup, whether this subgroup has finite index (Theorem 1.1).

More precisely (Theorem 1.2): there are a subgroup `Δ` of finite index in `SL_6(Z)`, a finitely generated group `H`, a finitely presented group `Q` with undecidable word problem, and a computable map that sends each word `w` in the generators of `Q` to `k` matrices in `Δ`. The group `Γ_w` that they generate is always Zariski-dense and maps onto every finite quotient of `Δ`. If `w = 1` in `Q`, then `Γ_w = Δ`. Otherwise `Γ_w` is isomorphic to the free product of `H` with a free group of rank five and has infinite index. Only four of the `k` matrices depend on `w`.

Also: some fixed finitely generated Zariski-dense subgroup of infinite index in `SL_6(Z)` has undecidable membership problem (Corollary 1.3). The same holds in `SL_d(Z)` for every `d ≥ 6`, with a free group of rank `d - 1` and `d - 2` matrices that depend on `w`; `k` may depend on `d` (Corollary 6.1).

**The question.** Detinko, as cited there: can one decide this from generators in an irreducible arithmetic lattice? Answer: not in `SL_d(Z)` for `d ≥ 6`.

## What it gives us

- In these families the finite quotients of `Δ` never see the difference between `Δ` and a subgroup of infinite index that splits as a free product.
- Dimensions three to five are not covered.
