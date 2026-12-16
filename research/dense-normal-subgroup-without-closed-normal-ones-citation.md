---
rg: 2
id: dense-normal-subgroup-without-closed-normal-ones-citation
kind: route
title: "Import the example registered by T. Correia (Lean proof recorded by the Palomar registry, not run by us)"
target: dense-normal-subgroup-without-closed-normal-ones
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `OMA.solution` in `Challenge.lean` and `Solution.lean`, github.com/Toolbloxindex/solved-problems at commit `82c6d5114870a532590da4eb2ff994fd785ae7fc`, registered as PALOMAR-2026-12-04-000065, version 1.

**From the Lean statement to the claim.** The statement file imports only Mathlib. `ProfiniteGrp` is Mathlib's type of profinite groups. The proposition `claim` asks for an infinite `G` and a subgroup `N` that is dense and normal; every subgroup that is normal in `G`, closed and contained in `N` is trivial (point 1). For every open subgroup `U` it asks that of two complementary normal subgroups of `U` one is trivial (point 2; `IsCompl` says that they meet only in `1` and generate `U`, so `U` is their direct product), and that every commutative normal subgroup of `U` is trivial (point 3).
