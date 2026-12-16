---
rg: 2
id: mixed-identities-of-oligomorphic-groups-singular-citation
kind: route
title: "Import the theorems of Yi Taifeng on mixed identities (Lean proof recorded by the Palomar registry, not run by us)"
target: mixed-identities-of-oligomorphic-groups-singular
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Challenge.lean` and `Solution.lean`, github.com/TaifengYi/mixed-identities at commit `8de8c16f8f3c5434adaef4d9f2e6cbbfb1c2c873`, namespace `MixedIdentities`, registered as PALOMAR-2026-12-15-000043, version 1.

**From the Lean statements to the claim.** The statement file imports only Mathlib. Words are elements of `G ∗ FreeGroup ι` with `ι` finite, and `snd` erases the constants. `all_mixed_identities_singular` is point 1; its hypothesis is that the orbits of `G` on `Fin n → Ω` are finite in number for every `n`. In the topological statements the hypothesis `hr` says that for every neighbourhood `V` of `1` finitely many sets `V f V` cover `G` (Roelcke precompact), and `hn` says that for some `V` no finite number of left translates of `V` covers `G` (not precompact). `image_not_left_precompact` is point 2. Point 3 is contained in `relative_free_subgroups`: `residual` is the filter of comeagre sets, and the map `ρ` there sends each word in `D` and the `g_i` to its content.
