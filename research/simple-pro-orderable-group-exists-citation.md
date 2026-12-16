---
rg: 2
id: simple-pro-orderable-group-exists-citation
kind: route
title: "Import Bearzi's Lean proof that a simple pro-orderable group exists (recorded by the Palomar registry, not run by us)"
target: simple-pro-orderable-group-exists
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Kourovka135c.kourovka_1_35c` in `Challenge.lean` and `Solution.lean`, github.com/yohann-bearzi/kourovka-1-35c-lean at commit `5f0a040e54e9768ba8f5fde6950f47b085667dc4`, registered as PALOMAR-2026-11-29-000108, version 1. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The result itself goes back to V. Bagayoko and M. Lupini, see the claim.

**From the Lean statement to the claim.** The statement file imports two files of Mathlib. `IsSimpleGroup` means nontrivial and without normal subgroups other than the trivial one and the whole group. `IsBiInvariant` asks that a relation is kept by multiplication from the left and from the right. `ProOrderable` asks that every partial order with this property is contained in a linear order with this property. The theorem gives a group with both. Which group it is does not follow from the statement; that is in the README.
