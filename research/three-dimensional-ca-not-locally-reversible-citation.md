---
rg: 2
id: three-dimensional-ca-not-locally-reversible-citation
kind: route
title: "Import Gu's reversible cellular automaton in dimension three (Lean proof recorded by the author, not run by us)"
target: three-dimensional-ca-not-locally-reversible
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `ReversibleCellularAutomata.exists_non_locally_reversible_3d_ca` in `reversible-cellular-automata/lean/Challenge.lean` and `Solution.lean`, github.com/FireflySentinel/wp-open-math-problem-llm-experiment at commit `f12e980c1fd85628549db6f8c2ff60e0f7a36424`. The README names the axioms `propext`, `Quot.sound` and `Classical.choice`.

**From the Lean statement to the claim.** The statement file imports only Mathlib. `IsReversibleCA` asks for a finite neighbourhood and a local rule for the map and for a two-sided inverse. `IsLocallyReversible` asks for positive box sizes and a finite list of maps on the grouped configurations, each a block permutation or a partial shift, whose composition is the grouped map. The theorem gives a finite nonempty alphabet and a map with the first property and without the second. The shifts `X` and `Y` are not part of this statement.
