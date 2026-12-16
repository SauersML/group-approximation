---
rg: 2
id: nilradical-kourovka-21-122-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.122 (Lean proof recorded by them)
target: nilradical-kourovka-21-122
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K21122.kourovka_21_122` in `Kourovka/Problem21122/K21122/Theorem.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem21122/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement gives a topological group that is compact, Hausdorff and totally disconnected, which is a profinite group, and says that the range of `x ↦ x^4` is infinite and countable. A countable set has fewer elements than the continuum.
