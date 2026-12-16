---
rg: 2
id: nilradical-kourovka-12-6-citation
kind: route
title: Import Nilradical's answer to Kourovka 12.6 (Lean proof recorded by them)
target: nilradical-kourovka-12-6
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K126.busetto_negative` in `Kourovka/Problem126/K126/Theorem.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem126/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement says `Group.FG G`, `IsPGroup 7 H`, `H.normalCore = ⊥`, equality of the set products `H * X` and `X * H` for all subgroups `X`, and that the quotient of `G` by the centralizer of the normal closure of `H` is not a 7-group. These are the three points of the claim. Everything about solubility and orders is from the sketch and is marked so.
