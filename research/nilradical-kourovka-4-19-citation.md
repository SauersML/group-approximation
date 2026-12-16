---
rg: 2
id: nilradical-kourovka-4-19-citation
kind: route
title: Import Nilradical's answer to Kourovka 4.19 (Lean proof recorded by them)
target: nilradical-kourovka-4-19
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K419.kourovka_4_19` in `Kourovka/Problem419/K419/Theorem.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem419/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The theorem is a conjunction of four parts, in this order. `LF` and `LS` say that finitely generated subgroups are finite and soluble, `MLS` is maximality among locally soluble subgroups. Lean also proves that such maximal subgroups exist.
