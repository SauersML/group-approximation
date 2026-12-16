---
rg: 2
id: nilradical-kourovka-18-28-citation
kind: route
title: Import Nilradical's answer to Kourovka 18.28 (Lean proof recorded by them)
target: nilradical-kourovka-18-28
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1828.kourovka_18_28`, `K1828.single_of_identities`, `K1828.noChain` in `Kourovka/Problem1828/K1828/Theorem.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem1828/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `IsFormation` allows the empty class, and `kourovka_18_28` says that `C` has one generator if and only if it is not empty. `models G` is the class of finite groups that satisfy all identities of `G`; `single_of_identities` is point 2 and `noChain` is point 3. The remark on infinitely many subformations is from the sketch, where it is credited to Burichenko.
