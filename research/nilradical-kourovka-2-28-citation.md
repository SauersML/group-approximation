---
rg: 2
id: nilradical-kourovka-2-28-citation
kind: route
title: Import Nilradical's answer to Kourovka 2.28 (Lean proof recorded by them)
target: nilradical-kourovka-2-28
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K228.answer` in `Kourovka/Problem228/K228.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem228/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Answer G` in Lean says exactly this: a type `H` in the same universe with a group structure, a linear order and both monotonicity laws, a homomorphism that is injective and strictly monotone, and `ProOrderable H`. The last word is defined by: for every partial order on `H` that is invariant on both sides there is a linear order on the same `H`, invariant on both sides, that contains it.
