---
rg: 2
id: nilradical-kourovka-21-68-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.68 (Lean proof recorded by them)
target: nilradical-kourovka-21-68
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka.P21_68.not_notebookStatement` in `Kourovka/Problems/P21_68/Solution.lean`, github.com/alunik/kourovka-lean at commit `5a6b2c18e326b7b0281f00b64cade629acbfe1f5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/5a6b2c18e326b7b0281f00b64cade629acbfe1f5/docs/nilradical-v0-verification/README.md) (16 September 2026, strict check of Nilradical v0) reports fresh compilation, a comparison with a frozen statement, the Lean kernel, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `IsSemiabelian` is the chain in point 1, with an abstract surjection from a semidirect product at each step. `IsMonomial` says that every simple object among the finite-dimensional complex representations is isomorphic to one induced from a homomorphism `L → ℂˣ` of a subgroup `L`. `not_notebookStatement` is the negation of "semi-abelian implies monomial" for all finite groups. `finrank_witnessRepresentation` has the degree 8.
