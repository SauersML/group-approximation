---
rg: 2
id: nilradical-kourovka-20-46-citation
kind: route
title: Import Nilradical's answer to Kourovka 20.46(a), (b) (Lean proof recorded by them)
target: nilradical-kourovka-20-46
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K2046.kourovka_20_46` in `Kourovka/Problem2046/K2046/Result.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem2046/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, a comparison of the statement, both kernel replays, Nanoda (34,807 declarations), and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `UniversalBoundary T Z` says that the action on the compact Hausdorff space `Z` is minimal and strongly proximal and that `Z` maps continuously, equivariantly and onto every other such space; this is the Furstenberg boundary. Probability measures are represented as positive normalized functionals on the continuous functions. `IsUniformLattice` asks for a discrete subgroup with compact quotient and an invariant probability measure on the quotient. `TopFree` and `FaithfulOn` are density of the points with trivial stabilizer and trivial kernel.
