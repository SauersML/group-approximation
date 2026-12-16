---
rg: 2
id: nilradical-kourovka-21-116-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.116 (Lean proof recorded by them)
target: nilradical-kourovka-21-116
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K21116.kourovka_21_116` in `Kourovka/Problem21116/K21116/Theorem.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem21116/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project. One agent of ours has read the proof in Lean, see "Status" on the claim page.

**From the Lean statement to the claim.** The tree is given by its boundary, the product of finite sets `X i` with at least two elements; vertices are finite prefixes. `Branch G` asks that every element preserves equality of prefixes in both directions, that `G` is transitive on prefixes of each length, and that the closure of all elements supported below one vertex of level `n` has finite index, for each `n`. The action is faithful because `G` is a group of permutations of the boundary. `NonzeroH2 G` gives a bounded function `c : G × G → R` that satisfies the cocycle identity and is not the coboundary of a bounded function.
