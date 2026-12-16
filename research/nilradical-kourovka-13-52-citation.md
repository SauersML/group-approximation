---
rg: 2
id: nilradical-kourovka-13-52-citation
kind: route
title: Import Nilradical's answer to Kourovka 13.52 (Lean proof recorded by them)
target: nilradical-kourovka-13-52
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1352.kourovka_13_52` in `Kourovka/Problem1352/K1352/Theorem.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem1352/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is the definition `Kourovka1352` of the project, which we read. It takes a finite abelian group and a family of finite presentations, each realized by terms of the group, whose disjoint union interprets all identities of the group and of which no proper subfamily does. It gives an injection of the index set of the family into a set with two elements. That these families are the bases in the sense of the Notebook is Smirnov's criterion (Algebra i Logika 38, 1999, section 7, as cited in the Lean file). This step from Lean to the claim is a cited theorem; it is not proved in Lean and we have not read Smirnov's paper.
