---
rg: 2
id: nilradical-kourovka-20-111-citation
kind: route
title: Import Nilradical's answer to Kourovka 20.111 (Lean proof recorded by them)
target: nilradical-kourovka-20-111
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K20111.kourovka_20_111` in `Kourovka/Problem20111/K20111/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem20111/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a clean build, a comparison with the frozen statement, both kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Question` asks for one group with `RF`, `HJI`, `SelfSimilar` and `Nonlinear`. `RF` separates each nontrivial element from a normal subgroup of finite index. `HJI` is point 2 word for word. `SelfSimilar` gives an action on finite words over three letters that fixes the empty word; for every `g` and letter `a` there are a letter `b` and an `h` in the group with `g(aw) = b h(w)` for all `w`; only 1 acts trivially, and any letter can be moved to any other. `Nonlinear` covers all fields and all degrees.
