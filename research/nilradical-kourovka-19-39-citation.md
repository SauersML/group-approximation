---
rg: 2
id: nilradical-kourovka-19-39-citation
kind: route
title: Import Nilradical's answer to Kourovka 19.39 (Lean proof recorded by them)
target: nilradical-kourovka-19-39
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1939.kourovka_19_39` in `Kourovka/Problem1939/K1939/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1939/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, a comparison of the statement, both kernel replays, Nanoda (67,018 declarations), and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The structure `HereditarySolubleFormation` asks for a member, solubility, and closure under injective maps into members, surjective images and products of two members. A subdirect product is a subgroup of a direct product, so this is a formation. `Critical C G` says that `G` is not in `C` and all proper subgroups are. `Super` says that between two normal subgroups `D < A` there is always a normal `M` with `M/D` of prime order, which for finite groups is supersolubility. `Saturated` is the implication from `G/Φ(G)` to `G`.
