---
rg: 2
id: nilradical-kourovka-15-37-citation
kind: route
title: Import Nilradical's answer to Kourovka 15.37 (Lean proof recorded by them)
target: nilradical-kourovka-15-37
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1537.notebook_15_37` in `Kourovka/Problem1537/K1537/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1537/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `MC` is the minimum condition for centralizers of arbitrary subsets, `Invar` and `Engel` are the two conditions on `X`; the number of commutators is chosen after `x` and `y`. `LN` is local nilpotence. `Hyper` says: for every proper subgroup `J` of `⟨X⟩` there is an `x` outside `J` that normalizes `J` and has all commutators with `⟨X⟩` in `J`. This is the same as hypercentral: if it holds, take for `J` the last term of the upper central series, continued transfinitely; conversely take `x` outside `J` in the first term of this series that is not contained in `J`.
