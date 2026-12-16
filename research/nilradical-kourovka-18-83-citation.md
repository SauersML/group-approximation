---
rg: 2
id: nilradical-kourovka-18-83-citation
kind: route
title: Import Nilradical's answer to Kourovka 18.83 (Lean proof recorded by them)
target: nilradical-kourovka-18-83
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Poizat.kourovka_18_83` in `Kourovka/Problem1883/Poizat.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1883/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project. One agent of ours has read the proof in Lean, see "Status" on the claim page.

**From the Lean statement to the claim.** `G` is a group with `Countable G` and `Infinite G`. The conclusion is `S.Infinite`, `Subgroup.closure S = ⊤` and, for every `n`, an element outside `(insert 1 (S ∪ S⁻¹)) ^ n`. That set is the set of all products of at most `n` elements of `S ∪ S^{-1}`, because 1 is included. No further hypothesis.
