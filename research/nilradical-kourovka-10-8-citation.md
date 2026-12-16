---
rg: 2
id: nilradical-kourovka-10-8-citation
kind: route
title: Import Nilradical's answer to Kourovka 10.8 (Lean proof recorded by them)
target: nilradical-kourovka-10-8
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K108.kourovka_10_8` in `Kourovka/Problem108/Obstruction.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem108/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We also followed the proof sketch by hand, as far as the claim page gives it. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement gives one type `G` with a Hausdorff group topology. For every ring in the weak sense of Lean's `NonUnitalNonAssocRing` with `IsTopologicalRing` it says that no map with `f (g * h) = f g * f h` is an embedding of topological spaces. A ring with unit is a special case. The property of the central element is not in this statement; it is the lemma `K108.obstruction`, and the claim says so.
