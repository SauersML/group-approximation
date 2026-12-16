---
rg: 2
id: nilradical-kourovka-21-99-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.99 (Lean proof recorded by them)
target: nilradical-kourovka-21-99
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka.P21_99.not_notebookStatement` in `Kourovka/Problems/P21_99/Solution.lean`, github.com/alunik/kourovka-lean at commit `65eafd745000fab01a7d73759f66fc9b88544efb`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/verification.md) (9 September 2026, Lean 4.34.0-rc2) reports a full build and an axiom audit with only `propext`, `Classical.choice`, `Quot.sound`. It names no comparison with a frozen statement and no second proof checker.

**What we did.** On 16 December 2026 we read their problem page in the repository, the general verification record and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `NotebookStatement` says: for every subgroup `G` of the permutations of a finite `Ω` that acts transitively and all `a ≠ b` there is a `g ∈ G` with `g • a = b` for which "there is exactly one fixed point" is false. The theorem is its negation. The Notebook writes the image of a point under `g` on the right and Lean on the left. The image is the same point, so this makes no difference here.
