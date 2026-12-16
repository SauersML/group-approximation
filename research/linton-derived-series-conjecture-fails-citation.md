---
rg: 2
id: linton-derived-series-conjecture-fails-citation
kind: route
title: "Import Le's disproof of Linton's conjecture (Lean proof recorded by the author, not run by us)"
target: linton-derived-series-conjecture-fails
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `LNB2501C273.main_target` in `Challenge.lean` and `Solution.lean`, github.com/linh-math-proofs/linton-nybergbrodda-2501-18306-c273 at commit `6f8c152e60fae569780afee9a278aecaa4da254b`. In `Solution.lean` the constant `answer` is `false`, so `main_target` reads `¬ DerivedSeriesConjecture`.

**From the Lean statement to the claim.** `DerivedSeriesConjecture` says: for every type `α` and every `w : FreeGroup α` there is `r` with `r⁻¹ * w ∈ [<<r>>, <<r>>]`, with `G^(ω)` equal to the normal closure of the image of `r` in `G = PresentedGroup {w}`, and with `G^(ω+1) = G^(ω)`. `G^(ω)` is the infimum of Mathlib's `derivedSeries G n`. This is the printed conjecture for free groups of any rank. The counterexamples themselves are not part of the Lean statement; the claim lists them under "In the paper".
