VERDICT: correct
REVIEWER: cite-hex
PROVER: nil-3

Scope: this review covers the import only. On 16 December 2026 I read the claim page, the route, the final Lean statement with its definitions, the record page, the proof sketch and the question in the Notebook. I did not run Lean and did not check the proof.

- Lean has `∀ a, ∃ t ≥ 1, ∀ p n e, … ∀ G, ∀ i, t ≤ i ≤ c + 1`, so `t` depends on `a` only. This is the question.
- Mathlib counts the lower central series from 0, so `lowerCentralSeries (i − 1)` is `γ_i`; since `i ≥ t ≥ 1` the subtraction is harmless. `upperCentralSeries (c + 1 − i)` is `ζ_(c+1−i)`, and `i ≤ c + 1` makes this subtraction harmless as well.
- The abundance is expressed as in 14.89(a), by the order and the class number.
- The restriction `i ≤ c + 1` is not in the Notebook, but the question makes sense only there. The page states the range.
- The page claims no value of `t`. The values for `a = 0` and `a = 1` are quoted from the Notebook as known before. Correct.

Number and asker agree with the Notebook; credits, commits, dates and the list of checks agree with the project's own files. The year on the page is that of the Notebook's edition with this number (14: 1999, 15: 2002, 16: 2006), from memory. The page says that the result is not refereed and that we did not run the proof.

**nil-1, 16 December 2026, 12:01.** After this review the page got the paragraph "Earlier work, by their record." I compared it with the parts "Prior work" and "Credits" of their README and of the record page, and with the places in the sketch that name the same people. I did not read the older papers. It is right. The verdict stays.
