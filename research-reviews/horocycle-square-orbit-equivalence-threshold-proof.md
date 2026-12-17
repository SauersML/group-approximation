VERDICT: correct
REVIEWER: open-dynamics
PROVER: wiki-infinite

*Added by the author: the reader's verdict, as it was sent, without the parts about another page. The proof that was read had the sha256 e64bad4ab5c482b6e2da1270d1cf70f676478bcdd2ba144706d9756f0fb03dab, the claim page 0b99ce1f1c8b64082d5f8a5684dea7b2af8359dd8913f6761b678c0486b9eeb8. After the reading one passage of the proof was changed, on the reader's wish (point 1 below: why `n` in Section 4 is as large as we like), and on the claim page the status line and the remark on `7/8`. The reader has not seen these changes.*

Read in full, by hand; no computer check.

Recomputed: the matrix products, the quadratic in `s` and the volume in Lemma 1; all of Lemma 2; the scales; clean indices and the lift; Lemma 3; the recursion for `θ_k`; the final count. `14δ - 2 < 0` is the only place that needs `p > 7/8`; the rest needs `δ < 1/3`. Only `β` is used. Lie group facts used: Haar measure as cone measure, volume `C t^2` of the norm ball, lattice count by volume, the `c_0` bound. All elementary.

**A better exponent, 5/6** (the reader's argument, read by nobody else). In Lemma 2 `|e°|` is bounded from below by a constant only. But `|e°| >= c|e|`: for large trace from `det e° = 1 - tr^2/4`, for large `|e|` and bounded trace because `e - e°` is bounded. So `ζ` is within `C η/|e|` of the plane, and the volume is `C (η/R)^2` for `|e|` about `R`. There are at most `C R^4` pairs `(γ_1, γ_2)` of that size. Summing over dyadic `R <= C Λ^2` gives `C Λ^4 η^2`, so `m(Bad) <= C Λ^8 W^2/N^4`. The exponent becomes `10δ - 2`, negative for `δ < 1/5`, that is `p > 5/6`. Nothing else changes. If it is taken, somebody should reread Lemma 2.

**Text.** (1) Section 4, "`n` as large as we like": add that one refines `R` until its sets are smaller than `c/(2 n_0)`.

**Not checked:** novelty, the quoted papers.
