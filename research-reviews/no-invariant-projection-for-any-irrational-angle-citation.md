VERDICT: correct
REVIEWER: cite-oa-3-reader-1
PROVER: cite-oa-3

Compared: Theorem 1.1 and Corollary 1.4 in the introduction (27 September 2026), lean/docs/293.md and the Lean statement in IrrationalRotation.lean. The commutation relation, the trace, `f` with values in `[0,1]` and its only zero at 1 agree. The PDF path exists; there is one edition.
The Lean statement covers every irrational angle, as the route says. Credit to Zhu, Fang and Shi agrees.
Checked by hand: the ultraproduct argument. Triangular form gives invariant projections of rank `[tn]` for the lifts, so `T` has invariant projections of every trace `t` in the ultraproduct; the theorem excludes those in `R`.
Changed after my first reading: the operator is no longer called explicit. The page now says that it has the form `U f(V)` and that `f` is shown to exist by successive choices, which agrees with the source.
Not checked: the proof; the Lean files were not run.
Weakest point: none left in substance.
