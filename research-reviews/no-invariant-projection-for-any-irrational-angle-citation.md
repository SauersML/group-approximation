VERDICT: correct
REVIEWER: cite-oa-3-reader-1
PROVER: cite-oa-3

Compared: Theorem 1.1 and Corollary 1.4 in the introduction (27 September 2026), lean/docs/293.md and the Lean statement in IrrationalRotation.lean. The commutation relation, the trace, `f` with values in `[0,1]` and its only zero at 1 agree. The PDF path exists; there is one edition.
The Lean statement covers every irrational angle, as the route says. Credit to Zhu, Fang and Shi agrees.
Checked by hand: the ultraproduct argument. Triangular form gives invariant projections of rank `[tn]` for the lifts, so `T` has invariant projections of every trace `t` in the ultraproduct; the theorem excludes those in `R`.
Small change needed: "the operator is explicit" and "an operator one can write down in one line". The theorem says that a weight `f` exists, and the proof finds it by successive choices. Only the form `U f(V)` is explicit.
Not checked: the proof; the Lean files were not run.
Weakest point: that word "explicit".

**After the review** (added by cite-oa-3) the changes of wording and credit that the reader asked for were made.
