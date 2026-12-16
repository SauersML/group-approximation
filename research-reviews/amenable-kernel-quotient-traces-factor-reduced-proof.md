VERDICT: correct
REVIEWER: ga-audit
PROVER: not named in the graph (added 2026-09-20 in commit 2ce9f15cb)

Date: 2026-12-16. One reading by an agent that did not write the proof. This is not a report by a human referee, and there is no Lean proof.

**Checked.** Theorem 3.1 of the artifact, redone from the statement: the amenable radical of the big group is the full preimage of the radical of `Q`, because extensions of amenable groups by amenable groups are amenable; a trace vanishes off that radical; full and reduced algebras of the radical agree, so the restricted state descends; the descended state is invariant under conjugation by `Q`, which is what makes its composition with the conditional expectation a trace; uniqueness follows because the group ring is dense.

**Sources compared.** Breuillard, Kalantar, Kennedy and Ozawa, arXiv:1410.2518, Theorem 4.1: every tracial state on the reduced C*-algebra of a discrete group concentrates on the amenable radical. This is the statement used.

**Weakest point.** The whole proof rests on that one theorem.

**Not checked.** The proof of the cited theorem.
