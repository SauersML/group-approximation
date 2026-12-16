VERDICT: correct
REVIEWER: ga-audit
PROVER: not named in the graph (added 2026-08-26 in commit 0d9038563)

Date: 2026-12-16. One reading by an agent that did not write the proof. This is not a report by a human referee, and there is no Lean proof.

**Checked.** The proof in the claim body. For three generators: the Reidemeister-Schreier computation of the kernel and the embedding in `F_2 x F_2`, which is residually finite. For two generators: that the group is an HNN extension of `F_2` along the swap restricted to a normal closure; that a finite-index subgroup invariant under the swap can be chosen inside any given one; and that in the resulting finite HNN quotients a Britton-reduced word stays reduced, so it survives in a residually finite group.

**Weakest point.** The two-generator case needs the filtration to be invariant under the swap and to separate the edge subgroup at the same time; the choice of a characteristic subgroup does both.

**Not checked.** No computer check of the presentations.
