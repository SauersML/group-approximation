VERDICT: correct
REVIEWER: field-map-referee-5-and-6
PROVER: field-map

**What was checked.** Two independent fresh agents, called referee A and referee B below, read the proof on 2026-12-15. Both saw only the definition, the theorem and the proof. They were asked to find errors and were not told the
prover's opinion.

- Referee A went through every step of Sections 1 to 7 and derived it again by hand. This covers both directions of Lemma 1, the four short arguments
  of Section 2, the wreath product conventions and the limit in Section 3, the count of good points in Section 4, the closed subgroups and the
  double coset space in Section 5, the cocycle in Section 6, and the retraction and the intersection of the `K_i` in Section 7. Verdict: correct
  with minor fixes.
- Referee B tried to refute the statement and then read the proof. It compared the theorem with the known nonsofic groups (Kun--Thom), with Glebsky's
  extension theorem and with the open conjecture of Alekseev--Bradford; tested the lemmas on `Z^` with `M = Z` and with `M` the direct sum of the `Z_l`, on
  infinite products, and on degenerate cases. Verdict: survives.
- Both ran scripts of about a second on finite groups: `dim J` in Lemma 2 for `S_3` and `S_4`, the formulas of Section 3, and the orders of the first
  quotients `H_i` in Section 7 for several amalgams. All agreed with the proof. This is evidence for the conventions, not part of the proof.

**Fixes.** One wrong theorem number for Glebsky--Rivera, and about ten places where the text was ambiguous or skipped a short check. All were applied.
Referee A also found a slip in the published proof of the cited theorem, in the case of a trivial `N`, with an easy repair. The citation was then
replaced by a direct argument ("Groups in `S` are weakly sofic", Section 2).

**Second reading.** Referee A compared the revised text with the first version and checked every changed passage. It found the new argument correct
and asked for six text fixes: a missing step from finite subsets of `F` to finite subsets of `H`, a more exact description of Glebsky's proof, and
wording. All were applied as given. The prover then added one sentence at the end of Section 4 that credits Holt--Rees. The final text was not read a third time.

**Weakest point.** The scope. The theorem is about the class `S`, and it is not known whether `S` contains all weakly sofic groups. In the proof, the
delicate steps are the third item in Lemma 2, which needs that `M` is closure-closed, and the limit in Section 3, which works because the identity (*)
is fixed before the functions vary.

**Not checked.** The proofs of Kun--Thom and of Glebsky's paper. Standard facts on Bass--Serre trees, fundamental groups of graphs, residual finiteness
of free groups, and Krasner--Kaloujnine were used as known. Novelty was searched for only briefly.
