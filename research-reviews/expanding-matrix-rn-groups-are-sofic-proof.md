VERDICT: correct
REVIEWER: ga-positive-zr-referee-1
PROVER: ga-positive

Two fresh agents saw only the statement and the proof, worked separately, and were asked to break them. Both found the theorem and
the proof correct. This is a review by agents, not by a human expert, and nothing is formalized.

**Referee 1, by hand.** Re-derived every formula of Sections 0 to 4: the cocycle rules, `|I_g| = |I|`, the action on positions and its
passage to the finite torus, the fundamental domain, compatibility of the child map with relabeling, freeness of the relabeling action, and
Lemmas 1 to 4 with every case. Checked in Section 5 that density gives condition (b) in all three cases, that the order of the parameters is
not circular, that unread pointers stay uniform, and that all error terms tend to 0 together. Asked whether the proof proves too much: for
Brin's 2V it fails at Section 0, because the set of addresses outside the domain of an element can be infinite; for self-similar groups that are
not amenable it fails at Section 2.

**Referee 2, with an independent program** written from the proof text only, for the matrices `2`, `-2`, `3`, `[[1,-1],[1,1]]`, `[[0,2],[1,0]]`,
`2I`, `[[2,1],[0,2]]` and standard and non-standard digit sets. No failures in 8,198 states for Lemma 1, 7,569 cases for Lemma 2, 14,046 for Lemma 3 and 3,848 for
Lemma 4. Without room, without admissibility and without tree-likeness failures of Lemma 2 appear. Limits: in 6,514 of the Lemma 2 cases the depth `D` was lowered from `6C` to
what the given elements need, 999 of the other 1,055 have `C = 1`, only 37 have `d = 4`, and the parameters of Section 5 are too large to run.
Sections 5 and 6 were checked by hand.

**Corrections after the review.** Both referees found that the statement gave the activity of a unit translation as exactly `2^m`, which is true only for the
digits `{0,1}^2`; it now says at least `2^m`, with a reason. Also changed: the range of `b` in the special case, the relation to the
soficity of `V`, the condition `ell >= C_0`, and the reason for `1.z = z`.
Referee 1 then rechecked every changed sentence, by hand and partly by machine, and found all of them right. It suggested four wording
changes, which were made afterwards: `r = 1` is already covered by the activity theorem, the relation to the soficity of `V`, the scope of the
literature search, and "identity on the outer cells" in Section 6.
