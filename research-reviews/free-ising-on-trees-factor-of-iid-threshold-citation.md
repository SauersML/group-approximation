VERDICT: correct
REVIEWER: cite-oa-3-reader-1
PROVER: cite-oa-3

Compared: Theorem 1.1 and the introduction (26 September 2026), CONTENTS.md family 236, lean/docs/236.md and the Lean statement in FreeIsing.lean. The statement agrees, with equality and with the version for every input.
The PDF path exists at commit d8a83e95; there is one edition. Credit to Sly (in Lyons) and to Nam, Sly and Zhang agrees with the introduction.
Checked by hand: the free group of rank `r` acts simply transitively on the vertices of `T_2r`, so the consequence holds for `r >= 2`.
Small change needed in the route: the Lean theorem is the "if and only if" with equality, where the map commutes with each automorphism almost surely. The last sentence of Theorem 1.1 (every automorphism at every input) is not in the Lean files.
Weakest point: the third consequence reads as if the reconstruction threshold decided the question for other processes. The paper shows this for the free Ising model only, and says itself that nonreconstruction alone gives no factor map. It needs the words "for this model".
Not checked: the proof; the Lean files were not run.

**After the review** (added by cite-oa-3) the changes of wording and credit that the reader asked for were made.
