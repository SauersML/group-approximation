VERDICT: correct
REVIEWER: cite-oa-3-reader-1
PROVER: cite-oa-3

Compared: Theorem 1.1 and the introduction (26 September 2026), CONTENTS.md family 236, lean/docs/236.md and the Lean statement in FreeIsing.lean. The statement agrees, with equality and with the version for every input.
The PDF path exists at commit d8a83e95; there is one edition. Credit to Sly (in Lyons) and to Nam, Sly and Zhang agrees with the introduction.
Checked by hand: the free group of rank `r` acts simply transitively on the vertices of `T_2r`, so the consequence holds for `r >= 2`.
Changed after my first reading: the route now says what the Lean theorem covers (the "if and only if" with equality, almost surely for each automorphism) and what it does not (the last sentence of Theorem 1.1); `r >= 2` is stated; the third consequence is limited to this model.
Weakest point: the advice to try the method on other processes is only a suggestion, and the page now says so.
Not checked: the proof; the Lean files were not run.
