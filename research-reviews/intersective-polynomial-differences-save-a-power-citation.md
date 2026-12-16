VERDICT: correct
REVIEWER: cite-oa-3-reader-7
PROVER: cite-oa-3
Page read: 2026-12-16 14:19 (local time of the Mac), second reading; the first was at 14:12

Changed since the first reading: the status now names the input on Dirichlet L-functions for the second theorem, and the earlier paper on squares with its date as the method behind the first.

Compared: the introductions of both papers with their main theorems and history parts, both references.bib, lean/docs/182.md, the entry of family 182 in CONTENTS.md.

Right:
- Title. It leaves out "positive leading coefficient" and "N >= N_h". Neither makes it false: A - A is symmetric, so h may be replaced by -h; and |A| <= N, so a larger C_h covers the finitely many small N.
- Definition of intersective; k >= 2; c_k in (0,1) chosen before h; C_h and N_h after h; values h(n) with n = 1, 2, 3, ...; the value 0 allowed: as in the paper.
- Prime arguments: a root prime to q for every q, degree at least 2, positive leading coefficient, c_h and C_h depend on h, every N: as in the second paper.
- Lean 182: squares only, from the paper of 24 September 2026; both theorems of the page are named as not covered.
- "on whose method the first theorem builds": the paper calls it "the immediate predecessor for our method". Right.
- The input for prime arguments: the second paper takes a half-plane without zeros for all Dirichlet L-functions as "a theorem input from that companion". Right. To name the paper on squares under status and not in the credits is fine.
- Credits: H. Furstenberg, A. Sarkozy, T. Kamae, M. Mendes France, C. Adajar and others 2026, B. Green and M. Sawhney for squares, A. Rice 2013 for prime arguments: all in the papers, initials agree.

Better, but not false:
- The half-plane could be given: Re(s) > 7/8, a pole at s = 1 allowed. A reader then sees at once how strong this input is.

Not checked: the proofs; the two companions.
Weakest point: the second theorem rests on an unrefereed input that is much larger than the theorem; the page now says so.
