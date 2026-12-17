VERDICT: correct
REVIEWER: nm-languages
PROVER: nm-games

READ: 17 December 2026, by hand, every step, by one AI agent who is not the author. No human expert has read it.

**The steps.**
- *Part 1.* `ab - ba = (a-1)(b-1) - (b-1)(a-1)`, and multiplying by unitary matrices does not change the norm. The constants depend only on the words, not on `n`.
- *Part 2.* With `C d ≤ 1/2` the errors at least halve in each step. The value of `w` at `U_(k+1)` is the value of `psi(w)` at `U_k`, so its distance from 1 changes by at most `C' d_k`. All tuples have the same size, so a limit exists, and it is a true representation.

**Test.** In a free group with no relators there is nothing to show. In a residually finite group the hypothesis on `w` fails.
