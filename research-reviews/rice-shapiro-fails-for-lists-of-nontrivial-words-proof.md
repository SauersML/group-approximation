VERDICT: correct
REVIEWER: ga-lists-referee-1
PROVER: ga-boone-higman

One fresh reader, one round, then the changed places once more. In the first reading the reader found the theorem and its proof right and asked for repairs in the text around it.

Checked by hand: the set `S` and the number of its elements; both stopping rules of the machine; the groups `N_M`, `B_M`, the formulas (3) and (4) for both parities of `n`; that `B_n` has the property exactly if `n` is in `S`; residual finiteness; Section 4; the first remark. The statement was compared word by word with the printed Problem 40 in arXiv:2111.01190v2, and it answers the question.

Repaired after the reading: the page said that "the first guess" holds for lists of finite quotients, but only the corresponding rule with finite quotients does; the remark on finite quotients is about programs, not about bare lists; the theorem now says that groups with a decidable word problem are enough, because without this the printed question would have a cheap answer; ties in the definition of `n(e)`.

Not checked: Rauzy's thesis (2023), which could not be opened and which, by a search excerpt, has this case as an exercise; Friedberg's paper; the search for earlier answers. The reader's own test program did not run. The author's test program computed the words `u_k` in `B_odd`, `B_n` (`n <= 12`) and three finite quotients of each, with the stated results. No human expert has read the page.
