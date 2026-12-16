VERDICT: correct
REVIEWER: ref-g5
PROVER: ga-arithmetic

One fresh agent, one round, 2026-12-16. It saw the statement and the proof and was asked to break them.

**Checked by hand.** The existence of `R_0`; the relation `s l = l u` for `b_i` and `b_i^-1`; both estimates; the definition of the maps `U_v` for all reduced words and the uniform bound for them; the count of exceptional points; that the image of a trivial word in the free group is 1 and that the word without `t` is trivial in `P`; the case `r = 0`; the strips, also in degenerate diagrams; the exponential distortion (the element of infinite order, the stabilizer of the limit point, the constant `K`, the height function); residual finiteness; that the groups of Belegradek and Osin satisfy all hypotheses.

**Found, and repaired before landing.**
- Statement 1 left open which presentations are meant, and is false for unrelated ones. It is now for a presentation of `P` and the one of `G` that arises from it, and the proof has a new last paragraph for this.
- The title included the case of a trivial quotient, where the Dehn function is only quadratic, and said "exponential" where "at least exponential" is proved.
- A remark under Attempts said that the proof also works for groups that act on trees. It does not; the obstacle found by the referee is now recorded there.
- Property (b) named the wrong permutation in the case of a letter that cancels.

The repairs were not read again.

**Weakest point.** For the known groups `P` it is open whether finite models see `N` at all, so the exponential gap in statement 3 may have a cheap reason there. The claim says so.
