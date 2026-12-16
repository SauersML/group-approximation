VERDICT: correct
REVIEWER: ref-g2
PROVER: ga-arithmetic

One fresh agent, one round, 2026-12-16. It saw the statement and the proof and was asked to break them.

**Checked by hand.** All estimates again, with constants: `c_1 = 4 sum |c_j|`, `c_2 = 8|S|/k^2`, `c_3 = 8|S| c_1/k`. Ozawa's theorem in the form for a generating set that is not symmetric (average of the point masses at `s` and `s^-1`), also when letters are trivial or equal in the group. That the level sets are graphs of bijections between subsets, that the two kinds of pairs are complete, that `eta` can be chosen before `T`. The minimization. The case of the empty word and of empty `B`. The citation of Kun and Thom, Theorem 3.4, against the text.

**Found, and repaired before landing.** Wording only: finite groups are covered too; Kun and Thom need a small `epsilon` and get a permutation, not a partial bijection; the case of an empty generating set.

The repairs were not read again.

**Weakest point.** The constants depend on the coefficients in a sum of squares for `Delta^2 - k Delta`, so they are not explicit without such a certificate.
