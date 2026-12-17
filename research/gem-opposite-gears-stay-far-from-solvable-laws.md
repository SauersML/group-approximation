---
rg: 2
id: gem-opposite-gears-stay-far-from-solvable-laws
kind: claim
title: For every bi-invariant distance, if two opposite gears of Higman's ring of four almost satisfy finitely many words of some derived length, then all four gears are almost trivial
distinct_from:
  almost-commuting-opposite-higman-generators-force-collapse: that is derived length 1 (a and c almost commute), with explicit constants and an elementary proof; this is every derived length, without explicit constants.
  higman-virtually-solvable-edge-images-collapse: that is the exact statement about quotients of the group; this is what it says about four elements that satisfy the relations only up to errors, in any group with a bi-invariant distance.
  gem-four-gears-in-large-matrices-collapse: that is open and has no condition on a and c; this needs one, and shows that the open statement is equivalent to it.
---

**Notation.** Four elements `a, b, c, d` of a group have the *errors*
`(b^-1 a b) a^-2`, `(c^-1 b c) b^-2`, `(d^-1 c d) c^-2`, `(a^-1 d a) d^-2`. A *length* is `l(g) = dist(g, 1)` for a bi-invariant
distance: `l(gh) <= l(g) + l(h)`, `l(g^-1) = l(g)`, `l(h^-1 g h) = l(g)`. Examples: the share of cards that a shuffle moves, and
`rank(g - 1)/n` for `g` in `GL_n(F)`. For `k, m >= 1` let `D(k,m)` be the `k`-th derived subgroup of the free group on `x^m, y^m`.

**Statement.** For all `k, m >= 1` there are finitely many words `w_1, ..., w_r` in `D(k,m)` and a number `C` such that, for all `a, b, c, d`
in any group with any bi-invariant length `l`,

`max(l(a), l(b), l(c), l(d)) <= C ( max of l over the four errors + max_i l(w_i(a,c)) )`.

The words and `C` depend on `k` and `m` only, not on the group and not on the length.

**Reading.** In an imitation of a nontrivial quotient of Higman's group by finite groups, whatever the ruler, `a` and `c` do not only fail to
commute. For each `k` and `m` one of finitely many words of `D(k,m)` stays away from `1` by a fixed amount.

**What it does to the open question.** The following are equivalent.
1. `gem-four-gears-in-large-matrices-collapse`.
2. There are `k, m` such that for every `w` in `D(k,m)` and every `delta > 0` there is `eps > 0` with: if the four errors of `a, b, c, d` in
   `GL_n(F)`, `F` finite, have `rank(e - 1) <= eps n`, then `rank(w(a,c) - 1) <= delta n`.

From 1 to 2: `w(a,c)` is a product of a fixed number of letters `a, c` and their inverses, and these have small length. From 2 to 1: the statement
above, applied to finitely many words. The same equivalence holds for shuffles. So to make four gears collapse it is enough to show that opposite
gears almost satisfy one solvable law, of any derived length that one likes.

**What it does not give.** It does not decide 1 or 2, and no case of weak soficity follows. It rests on part 1 of
`higman-virtually-solvable-edge-images-collapse`, whose proof has a review on main. Derived length 1 does not need that page, see `almost-commuting-opposite-higman-generators-force-collapse`.
For `k = 2`, `m = 1` there is a proof by hand that quotes nothing, `gem-opposite-gears-are-never-almost-metabelian`.

## Attempts
- **Derived length 2 by hand** (`k = 2`, `m = 1`). Done, and now a page of its own: `gem-opposite-gears-are-never-almost-metabelian`. Each half of the ring
  gives a polynomial equation for conjugation by one of the two gears. So `<a,c>` would be virtually nilpotent, and it has too many eigenvalues for that.
- **The same by hand for `k >= 3`.** Step 3 of that proof uses that `t` and its conjugate commute, which is false there. The page on virtually solvable images uses
  other invariants. We have no short proof.
- **To prove 2 above.** No idea that works. The gears `b` and `d` squeeze relations between the `a_j` and between the `c^(a^j)`, but only relations that are
  already there; in the free group `<a,c>` there are none to start with, and errors of an imitation do not provide one for a fixed `eps`.
- **Where four differs from five.** Cut the ring at `a` and `c`. Four letters give two chains of two, with `a` and `c` exchanged. Five give a chain of two and a chain of
  three, and there `<a,c>` can be sent onto the metabelian group `Z wr Z` from both sides (`long-cyclic-amalgams-are-sofic`). This gives a
  quotient that is not trivial and in which `<a,c>` is metabelian. So for five letters the statement itself is false, already for `k = 2`. In the proof by hand
  it is step 4 that fails: it needs that both halves are chains of two.
