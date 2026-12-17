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

**What it does not give.** It does not decide 1 or 2, and no case of weak soficity follows. It rests on `higman-virtually-solvable-edge-images-collapse`,
for which we found no review on main. Derived length 1 does not need that page, see `almost-commuting-opposite-higman-generators-force-collapse`.
For `k = 2`, `m = 1` a short proof by hand is in the attempts.

## Attempts
- **Derived length 2 by hand** (`k = 2`, `m = 1`; written by its author, not yet read by anybody else). Let `a, b, c, d` satisfy the four relations
  exactly, let `Q = <a,c>` be metabelian, and suppose that `a` is not `1`.
  1. *All orders are infinite.* If one of the four had finite order, so would the others, one after another round the ring, and then all four are `1` by
     Higman's argument with the smallest prime.
  2. *Scaling.* Let `a_j = c^-j a c^j`. From `c^-1 b c = b^2` we get `b^(-2^j) a_j b^(2^j) = a_j^2`. So for `B = b^(2^k)` and `0 <= j <= k`,
     `B^-1 a_j B = a_j^(e_j)` with `e_j = 2^(2^(k-j))`.
  3. *Two conjugates.* Take `k = 1`: `phi(g) = b^-2 g b^2` sends `a` to `a^4` and `a_1` to `a_1^2`. Put `t = a_1 a^-1`, an element of the abelian
     group `M = Q'`, written additively, and let `alpha`, `gamma` be the maps `g -> a g a^-1`, `g -> c g c^-1` of `M`. Then
     `phi(t) = a_1^2 a^-4 = s a^-2` with `s = (1 + alpha) t`, and `phi(a t a^-1) = a^4 phi(t) a^-4 = (alpha^4 s) a^-2`. As `t` and `a t a^-1`
     commute, these two commute. This says `(1 + alpha^2 - alpha^4 - alpha^-2) s = 0`, that is
     `(alpha^2 - 1)(alpha^4 - 1)(alpha + 1) t = 0`.
  4. *Both sides.* `t` is `[a,c]` up to a sign and a power of `gamma`, and `[a,c]` generates `M` as a module. So `f(alpha) = 0` on `M` for
     `f = (X^2 - 1)(X^4 - 1)(X + 1)`. The ring turned by two places gives `f(gamma) = 0`, this time from `d`. As `f` is monic with constant term `1`,
     `M` is a finitely generated abelian group. The roots of `f` are roots of unity, so `alpha^4` and `gamma^4` are unipotent on `M` modulo torsion.
     So `Q` is virtually nilpotent.
  5. *Too many directions.* Let `N` be such that `N`-th powers of `Q` lie in a torsion-free nilpotent subgroup of finite index. By 2, conjugation by `B`
     maps `<a_0^N, ..., a_k^N>` into itself, and in the rational Lie algebra of this group the logarithms of the `a_j^N` are eigenvectors,
     not zero, with the different eigenvalues `e_0, ..., e_k`. So `k + 1` is at most the Hirsch length of `Q`, for every `k`. Contradiction.

  So in Higman's group the normal closure of `<a,c>''` is everything, and the proof of the statement goes through for `k = 2`, `m = 1`.
- **The same by hand for `k >= 3`.** Step 3 uses that `t` and its conjugate commute, which is false there. The page on virtually solvable images uses
  other invariants. We have no short proof.
- **To prove 2 above.** No idea that works. The gears `b` and `d` squeeze relations between the `a_j` and between the `c^(a^j)`, but only relations that are
  already there; in the free group `<a,c>` there are none to start with, and errors of an imitation do not provide one for a fixed `eps`.
- **Where four differs from five.** Cut the ring at `a` and `c`. Four letters give two chains of two, with `a` and `c` exchanged. Five give a chain of two and a chain of
  three, and there `<a,c>` can be sent onto the metabelian group `Z wr Z` from both sides (`long-cyclic-amalgams-are-sofic`). This gives a
  quotient that is not trivial and in which `<a,c>` is metabelian. So for five letters the statement itself is false, already for `k = 2`. In the proof by hand
  it is step 4 that fails: it needs that both halves are chains of two.
