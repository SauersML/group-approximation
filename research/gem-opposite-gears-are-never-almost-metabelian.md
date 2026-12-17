---
rg: 2
id: gem-opposite-gears-are-never-almost-metabelian
kind: claim
title: For every bi-invariant distance, if two opposite gears of Higman's ring of four almost satisfy finitely many words of the second derived group, then all four gears are almost trivial
distinct_from:
  almost-commuting-opposite-higman-generators-force-collapse: that is derived length 1 (a and c almost commute), with explicit constants; this is derived length 2, without explicit constants.
  virtually-metabelian-edge-images-collapse-higman-quotients: that is the exact statement about quotients, also for powers of a and c; this allows errors, only treats a and c themselves, and its proof quotes no other page.
  gem-opposite-gears-stay-far-from-solvable-laws: that is every derived length, and rests on a longer chain of pages; this is derived length 2 and rests on nothing.
---

**Notation.** Four elements `a, b, c, d` of a group have the *errors*
`(b^-1 a b) a^-2`, `(c^-1 b c) b^-2`, `(d^-1 c d) c^-2`, `(a^-1 d a) d^-2`. A *length* is `l(g) = dist(g, 1)` for a bi-invariant
distance: `l(gh) <= l(g) + l(h)`, `l(g^-1) = l(g)`, `l(h^-1 g h) = l(g)`. `Phi` is the free group on `x, y`.

**Statement.** There are finitely many words `w_1, ..., w_r` in `Phi''` and a number `C` such that, for all `a, b, c, d` in any group with any
bi-invariant length `l`,

`max(l(a), l(b), l(c), l(d)) <= C ( max of l over the four errors + max_i l(w_i(a,c)) )`.

**Exact form.** If `a, b, c, d` satisfy the four relations and `<a,c>` is metabelian, then `a = b = c = d = 1`.

**What it does not give.** Nothing forces `a` and `c` to be almost metabelian. So `gem-four-gears-in-large-matrices-collapse` stays open, and no case
of weak soficity follows.

**Where four is used.** Both halves of the ring, cut at `a` and `c`, are chains of two. The first half gives an equation for conjugation by `a`, the second
one for conjugation by `c`. With one half alone the group `<a,c>` can be metabelian and infinite, see the calibration on `virtually-metabelian-edge-images-collapse-higman-quotients`.
