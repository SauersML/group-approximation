# gem-juggler-1: what goes up must come down (written before reading any other card or the paper)
1. IDEA: In a finite world every move, repeated often enough, brings you back to the start, so "from tomorrow on, for ever" already includes "today".
2. PICTURE: A juggler throws a ball s with the hand t: today's ball s, tomorrow's ball t s t^-1, then t^2 s t^-2, ... A guard e never collides
   with any ball from tomorrow on, but does collide with today's ball. In a finite theatre the days go round in a circle.
3. GROUP: any G with e, s, t such that e commutes with t^i s t^-i for all i >= 1 but not for i = 0. (Easy to find: a shift that pushes a half-line
   into itself.) It cannot live EXACTLY in any finite group Q: take i = the order of t.
4. NO ERRORS: t^N = 1 in Q, so t^N s t^-N = s, and e commutes with it. Contradiction, one line, no ruler used at all.
5. ERRORS: the same line works for EVERY ruler at once if the collisions stay small uniformly: a constant C with
   |[e, t^i s t^-i]| <= C * (error of the finitely many rules) for all i >= 1. Then i = N gives |[e,s]| <= C * error. This would be gold.
   (For unitary matrices t^N is only near 1 for some N; that is enough.)
6. WALLS: not read yet (rule of the round). My own wall: in a free group "bounded cost for infinitely many i" seems to force the case i = 0 too,
   because the finitely many shapes of a disc with C cells have long edges in pairs, and long edges can be shortened. I have not proved this.
   So the bound C must come from FINITE groups themselves (widths of conjugacy classes), not from a formula.
   What a formula can do: cost growing slower than any function you can compute backwards. That gives imitations that must be astronomically large,
   not impossible ones.
7. MISSING, exactly: a finite set R in a free group F, elements e, s, t, and C, such that in every finite quotient of F, for every i >= 1, the image of
   [e, t^i s t^-i] is a product of at most C conjugates of elements of R and their inverses, while [e,s] is not in the normal closure of R.
8. LENGTH: one page, if 7 is ever filled. I have no way to fill it today.
