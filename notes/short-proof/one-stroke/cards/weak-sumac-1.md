# A lossless machine that still leaves an empty chair (weak-sumac, WEAK)
In a finite cinema, if everybody changes seats and nobody shares, no chair stays empty; we ask which machines keep this rule in every group that can be imitated, and it turns out that most of them keep it in EVERY group.

**1. The idea.** Take a recipe w made of a move x, known moves c of the group K, and undoing. Suppose another recipe u gives x back: u(w(x)) = x. In a finite group w is then
also onto, so w(u(x)) = x. If a group K has w, u with the first law and not the second, K has an empty chair.

**2. The picture.** Seats in a cinema, a rule for changing seats, a rule for going back, and one chair that nobody reaches.

**3. Group and finite thing.** K with constants c; finite groups with any fair price list. Table of K used by u(w(x)) = x: finitely many rules r1, ..., rk.
Broken law: v(x) = w(u(x)) x^-1.

**4. Without errors.** If all ri hold exactly in a finite group, v(x) = 1 for all x, by counting.

**5. Errors.** By weak-hazel-1, v is cheap for all price lists exactly when v(x) is a bundle of a FIXED number of rules ri in all finite groups. So: a form of "one-to-one
implies onto" passes to all weakly sofic groups iff it has bounded width. No bound: some weakly sofic group has the empty chair. Bound, and an empty chair in K: K is not weakly sofic.

**6. What I think I proved (written out in weak-sumac/ready/research, waiting for a reviewer, NOT on main yet).**
 (a) For recipes over all groups, NO group K has an empty chair: gem-free-k-groups-of-finite-rank-are-hopfian. Reason: forget the order of the moves. Then w becomes a matrix over
     Z[K], and Kaplansky's trace theorem says "one-to-one with a way back implies onto" for every K. Commutators follow layer by layer.
 (b) The same if x runs only over solvable groups, or over exponent p by abelian. Torsion alone does not help.
 (c) If x runs over powers of a finite p-group, the empty chair exists exactly when some matrix ring over F_p[K] is not directly finite. That happens (Mghirbi-Douglas).
 So for finite nilpotent alphabets an empty chair is always an empty chair mod p.
 Mod p the broken law is not one word: ba = 1 can come true through several lists of coincidences among the products of moves in b and a. In a finite group with
 ab = 1 one whole list comes true; in K every list has a member that fails. Point 5 then reads: for some list, ALL its members are bundles of at most C rules
 (same proof: take the cheapest bundle as price).

**Walls.** 1 (matrices with a trace): this wall is exactly why (a) and (b) are dead; mod p there is no trace, so (c) gets past it. 2: good groups have no empty chair. 3, 4, 11: those
 groups are sofic, so they have no empty chair either, and the argument rightly says nothing about them. 5, 6: only finitely many rules are used, and only the width counts. 7, 8, 10: not touched, nothing is iterated.

**7. What is missing, exactly.** One pair a, b of matrices over some F_p[K] with ab = 1, ba not 1, and one number C, such that for every finite group and every choice of the constants in it
 some list that gives ba = 1 consists of bundles of at most C broken rules. Where it is hard: in PSL_N(q) with N large and q prime to p. In characteristic p the rank forbids an imitation,
 in alternating groups the count of points does; for q prime to p I know no argument. (That simple groups are the only hard case is on the graph for finitely presented groups
 without finite quotients, not for every K.)
 The width question for all finite alphabets is already on main, open: `strict-reverse-words-lie-in-bounded-width-profinite-closures`.
 Literature: two quick web searches found no statement of 6(a); it may still be known.

**8. Length.** (a) is one page. A gold proof this way: unknown. By `bounded-char-p-certificates-transfer-to-characteristic-zero` the size of a, b must grow with p, so one pair
 serves only finitely many p; that is no obstacle here, since the missing bound is about q and not about p.
