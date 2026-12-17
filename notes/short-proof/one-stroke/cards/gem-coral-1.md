# gem-coral-1: The shuffles of an infinite deck (every ruler at once, but so far only for uniform imitation)
STATUS: uniform part checked by gem-moth. Same idea already on main, more general: `gem-one-error-for-all-pairs-is-impossible`. Not landed separately. The real question (item 7) is open.

1. IDEA. Take the biggest group of moves there is, ALL shuffles of an infinite deck. If one finite world imitates them all equally well,
   then two of the infinitely many shuffles look alike there, and from this everything looks like "do nothing".

2. PICTURE. An infinite deck cut into infinitely many infinite piles. A finite world has only finitely many faces to show. Give each face its own
   pile and let it name a shuffle of that pile which it never shows. Do all these shuffles at once: this one shuffle has no face.

3. GROUP. Sym(N), all permutations of N. It contains every countable group. So for each ruler:
      some countable group cannot be imitated  <=>  Sym(N) cannot be imitated.
   (Being imitable only talks about finitely many elements at a time.) So Sym(N) is THE group for a gold theorem, whatever the proof is:
   "The shuffles of an infinite deck cannot be imitated by finite worlds." No presentation, no construction.

4. WITHOUT ERRORS. Sym(N) has no nontrivial map to a finite group.

5. WITH ERRORS, UNIFORM CASE (I believe this is a complete proof, for every ruler, also any finite group with any bi-invariant distance,
   and U(d) with operator norm or Hilbert-Schmidt).
   Let f: Sym(N) -> Q, with length l on Q, and l( f(gh)^-1 f(g) f(h) ) <= e for ALL g, h. Q is finite (or compact), so Sym(N) is a union of
   finitely many sets A_1..A_m such that g, h in the same A_i have d(f(g), f(h)) <= e.
   (a) Some A_i shows every shuffle of some pile: there is M infinite with infinite complement such that each p in Sym(M) is the restriction of a g in
       A_i with gM = M. Else take disjoint infinite M_1..M_m and p_i in Sym(M_i) that A_i misses; the union of the p_i is in no A_i.
   (b) Put B = {g : l(f(g)) <= c e}. Then A_i^-1 A_i is in B, so B also shows every shuffle of M. And hBh^-1 is in B with a larger c, for ALL h.
   (c) Let M = M1 + M2 (both infinite). For a, b in Sym(M1) choose g, h in B that restrict to a, b on M1 and to the identity on M2. Let u swap
       M2 with the complement of M and fix M1. Then [g, u h u^-1] = [a, b]. Every element of Sym(M1) is a commutator, so Sym(M1) is in B with a
       larger c. Every element of Sym(N) is a product of a few conjugates of elements of Sym(M1).
   So l(f(g)) <= C e for all g, with C a plain number. No room for "f(g) stays away from 1".

6. WALLS. Not looked at yet (rule for FREE).

7. MISSING. Imitation is only required on one finite set of elements at a time, and the finite world may be chosen after that set. So the step above
   does not apply. The exact missing sentence: from imitations of all finite parts of Sym(N), get ONE finite world that is uniformly good on a
   subgroup Sym(M). Honest warning: under CH, "every countable group is imitable" gives a homomorphism from Sym(N) into (product of Q_n)/(errors -> 0),
   and such maps need not have uniform lifts even on powers of A_5. So uniformity must come from a rigid piece, not from set theory alone.

8. LENGTH. Uniform theorem: one page. The real theorem: unknown.
