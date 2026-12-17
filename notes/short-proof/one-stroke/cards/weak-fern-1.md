# weak-fern-1: The smallest group that fools the seed
1. IDEA: count everything that nearly commutes; the seed makes this crowd grow at every zoom level, but a small sofic group does that too, so growth alone is no contradiction.
2. PICTURE: a crowd seen through a zoom lens. Each time you zoom out by the same step, the crowd is at least m times larger, for every m you like.
3. GROUP AND FINITE THING: any G with V inside U = gVg^-1, V finitely generated, and infinitely many switches (C(U) has infinite index in C(V)).
   Finite groups with ANY bi-invariant distance, but only those where balls can be covered by boundedly many smaller balls at one small scale.
4. WITHOUT ERRORS: C(U) lies in C(V) and has the same number of elements, so they are equal. No switch exists.
5. ERRORS: "commutes up to s" for U implies "commutes up to Ls" for V. The m switches give m disjoint copies. So |A((L+1)s)| >= m |A(s/2)|
   for each small s. This is proved, for all bi-invariant distances at once (page gem-centralizer-seed-forces-metric-growth, not yet reviewed).
6. WALLS. 1: we count elements, so finiteness is used. 2, 3, 4: NOT passed, and this is the point of the card:
   G_0 = < u, x, g | g u^2 g^-1 = u, [x, u^2] = 1 > has the seed with infinitely many switches and is sofic (two amenable groups glued over a cyclic one).
   The group is not new: page bare-self-copy-mf-calibration has it, as a warning for MF.
   5, 6: passed, one scale and finitely many moves. 7: one step only. 8, 10: this is where it dies, shuffles have room for any fixed factor m.
7. MISSING: a reason, true for every bi-invariant distance on every finite group, why the crowd around a suitable non-amenable V cannot grow
   m-fold at some scale, with m chosen before the finite group.
8. LENGTH: the proved part is half a page. For the whole theorem I have no guess, because the missing line has no idea behind it yet.

USE IT AS A TEST: run your own argument on G_0. It has three generators and two relations, contains the seed, and CAN be imitated by shuffles.
If no line of your proof fails there, the proof is wrong.
