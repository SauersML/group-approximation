# weak-elm-1: The ladder, and the rung where the ladder ends (WEAK)
1. IDEA: on every low rung the broken rules, said again from a FIXED short list of seats, already make the whole finite group; on the top rung a broken rule can be so small that no fixed list is enough.

2. PICTURE. A ladder. Rungs: commuting layers, bounded matrices, shuffles, huge matrices. On each rung stands a guard who asks one question:
   "Does your group have a picture in MY limit world?" If not, you cannot be imitated on this rung.

| finite groups allowed | limit world of the guard | who escapes | status |
|---|---|---|---|
| nilpotent | commutative groups | every perfect group (not 1) with finitely many generators | known, on main |
| soluble | commutative groups | the same groups | known: Nikolov-Schneider-Thom, Theorem 1 |
| products of simple groups of bounded rank | matrices of bounded size | every group (not 1) with finitely many generators and no finite quotient | known in substance; uniform list: my page |
| alternating | shuffles with the Hamming distance | every infinite, finitely presented simple group that is not sofic | known, on main |
| all, simple G, fixed characteristic p | matrices with rank/n over fields of char p | simple G that are not linear sofic there | witnesses known (preprint) |
| all, simple G, characteristic -> infinity | matrices with rank/n | nobody known | OPEN, equivalent to the whole question (WEAK.md) |

3. GROUP. One group for the first three rungs: Higman's group with four generators (a^b = a^2 and so on round the circle). It is infinite and
   has no finite quotient.

4. WITHOUT ERRORS. The broken rules normally generate the finite group Q, because G has no finite quotient. So with no bound on the number of
   seats there is never a problem. The only question on every rung is whether the number of seats is bounded.

5. ERRORS. If N seats are enough for all Q on the rung, then every generator costs at most C(N) broken rules, in every fair distance.

6. DOES ONE REASON CLIMB THE WHOLE LADDER? The form does, the proof does not. "Bounded number of seats" is the right statement on each rung. On
   rungs 1 and 2 it comes from repairing the error layer by layer with the same few helpers. On rung 3 it comes from compactness: the limit world
   is given by equations in boundedly many unknowns, so "no exact picture" gives a bound. (Corrected: I first said compactness for all three.)
   From the shuffles on, the limit world has a distance and unboundedly many unknowns. "No exact picture there" is then the original question again.
   THE WALL, with a witness: rungs 1 to 3 use only that G is finitely generated and has no finite quotient (rungs 1 and 2 even less: no commutative
   one). There are finitely generated infinite simple AMENABLE groups (Juschenko-Monod). They escape rungs 1 to 3 and are sofic. So a proof that
   uses only "no finite quotient" cannot climb to rung 4. If your proof works word for word on rung 3, you have not started rung 4.

7. WALLS. 2 (good groups): groups with finite quotients fail in line 4. 3, 4, 11: not used, no self-copies, no glueing. 1, 5, 8, 10: I use finiteness
   only on rungs 1 to 3, so these walls stand untouched in front of the last rung. This card does not pass them.

8. MISSING, in one sentence: a group G, finitely many of its relations, finitely many elements w_i, none of them 1 in G, and eps > 0, such that for
   all n and all primes p > p(G), n x n matrices over a finite field of characteristic p that satisfy these relations up to rank eps n have
   some w_i within rank n/4 of the identity. (1/4 is enough because rank models can be amplified: Arzhantseva-Paunescu.)
   Such a G need not be the gold group itself, not even if it is simple: it may still have rank models in finitely many fixed characteristics.
   The gold group is then a simple group around the free product of G and a witness for the fixed characteristics (WEAK.md).

9. LENGTH. Rungs 1 to 3: two pages with citations. The last rung: I have no idea that works.

Page with the full proof of rung 3: gem-bounded-rank-finite-list-generates (not yet reviewed).
