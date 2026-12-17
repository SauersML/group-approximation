# gem-coral-20: Twenty things no finite set can do (what survives errors, which group does it, what goes wrong)
STATUS: verdicts by hand, a map and no proof. Corrections: number 6 HAS groups in every characteristic p (gem-frost-2, family A). Number 2 has a sofic group, even with the switch (ZOO.md, animal 11).

Verdicts: OK = robust and has a group; HALF = robust only if the errors are uniform; NO = dies.

 1 Push every guest one room up, nobody leaves. Group: tHt^-1 smaller than H. HALF: "commutes with generators" must give "commutes with all".
 2 Hold two independent copies of itself (d >= d*d). Group: H contains commuting conjugates H1, H2. HALF, same reason. Exact version is one line.
 3 Be cut in pieces that make two of it. NO by itself: in a faithful imitation all elements move all points, the pieces are not visible.
 4 Send its points equivariantly to a space without fair measure. NO by itself: the only maps we get go to a dual group, and Haar measure is fair.
   HALF near the trivial character: there "compare the degrees of two polynomials" kills every nearly fair measure in four lines.
 5 Have v conjugate to v^2 without v being a power of v^2. NO: cycles are long, the power is far away (these groups are amenable).
 6 xy = 1 and yx not 1 in a group ring mod p. Fully robust (shuffles, rank). No group is known; over C no group can do it.
 7 Hold infinitely many independent coins (a d-space has room for log2 d). HALF: fine for any locally finite group, the number of coins just grows.
 8 Make a big twist out of a few small ones of bounded order. TRUE FOR ALL FIVE RULERS (card 2). Not yet a group that uses it.
 9 Imitate all shuffles of an infinite deck uniformly. OK, one page, all rulers (card 1). But imitation is not uniform.
10 Carry an infinite simple locally finite group. HALF, same as 7.
11 Have no largest element. NO: one bad point in a cycle hides it.
12 Have a bounded non-constant function equal to its average over neighbours. NO without a gap: slowly varying functions.
13 Have long products of commutators that are never short (d generators). Robust by Nikolov-Segal, but free groups do it and are residually finite.
14 Be a regular bipartite graph without matching. NO: infinite groups have the matching too.
15 Have an odd number of odd vertices. NO: one vertex is a small error.
16 Contain a copy of itself of index 2 with nonzero Euler number. NO: no group does it either.
17 Have a determinant of a commutator other than 1. Works for the operator norm (winding numbers), invisible for the averaging rulers.
18 Have v ~ v+v in dimension (a module equal to two of itself). Fully robust in rank: 2n <= n + small. Ring: Leavitt. For the unit GROUP one must first
   rebuild the ring from a representation of the group; in the characteristic of the ring this looks possible, in the others it is the rank gap.
19 Have an infinite set of pairwise far commuting partners inside a bounded number of pieces. HALF (counting the commutant); this is 1 again.
20 Move a finite set of characters into a proper part. HALF, this is 1 for the dual group.

What I learn: every robust one that has a group is 1 in disguise, and the one price is always the same: near commuting with a few => near commuting with
all. No amenable group and no group with the Haagerup property (for example Thompson's V) can pay it. For shuffles and unitary matrices the price is paid by a gap; for
rank it is card 3; for all bi-invariant distances it cannot be paid by commuting alone (card 2, line 7).
