# gem-bellows-1: Three rooms draw lots (ENGINE, shuffles only; lemma proved, one exact hole)
1. IDEA. Three rooms that look alike draw numbers, so each has the largest with chance at most 1/3; but the hotel says room * has it half the time.
2. PICTURE. Every card shows three numbers, one for room *, one for room 1, one for room 2, and a fourth number for the whole hotel.
   The swap s exchanges "room *" and "hotel". The swap p1 exchanges "room *" and "room 1" and leaves room 2 alone; p2 the same with room 2.
   The hotel always beats rooms 1 and 2. Half the time room * is at least as good as the hotel, so half the time it beats both. But 1/2 > 1/3.
3. GROUP AND FINITE THING. The hotel of the paper, with rooms *, 1, 2 only for the count. N cards, permutations.
   LEMMA. Omega finite, s, p1, p2 permutations of it with square 1, f any function from Omega to an ordered set. Put fT = f(s w), f1 = f(p1 w), f2 = f(p2 w).
   Let e = share of cards where fT > max(f1, f2) FAILS, and let D bound the share where f2(p1 w) is not f2(w), and where f1(p2 w) is not f1(w).
   Then 6e + 4D >= 1.
   Proof. s exchanges f and fT, so f >= fT on at least half of the cards. So f > max(f1, f2) on a share a >= 1/2 - e. p1 exchanges f and f1 and keeps
   f2 up to D, so f1 is the strict maximum on a share >= a - D; the same for f2. These three events exclude each other: 3a - 2D <= 1. QED
4. WITHOUT ERRORS (complete). Let A be the programs, A* = s A s, A1 = p1 A* p1, A2 = p2 A* p2. For a group V acting on the cards let
   f_V(w) = (number of cards in the V-orbit of w) / (number of cards with the same V-stabilizer as w). This only depends on the action, so
   f_{gVg^-1}(gw) = f_V(w). With f = f_{A*} we get fT = f_A, f1 = f_{A1}, f2 = f_{A2}, and D = 0, as p1 commutes with A2.
   A1 lies in A, so f_A >= f_{A1}: orbits grow, and equal A-stabilizers give equal A1-stabilizers. If the orbits of w are equal, then z2 w = v w with
   v in A1. Then v^-1 z2 fixes w but carries x2 w to c x2 w, which is not x2 w. And x2 w has the same A1-stabilizer as w. So the second number is
   strictly smaller for A. Hence fT > f1, and fT > f2 in the same way with x1, z1. So e = 0 = D, against the lemma. No finite action has c without fixed cards.
5. ERRORS. In the lemma they are harmless: any e, D with 6e + 4D < 1 is enough, no matter how large N is. All the trouble is in f.
6. WALLS. 1: f counts cards, that is the line with N finite. 2: a good group has no such f. 3, 4, 11: the test group < u, x, g | ... > has one room, not two,
   so it gives fT > f1 only, and that is no contradiction (cards 1..N in a circle, f(w) = w). 5: a bad corner of share < 1/6 is allowed.
   6: finitely many moves in the lemma; NOT passed by f. 7: one step. 8: f may be as large as it likes, only the order counts. 9: shuffles only.
7. MISSING, exactly. A function f on the cards, defined from the eight permutations of A* for every good imitation, such that fT > max(f1, f2) and
   f2(p1 w) = f2(w), f1(p2 w) = f1(w) hold on more than 11/12 of the cards. Orbits do not do it: one wrong card can glue two orbits.
   The unbeaten list of the paper is what one gets when f(w) is allowed to be a random number (a mixed strategy).
   ADDED after gem-moth's reading (lemma and item 4 found right): the card never uses that the staff is finite, or that one cheap move runs a program in all rooms.
   For the endless staff (page gem-hotel-with-endless-staff-has-exact-finite-models) no such f exists. So f must use one of these, and I do not know how.
8. LENGTH. Without errors half a page plus the hotel. With errors: unknown.

FOR MATRICES (corrected). It lifts word for word if a room has a SIZE: k_V = sum b b* over an orthonormal basis of the matrices that commute with V.
Programs of different rooms commute, so the four sizes commute and can be read off together; the switch gives 2 k_T <= k_1, k_2. No mixing is needed, and errors on a
share < 1/6 are allowed. Page: gem-rooms-of-matrices-draw-lots. The size operator is from gem-no-staircase-for-matrices, a similar election from gem-rascal-2.
What is still missing is healing: in an imitation "almost commutes with V" must be close to an honest algebra.

TRIED AND FAILED: a one-sided game. Take the prize |(su) v*|^2, lists that need not be symmetric, and products x_I v1 v2* v3 (3 factors, 8 patterns). Fair, honest
(2 x 3 <= 8), and the row a1 a2* a3 a4* gives 3/8 with no symmetry at all. It breaks at "Filling up": sum u*u and sum uu* now differ,
and one quiet matrix y cannot repair both. What would revive it: a quiet list with two given quiet marginals of equal trace.
