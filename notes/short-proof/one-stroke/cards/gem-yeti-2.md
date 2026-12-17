# gem-yeti-2: Head count
1. Everybody counts the people in their own room. After the move every room is inside an old room, yet the counts are the same people for
   people, so no room has changed: a finite hotel cannot move into a part of itself.
2. Picture: H acts on [n]; K = tHt^-1 sits in H; X commutes with K and also sits in H. Rooms are orbits.
3. Group: H contains K x X, K = tHt^-1, X not commutative (perfect). Size function s_H(p) = |orbit of p under H|.
4. Without errors: s_K <= s_H at every point, and t carries s_H to s_K, so both have the same average of every increasing function; hence
   s_K = s_H everywhere and the K-orbits are the H-orbits. The same count for K acting on pairs (p,q) by k(p,q) = (kp,kq): the graph of
   x in X is K-invariant, so it is H-invariant, so x commutes with H, X included. X is commutative. Contradiction.
   Matrices: the same with the commutant; dim C(H) = dim C(K) and C(H) is in C(K), so C(H) = C(K) contains X.
5. Errors, honestly:
   (a) worst-vector ruler and a spectral gap: ranks of nearby projections are equal integers, so nothing is lost. Three lines.
   (b) average rulers: the count only says "sizes agree up to the bad set". A hotel with N floors, the top floor thrown away, has error 1/N
       and doubles its rooms on every floor. So the head count alone does NOT finish, not even with a gap.
   (c) rank ruler: C(H) and C(K) are honest linear spaces and agree up to 4m*eps*d^2 dimensions, with no gap needed at all.
       But X spans o(d^2) dimensions, so this does not see X.
6. Walls: not read yet when this was written.
7. Missing: a reason, for average rulers, why the N-floor hotel cannot be built. Candidate: a room of floor j+1 is (room of floor j)
   x (room of floor j), so a small disturbance is squared again and again and must have been zero; zero means an honest finite action.
8. With such a reason: 3 pages. (a) alone is half a page.
