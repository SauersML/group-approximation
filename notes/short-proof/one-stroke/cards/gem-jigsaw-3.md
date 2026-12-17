# gem-jigsaw-3: A half is not a third
1. IDEA. Cut a line (with its point at infinity: a circle) into pieces. One move swaps A with the rest, so A is a half. Another move turns A into three
   pieces that fill the circle, so A is a third. So nothing that both moves respect can live on this circle: it all sits in the middle point.
2. PICTURE. The plane without its centre, A = the two quarters xy >= 0. s = quarter turn: A and sA fill the plane. r = the matrix (0 -1; 1 1): A, rA, rrA
   fill the plane without overlap (borders shared out). Any amount of paint on the plane which s and r leave (almost) alone has 1/2 = 1/3 of itself in A.
3. GROUP AND FINITE THING. Z^2 with SL_2(Z) = <s, r> acting on it. A move a of matrices that commutes up to e with s, r and with two small steps of Z^2
   commutes up to C sqrt(e) with ALL steps of Z^2, C a small number: write a as paint on the dual torus, near the centre the torus is the plane.
   This is the reason that gem-jigsaw-1 asks for: "cheap for all k", and it is ten lines, with a picture.
   Then the clock: t z t^-1 = z^2 for z in Z^2, t commutes with SL_2(Z), a commutes with SL_2(Z) and with the squares z^2 only.
4. NO ERRORS. z is conjugate to z^2, so z has odd order in every finite group, so z is a power of z^2, so a commutes with z. In G it does not (normal form).
5. ERRORS. The half-third lemma makes "a commutes with z^2" hold for all even steps at once.
6. WALLS. Mine, and it is deadly for shuffles and for Hilbert-Schmidt: THE LONG CORRIDOR.
   Let B = SL_d(Z) x| Z^d (any d), T(b) = t b t^-1 (doubles Z^d), and N_j = {(m, z): m = 1 mod 2^L, z = 0 mod 2^j}, j = 1..k <= L. Then N_j is normal of finite
   index and T^-1(N_{j+1}) = N_j. Take equal-sized decks D_j = copies of B/N_j. As a set with B acting through T, D_{j+1} looks exactly like D_j, so
   there is t: D_j -> D_{j+1} with t b = T(b) t, exactly, for j < k; send D_k to D_1 anyhow. All errors are at most 1/k. On every D_j the squares have more orbits than Z^d,
   so there is a shuffle a that commutes exactly with T(B) and moves far from commuting with z. So this G has shuffles with [a,z] far from 1.
   Meaning: in the average rulers a leak at the end of a long corridor is free. Only the worst-vector ruler (MF) sees it.
   More arithmetic (d = 3, 4, ...) does not help. B must not have such a corridor of finite quotients.
7. MISSING. For MF: a finite count that does not grow (the space of all x that nearly commute with s, r and Z^2 has no gap for SL_2(Z) alone).
   For the average rulers: a B in place of SL_2(Z) x| Z^2, with cheap uniformity by a half-third cut, and with no corridor.
8. LENGTH: lemma half a page; the whole, if 7 is found, three pages.
