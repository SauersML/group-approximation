# zipper-2: A Game of Life that never forgets and still has an impossible picture
1. IDEA. One rule is applied at every square at once. On a finite board, if two pictures never become the same picture, then every picture
   can appear. A group whose board breaks this rule fits on no finite board.
2. PICTURE. Black and white squares, one press of the button changes them all by the same local rule. "Never forgets, yet an orphan."
3. GROUP. G with a local rule T on {0,1}^G that is one-to-one but not onto. Linear case: x, y in F_2[G] with yx = 1 and xy not 1.
4. NO ERRORS. Pigeonhole: one-to-one on a finite set is onto.
5. WITH ERRORS (shuffles, linear case over a field F). yx = 1 uses finitely many products g h = k. In a rank-imitation X, Y the matrix
   YX - 1 has rank <= eps d, so rank XY >= rank YXY >= (1 - 2 eps) d; and (XY)^2 - XY has rank <= eps d, so XY is a near-idempotent
   of near-full rank, hence rank(XY - 1) <= 4 eps d or so: xy = 1. This kills linear sofic over F, hence sofic, in five lines.
6. WALLS. Over the complex numbers no group can do this (Kaplansky: the trace). So the button must work in characteristic p, and then
   U(d) with Hilbert-Schmidt distance is not touched by it. One half of the medal only.
7. MISSING, exactly: a group G and a prime p with F_p[G] not directly finite (Kaplansky's question), OR a nonlinear rule, not onto.
   For matrices: a "rule" for which one-to-one implies onto on U(d)^k but not over G. Words with coefficients in G are such rules, but I
   expect (Grushko) that an onto endomorphism of G * F_k fixing G is always one-to-one, so words are too tame.
8. LENGTH if the group exists: one page. It would be the napkin proof for shuffles and rank.
