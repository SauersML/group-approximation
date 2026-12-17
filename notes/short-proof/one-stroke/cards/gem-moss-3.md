# gem-moss-3. A pairing puzzle: AB = 1 but BA is not (FREE; same as gem-puddle-4, whose page is on main; groups exist by a cited preprint)
1. IDEA. For square tables of numbers, AB = 1 forces BA = 1. A group whose own arithmetic breaks this rule cannot be imitated.
2. PICTURE. Two lists of moves a1..am and b1..bn. Write all products ai*bj on a board and cross out equal pairs: only 1 is left.
   Do the same with bj*ai: something else is left.
3. GROUP AND FINITE THING. Generators ai, bj; relations ai*bj = ak*bl, each of length 4, one for each crossed-out pair. In the group ring
   F_2[G]: A = sum ai, B = sum bj, AB = 1, BA != 1. Finite thing: N x N matrices over F_2 with the ruler rank/N.
   This is the smallest shape I know: the contradiction is a board game with words. Matrices over F_2[G] instead of single A, B also do.
4. NO ERRORS. AB = 1 gives BA = 1 for square matrices.
5. ERRORS. rank(1-AB) = rank(1-BA) for ALL square matrices A, B (both kernels are matched by x -> Bx). So the error does not grow at all.
   If the imitation is good, rank(1-A^B^) <= eN. For a sofic imitation, take c = 1-BA, not 0, with support of k elements: greedily choose at
   least N/k^2 - o(N) cards x whose images under the support are distinct and disjoint for different x. So rank(c^) >= (1/k^2 - o(1))N.
   Contradiction for small e.
6. WALLS. Not compared yet. My own wall: over the complex numbers no group ring breaks the rule (Kaplansky), so this kills sofic, and with
   the usual amplification linear sofic over F_2, but it says nothing on unitary matrices with either ruler, and nothing on weakly sofic.
7. MISSING. A crossing-out pattern for which BA != 1 in the group it defines. Small patterns have been searched by computer without a find.
8. LENGTH. Half a page plus the pattern.
