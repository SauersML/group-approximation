# gem-lichen-1: Two children, each as big as the parent
1. IDEA. If every parent has two children who do not get in each other's way, and each child is exactly as big as
   the parent, then the parent has size 2 x itself, so size zero.
2. PICTURE. A family tree drawn inside a finite box: generation k needs 2^k times the space, the box is finite.
3. GROUP. Gamma < G, t0 and t1 in G, with Gamma_i = t_i Gamma t_i^-1 both inside Gamma and commuting with each other
   (Thompson's V has this shape, Gamma = moves of one half). Finite thing: unitary n x n matrices.
4. NO ERRORS. Size of Gamma^ = S = average log of the dimension of its irreducible blocks. Conjugation keeps S; a
   subgroup has smaller S; for commuting independent pieces the blocks multiply, so S adds.
   S >= S0 + S1 = 2S and S <= log n is finite, so S = 0, Gamma^ is abelian. This uses finite DIMENSION, not only a finite
   trace, and it must: the group von Neumann algebra of G is a finite world too, and there S is infinite.
5. ERRORS. S is not continuous. The robust version S_e = smallest S among tuples e-close to Gamma^. Then what one really
   gets is S_e >= 2 S_{Le} with L = word length of the children. That is no contradiction: S_e may grow like
   e^(-c). It only proves that good imitations must be huge (log n at least a power of 1/error).
6. WALLS (read after the ideas). 1: passed, S is finite only because n is. 5, 6 and 7: NOT passed, see 5 above.
   2 (gem-moth): V is sofic by a preprint, arXiv:2610.25415, so for Gamma = moves of one half the sentence in 7
   is FALSE. The same for f.g. amenable groups with K x K inside K. 7 needs something that V does not have.
   ALREADY ON MAIN: conjugate-commuting-perfect-copies-force-exponential-dimension has the exact count, and says
   why the approximate version only gives a lower bound for the size. So this card is a known failed road.
7. MISSING. One f.g. Gamma as in 3 and constants C, e0 with S_e <= C S_{e0} for all e < e0 in every imitation, with C
   not depending on the number k of children used: "Gamma^ looks equally big at every resolution".
8. LENGTH. If 7 had a soft reason: 2 pages. Today: a hole.
