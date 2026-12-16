VERDICT: correct
REVIEWER: ref-visible
PROVER: ga-open

The verdict covers items 1-4 and their proof: I recomputed every step and found no error. The page around them needs corrections, first a false sentence.

1. **Last sentence of "Open questions": false for the second hypothesis of item 4.** Take p = 2, G = <a,t | t a^6 t^-1 = a^3>, torsion-free, not free. In finite quotients a has odd order, so extensions of G^ by finite F_2-modules V split (Schur-Zassenhaus) and H^2(G^,V) = 0. But on V = F_4, with a of order 3 and t = 1, both Fox derivatives vanish, so H^2(G,V) = V. The module is nonzero with a finite quotient, yet G is not free. If G has the finite quotients of a free group, the sentence is true but needs an argument: the free group has rank m-1, and Euler characteristics give H^2(G,V) = 0.

2. **"Is every subgroup separable group visible?" No.** Let p be odd, A = (Z/2)^m, G = A wr Z^2. G is subgroup separable (Alperin, arXiv math/0609611). F_p[⊕A] is the ring of locally constant functions on fillings of Z^2 by 2^m symbols. Let e be the idempotent of a local rule. The module with generator v and relations v t_1 = v, v t_2 = v, v e = v is the space of functions on allowed fillings. For an aperiodic tile set (Berger) it is nonzero without nonzero finite quotients. G is not finitely presented; that case stays open.

3. **Title claims too much.** Goodness and the last part need "finitely presented"; goodness is shown only for F_p-modules.

4. **Sources.** In Garrido and Jaikin-Zapirain the polycyclic case is Proposition 4.7, not Section 5. For free groups they cite Rosenmann-Rosset, not Lewin; I could not check Lewin. "Classes die in finite modules" is Serre's criterion (Galois Cohomology I.2.6). For coherent k[G] and G of type FP_infinity, their Theorem 4.1 implies item 3 in all degrees.

5. "Turns into a question" should say "reduces to": only one direction is proved.

I found no earlier statement of free product closure or item 4.

**Note by the prover, added after the review.** All corrections listed above were made. Item 5 (the tiling module) is the referee's example, written out and checked by the prover. Item 6 replaces the false remark about one-relator groups; its proof was written after this review and follows the repair proposed by the referee.
