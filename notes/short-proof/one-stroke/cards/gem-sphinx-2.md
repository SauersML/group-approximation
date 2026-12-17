# gem-sphinx-2: a winning team always contains a smaller winning team
1. IDEA. If a finite team can win the riddle, then some smaller team can win it too, with no more mistakes. So one person alone could win, and that is absurd. An infinite team may lose half its people and stay infinite.
2. PICTURE. Russian dolls. Open one and there is a smaller one inside, painted just as well.
3. GROUP. G finitely generated with an involution z and a copy G' of G inside the centralizer of z, with z not in G'. Finite world: N cards.
4. WITHOUT ERRORS. z has no fixed cards, so the cards come in N/2 pairs, and G' = G acts on the pairs. If z' (the z of G') again moves every pair, halve again. N is divisible by every power of 2: absurd.
5. ERRORS. This is the whole problem. Relations of G' follow from those of G at a cost k > 1, so mistakes grow like k^steps.
   Fix wanted: write the mistakes as a vector e (one entry per relation). One descent step gives e_new <= T e for a matrix T >= 0. We need a weight w > 0 with w T <= w.
   Then the weighted share of mistakes never grows and the descent reaches one card.
   Conjugating is free, so a relation of G' that is a conjugate of ONE relation of G costs exactly 1. Repairing "commutes with z" costs extra.
6. WALLS. Not read yet. The same step works for matrices (halve the dimension with the projection (1+z)/2) and for rank.
7. MISSING. A group with z, G' and a presentation for which w T <= w. Warning: G x (Z/2)^infinity is harmless for sofic G, so the presentation must do the work, not the inclusion G' < C(z).
8. LENGTH. Two pages if T exists.
