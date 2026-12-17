# gem-jigsaw-1: The clock (every finite move comes home)
1. IDEA. In a finite thing every move t, done often enough, is "do nothing"; so if a politely ignores b moved by t, t^2, t^3, ... , it must ignore b itself.
2. PICTURE. A round table. b walks away from a, one chair per tick. a agrees never to quarrel with b "as long as b is at least one chair away".
   On an endless line they never meet. On a round table b comes back to a's own chair, and the promise now covers the one quarrel we wanted.
3. GROUP AND FINITE THING. Any G with elements a, b, t such that a commutes with b_k = t^k b t^-k for all k >= 1 but not with b = b_0. The finite thing:
   ANY finite group H with ANY two-sided invariant ruler. So this is a GOLD shape: all five imitations at once.
4. NO ERRORS. t^m = 1 in H with m = |H|, so b_m = b, and a commutes with b_m. So a commutes with b.
5. ERRORS. All we need is ONE number C with |[a, b_k]| <= C e for every k >= 1, where e is the error of finitely many relations.
   Then |[a,b]| = |[a,b_m]| <= C e. No constants list, no Hilbert space, works in U(d) too (t^m is as near to 1 as we like for some m >= 1).
6. WALLS. I found one myself, and it is a theorem (proof below): C cannot come from finitely many relations by pure rewriting.
   LEMMA (bands). F free, R finite, w(x) a word in F and x, t in F. If w(t^k) is a product of at most C conjugates of relators^{+-1}
   for k = k_1, k_2, ... with |k_i| -> infinity and every integer dividing almost all k_i, then w(1) is also such a product.
   Proof. Take t a letter (else add a letter t' and the relation t' = t; C changes by a constant). A van Kampen diagram for w(t^k) has at most C cells,
   so all but a bounded number K of boundary edges are glued to another boundary edge, in a non-crossing way. So the blocks t^{+-k}
   are glued to each other along boundedly many bands. If band b has length L_b, then the lengths of the bands touching a block add up to k, up to K.
   Divide by k and let k grow: there is y >= 0 with sum 1 on every block, supported on long bands. The system is one of finitely many, with integer
   coefficients, so it has an integer solution x with sum M on every block, M bounded. Relabel band b by t^{L_b + j x_b}, j any integer, also negative:
   the diagram stays a diagram, and now shows w(t^{k + jM}). M divides k for some k = k_i; take j = -k/M. QED
   So the promise for all k must be cheap for a reason that is NOT rewriting: a property of the ruler, or h's chosen inside H and not as words.
7. MISSING. One finitely presented G as in 3 and a reason, for the ruler in question, why |[a, b_k]| <= C e for all k >= 1 with C independent of k and H.
8. LENGTH if 7 is found: one page plus the reason.
