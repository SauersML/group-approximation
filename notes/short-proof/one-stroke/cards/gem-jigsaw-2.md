# gem-jigsaw-2: The copy that is better than the original (infinite descent on the error)
1. IDEA. If every imitation of G contains, in the same finite thing, a second imitation of G with half the error, then repeat: in the end the error is
   zero, and a perfect finite copy of G is what G does not have.
2. PICTURE. A photocopier that makes each copy sharper than the page you put in. In a finite thing sharpness has a last step: perfect.
3. GROUP AND FINITE THING. G finitely presented, not trivial, without finite quotients. The finite thing: any finite group with any invariant ruler, or
   U(d) (compactness replaces "last step"; a finitely generated matrix group has finite quotients). GOLD shape, no ruler is named anywhere.
4. NO ERRORS. A perfect imitation is a homomorphism from G to a finite group, so it is trivial.
5. ERRORS. They are the engine: e -> e/2 -> e/4 -> ... inside the same H; below the smallest distance in H the error is 0.
   The copy must stay far from the trivial map; "s is not near 1" has to survive each step without loss.
6. WALLS. Mine, proved: THE RECIPE CANNOT BE A FIXED LIST OF WORDS.
   LEMMA. Let F be free on S, R finite, G = F/<<R>> without finite quotients. Let q < 1 and let T: F -> F be a homomorphism such that for every finite H with
   an invariant ruler and every f: F -> H, max |f(T(r))| <= q max |f(r)|, r in R. Then T is trivial on G (indeed T(S) = 1).
   Proof. Let f: F -> H be onto, H finite. Ruler on H: |1| = 0, |h| = 1 for h conjugate to some f(r)^{+-1}, |h| = 2 for all others; this is an invariant ruler.
   So f(T(r)) has length < 1, hence f(T(r)) = 1. This holds for all f, and F is residually finite, so T(r) = 1 in F. So T is a map from G to a free group.
   Its image is free and a quotient of G, so it is trivial. QED
   The same proof with H acting on itself (every h but 1 moves every card) gives the lemma for shuffles, for rank and for Hilbert-Schmidt alone.
   So the better copy must be CHOSEN by looking at H: the best of many copies, a vote, a part of the cards, a centralizer.
   What could share errors: M commuting conjugate copies G_1..G_M whose product copy is again conjugate to G_1. A mistake r then satisfies
   mistake = mistake_1 ... mistake_M with all of them equally big. If the mistakes sit on different cards, each is at most 1/M of the total.
7. MISSING. A group G and a rule "imitation in H -> imitation in H" that uses H and multiplies the error by a fixed q < 1.
8. LENGTH if 7 is found: two pages.
