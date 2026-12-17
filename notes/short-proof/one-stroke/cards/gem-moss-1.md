# gem-moss-1. The average climb is zero (FREE; lemma proved, group missing)
1. IDEA. If every card carries a height, and the shuffle z lifts almost every card by at least 1, then z cannot be built from commutators.
2. PICTURE. An endless staircase. Going a, b, back a, back b brings the average height back to where it was. A group can live on the
   endless staircase, a finite deck cannot.
3. GROUP AND FINITE THING. z = [a1,b1]...[ag,bg] of length m in the generators S. Finite thing: shuffles of a finite deck V, plus a
   height h: V -> R which the imitation is FORCED to have, with |h(ux)-h(x)| <= C for u in S and most x, and h(zx) >= h(x)+1 for most x.
   Such groups are not absurd: central extensions of surface groups act on the line by maps of bounded displacement, z is the
   translation by 1 and a product of commutators. (They are residually finite. They only show that the group itself does not forbid h.)
4. NO ERRORS. Sum h(zx)-h(x) over the path z = u1...um. Each letter occurs as often as its inverse, and the sum over V of h(ux)-h(x) is 0.
   So the average climb of z is 0, not >= 1.
5. ERRORS. Clip each step: c(u,x) = h(ux)-h(x) cut to [-C,C]. Then c(u^-1,ux) = -c(u,x), so the average of the clipped climb of the word z
   is exactly 0. If each condition fails on a share e of the cards, the clipped climb is the true climb, hence >= 1, outside a share (m+1)e,
   and is >= -mC there. So 0 >= 1-(m+1)e-(m+1)emC, false for small e. Complete, and free of the size of the deck.
6. WALLS. 1: NOT passed by the lemma, it holds for every measure preserving action; finiteness must enter in the reason why h exists.
   5: passed, the clipping makes far falls at bad points harmless (this answers the hole in gem-kite-3, if t is a product of commutators).
   7, 8: no steps, no size of the deck. 9: shuffles only. My own wall: h = log of an index is a homomorphism already on the group (the
   modular function), so then z cannot be a commutator product. On main: gem-bounded-climb-averages-to-zero.
7. MISSING. A finitely presented group in which every good imitation on a finite deck carries such a height h.
8. LENGTH. The lemma is six lines. The rest is unknown.
