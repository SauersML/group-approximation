# The price of a move is the number of its look-alikes, and no fair price list is cheaper (weak-hazel, WEAK)
Count how many different moves look like h when you change your seat; the logarithm of that number is a fair price, and on a finite simple group every other fair price list is at least a fixed fraction of it.

**1. The idea.** h^K is the set of all k h k^-1, the look-alikes of h. A look-alike of hk is a look-alike of h times one of k. So
 |(hk)^K| <= |h^K| |k^K|, and the logarithm log |h^K| obeys the bundle law. It is free exactly for moves that look the same from every seat.

**2. The picture.** A fingerprint file. A move that touches almost nothing has few look-alikes, a wild one has nearly as many as there are moves.

**3. Exact statement.** K a finite nonabelian simple group, p(h) = log |h^K| / log |K|. Then p is a length (bi-invariant distance to 1) with values
 in [0,1]. There is a constant c, the same for all K, such that every length L on K with largest value 1 satisfies p(h) <= (c+1) L(h) for all h.
 Proof. Liebeck and Shalev: every x in K is a product of m conjugates of h != 1 as soon as m >= c / p(h). (Cited from memory, constant c >= 1;
 to be compared with the source.) Take x with L(x) = 1 and m = the next whole number after c / p(h), so m <= (c+1) / p(h). Then
 1 = L(x) <= m L(h), so L(h) >= p(h) / (c+1). QED

**4. What it gives.** Suppose words r1, ..., rk are nearly free on generators in simple groups K_n, for ANY lengths L_n with largest value 1. Then
 they are nearly free for p as well. So for errors only one price list matters per simple group, and it is a count.

**5. What happens to the errors.** One constant factor c+1.

**6. Walls.** 1: p is a count of elements, so it needs a finite group. 2, 3, 4: nothing is contradicted here, this is a frame. 5: the bad corner is
 exactly the case "p small, L not small", see 7. 6, 7: finitely many words, one constant. 8: p is bounded, nothing is asked to grow. 9: covers
 shuffles and matrices over finite fields. 10: c does not depend on the size.

**7. What is missing.** Errors pass from L to p, but "g^ stays away from 1" does not: L(g^) >= 1/2 is possible with p(g^) -> 0. For a finitely generated
 simple group gem-otter-1 and gem-chess-3 repair this by "there is only one scale"; that needs the RELATIVE form, "x is a product of about
 p(x)/p(h) conjugates of h", which I have not proved and not looked up. And general finite groups have to be brought down to simple ones first.

**8. Length.** Half a page plus one citation. It does not produce a group. It makes the target concrete: find words with
 p(w(g)) <= C max p(ri(g)) in all finite simple groups, though w is not 1 where all ri are 1.
