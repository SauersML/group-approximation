# gem-kite-1: Two bits in the room of one (Banach-Tarski for memory)
In a finite town every house has one lamp; nobody can store two free bits per house in one lamp per house, but in the right infinite town a purely local rule can.

1. IDEA. Banach and Tarski make two balls from one. Do it with information instead of points: a local rule that packs 2 bits per site into
   1 bit per site and can be undone by another local rule. A finite town of N houses has 4^N < 2^N against it.
2. PICTURE. Every house writes one bit, looking only at the two-bit notes of its neighbours. From the lamps of its neighbours every house
   recovers its own note.
3. GROUP AND FINITE THING. A group G with finite alphabets |B| > |A| and local (= continuous, G-equivariant) maps
   g: B^G -> A^G and f: A^G -> B^G with f(g(y)) = y for all y. Finite thing: a set of N points.
4. WITHOUT ERRORS. On N points the same local rules give f(g(y)) = y for all y in B^N, so |B|^N <= |A|^N. Wrong.
5. ERRORS. All of them, in one line. If a share e of the points has a bad neighbourhood, y is recovered outside those points, so
   |B|^((1-e)N) <= |A|^N, i.e. (1-e) log|B| <= log|A|. Wrong for small e. No constants, no gap, no averaging.
6. WALLS. Not read yet when this was written.
   - Only injectivity of g is needed: B^G is compact, so the inverse on the image is local, and it extends to A^G.
   - Linear form: matrices over F_p[G] of size 1x2 and 2x1 whose 2x2 product is the identity. This also kills linear sofic over fields of
     characteristic p. Over the complex numbers it is impossible for every group (Kaplansky, by the trace), so it cannot see hyperlinear.
7. MISSING. A group G with an injective local map B^G -> A^G, |B| > |A|. This is a strong failure of Gottschalk's surjunctivity. I have none.
   What I checked: take the linear form over F_2, one product with supports of odd size n, and pair off the n^2 products. That gives about
   n^2/2 square relators on 2n letters. Seen as a square complex, the corners between two x-letters number (n^2-1)/2 while only n(n-1)/2
   different corners exist, so at least (n-1)/2 of them coincide. So the complex is never non-positively curved in the naive way, and small
   cancellation does not give the group for free.
   Added after reading the graph: `direct-finiteness-fails-in-every-positive-char` (a preprint, cited there) gives groups with ab = 1 and
   ba not 1 over F_p. That is a local rule that never forgets and is still not onto. It is weaker than two bits in the room of one, and it is
   the subject of gem-lichen-2. I have not derived the two-bit form from it.
8. LENGTH if the group exists: half a page plus the construction of the group.
