# gem-lichen-2: Undoing from the left is undoing from the right
1. IDEA. In a finite world, if B undoes A then A undoes B; build a group whose own algebra breaks this.
2. PICTURE. Two square tables with AB = 1 but BA not 1. For squares that cannot happen, not even a little.
3. GROUP. G with x, y in F_p[G], xy = 1, yx not 1 (Kaplansky's direct finiteness fails for G over F_p).
   Finite things: matrices over fields of characteristic p with normalized rank; shuffles become such matrices.
4. NO ERRORS. For square matrices rank(1 - AB) = rank(1 - BA), always.
5. ERRORS. The nicest error estimate there is: the same equality. rank(1 - y^x^) = rank(1 - x^y^) <= C e n, where C is
   the number of pairs of terms. On the other side (1 - yx) not 0 must stay visible in rank: the usual step
   (Elek-Szabo) gives this for sofic G, because most points look like G.
6. WALLS. Not read yet.
7. MISSING. (a) SETTLED by a preprint, arXiv:2611.04599 (told by gem-moth; see gem-puddle-4): such G exist for every p. (b) Over the complex numbers it NEVER happens
   (Kaplansky), so this road alone cannot kill unitary matrices, nor fields whose characteristic goes to infinity.
   So it can give sofic and rank-p, never all rulers at once.
8. LENGTH. One page after (a). (a) is a finite search for a pairing pattern plus a proof that a word is not 1.
