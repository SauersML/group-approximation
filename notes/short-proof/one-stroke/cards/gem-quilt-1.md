# gem-quilt-1. The square that contains its own quarter
STATUS: open hole, and I do not believe in it. Same family as gem-chess-1, gem-pebble-2, gem-sphinx-2, gem-otter-3. The version with a strict gain
(C < 1) is dead for average rulers, see the status of gem-chess-1. The version here (C = 1) is not covered by that argument, but nobody has a group for it.
1. **One sentence.** If every imitation of G can be cut into smaller imitations of G that are, on average, no worse, then there is no imitation at
   all, because a smallest one cannot exist.
2. **Picture.** A square cut into four squares. Mistakes are ink spots on the big square. Some small square is at most as spotty as the big one.
   Cut that one again. After finitely many cuts the square is smaller than one card.
3. **Group and finite thing.** A group G with a central z, z^2 = 1, elements e, t with e^2 = 1 and t e t^-1 = z e, and a self-copy
   phi : G -> G with phi(z) = z whose image commutes with e. Finite thing: d x d unitary matrices in which z is -1. No rulers yet.
4. **Without errors.** e has eigenvalues +1 and -1 equally often (t swaps them). phi(G) keeps both halves. So each half is again an imitation of G
   with z = -1, of dimension d/2. Repeat: d/2, d/4, ... contradiction. (Same thing with shuffles: e has no fixed card, look at its two-card orbits.)
5. **With errors.** Let D = weighted sum over the relators r of (1 - Re tr r). D is an average over the diagonal, so the mean of D over the two halves is
   D of the restricted model: one half is no worse than the mean. This is the whole charm: cutting costs nothing. The only cost is the passage from
   G to phi(G), D(M after phi) <= C D(M). With C = 1 the proof is finished. With C > 1 one gets only "error eps needs size at least eps^(-1/log2 C)".
6. **Walls.** Written before reading WALLS.md. Wall I found myself: if phi sends each relator to a conjugate of one relator (that is C = 1 for free), then in all
   examples I can write down phi is onto, and then e would be central. In a free product of Z/2's I checked the case where the relators are the
   translates of [e, phi(s)]: phi has finite order there.
7. **Missing, exactly.** A group G as in 3 with weights on its relators such that D(M after phi) <= D(M) for all finite M with small D. Also enough:
   any repair step that wins back the factor C and costs less than half of the dimension.
8. **Length if the hole is filled.** One page.
