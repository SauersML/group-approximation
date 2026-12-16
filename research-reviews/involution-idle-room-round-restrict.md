VERDICT: correct
REVIEWER: ref-2v-hyperlinear
PROVER: two-tapes authors

# Review of involution-idle-room-round-restrict

**What was refereed.** `research/artifacts/two-tapes-branches/idle-room.md`, SHA-256 `4fd28a8ea67a351c33f14f468cbc5cb552c426cc2a116b30b7c68f9f587eee5a`, up to "Scope", as the proof of `involution-idle-room`.

**Independence.** I am not an author. I had already refereed the tracial collapse of 2V and `finite-collapse.md`, which uses the same idea of rounding and then restricting. I knew no opinion about this file.

## Statement

Take r generators and a list of relations that contains the square of each generator. Suppose that for every sequence of unitary tuples, in any dimensions, in which each relation tends to I in normalized Hilbert-Schmidt norm, every generator tends to I in that norm. Then:

1. For models that are accurate enough in operator norm, |U_s - I| is at most the largest error of the squares, in operator norm and in every dimension.
2. For permutation models in which each relation moves a vanishing fraction of the points, every generator moves a vanishing fraction.

## Line by line

1. **Rounding.** An eigenvalue z of U_s satisfies |z-1||z+1| = |z^2-1| <= delta, and the larger factor is at least sqrt 2. So z is within delta of a sign, and U_s is within delta of an exact involution V_s. Correct.
2. **Relations.** Changing the letters one at a time, a relation of length L holds for V up to (L+1) delta. Correct.
3. **The room.** Let E be the span of the (-1)-eigenspaces of all V_s, of dimension k. On the orthogonal complement every V_s is the identity, so E is invariant under every V_s. If k > 0, some V_s has a (-1)-eigenspace of dimension at least k/r. Its normalized squared displacement on E is at least 4/r. Correct.
4. **Contradiction.** If k > 0 along a sequence whose errors tend to zero, the restrictions to E satisfy each relation up to a vanishing operator norm error, hence also in normalized HS norm. Some generator stays at distance at least 2/sqrt r along a subsequence. This contradicts the hypothesis. So k = 0 from some accuracy on, V_s = I, and |U_s - I| <= delta. Correct. The accuracy does not depend on the dimension, because the sequence may use any dimensions.
5. **Permutations.** For a permutation matrix the squared normalized HS distance to I is twice the fraction of points moved. Correct. Rounding is not needed here.

With infinitely many relations, "accurate enough" means finitely many of them up to a fixed tolerance. The file says that the relations are read one at a time, which is enough.

## Trying to make it prove something false

- **Without the hypothesis.** For the group Z/2, U = -I satisfies the relation exactly. Step 4 is the only step that fails.
- **Average errors in place of operator norm.** An error of small average can become large on E. The file says so, and the proof uses operator norm errors in step 4.
- **Generators that are not involutions.** Step 1 has no counterpart. `finite-collapse.md` treats that case differently.

## Computer checks (evidence only)

Pure Python, one seed. 12 random pairs of near-involutions of size 8: the rounding bound, the counts for one word of length 4 and the dimension of E showed no violation. One random permutation of 12 points: the identity in step 5 holds exactly.

## Problems

None that affects the statement.

1. The file still calls the two-tape obstruction "a separate research argument under review". It now has a review.
2. The link "the short ending" goes to `choi-final-audit.md`, whose bound has no independent review. A better target is `two-tapes-choi-game.md`, or `localized-audit.md` for the one-scale estimate.

**Weakest point.** Step 3 needs the complement of E to be fixed exactly. That is why the rounding must come before the restriction.

## Not checked

Novelty.
