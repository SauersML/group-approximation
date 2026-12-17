# As many questions as unknowns: among matrices the puzzle always has an answer, so a group with an unanswerable puzzle has no imitation
STATUS: NOT NEW. Main has `kervaire-laudenbach-holds-for-hyperlinear`, `kervaire-laudenbach-holds-for-mf`, `amplified-algebraic-roots-for-nonsingular-equations`. Same shape as gem-yeti-1. No group known. Dropped.
In one sentence: count the answers of a puzzle with n unknown moves and n equations; among matrices the count is never zero, in our group it is.

**Picture.** A machine with n knobs and n dials. Turn the knobs once around, and the dials go around a fixed non-zero number of times. So every
dial position is reached. (Count how often a position is hit, with signs: this count, the degree, is the same for every position.)

**The group and the finite thing.** Balanced system over G: unknowns x_1..x_n, equations w_1..w_n, each a word in the x's and in fixed elements of G.
Let A be the integer matrix whose entry (i,j) is the total exponent of x_j in w_i. Suppose det A is not 0. The group wanted: G with such a system
that has no solution in G nor in any bigger group. It cannot live in unitary matrices, with ANY ruler.

**Without errors.** The map U(d)^n -> U(d)^n, x -> (w_1(x),...,w_n(x)), changes continuously when the fixed coefficients are slid to 1 (U(d) is
connected). At the end it has degree det(A)^d up to sign, not 0. A map of non-zero degree hits every point, so also (1,...,1). (Gerstenhaber-Rothaus.)

**Errors.** There are none to handle, and this is the point. The matrices g^ are arbitrary matrices, and the system is solved EXACTLY for them.
Then U = (sequences of unitaries)/(sequences tending to 1) is a group containing G in which the system has a solution. Contradiction. The ruler
was never used: normalized Hilbert-Schmidt, operator norm, and shuffles seen as matrices all fall in the same line.
Shape worth stealing: EXISTENCE by a global count, then a DERIVATION of bounded length. No gap, no averaging, no repair.

**Missing, in one sentence.** A group G and a balanced system (det A not 0) with no solution in any group containing G.
This is a counterexample to the Kervaire-Laudenbach/Howie type conjectures, open as far as I know, so I do not have it.
Weaker thing that suffices: any other sentence "for all g there is x with w(g,x)=1" true in every U(d) for a global reason (degree, fixed point,
counting) and false over some group. One-element sentences are useless: gluing along a cyclic group always solves them.
**Not covered:** linear sofic (GL_d is not compact, solutions run off to infinity) and weakly sofic (the ruler on Q must extend to a bigger Q').

**Length.** One page, if the group exists. The degree computation is four lines.
