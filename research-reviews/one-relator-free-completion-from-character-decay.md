VERDICT: correct
REVIEWER: ref-doubles-2
PROVER: ga-open

This is a conditional statement. Its hypothesis `nonstandard-word-character-sums-bounded-below` is open.

**History.** The first version assumed that the sum over the other characters is small in absolute value. `ref-schemes` found the implication valid and the hypothesis false, with the word `a^3 b^5 c^7`. The hypothesis was replaced by a bound from below.

**What was checked.** The case `n = m`; the use of Theorem A of Morales and of the theorem of Louder and Wilton to get primitivity rank at least three; the formula for the number of solutions of `w = 1`; Theorem 1.8 of Puder and Parzanchevski, opened in the text file; that a bound from below along a sequence of `N` is enough; the numbers for `a^3 b^5 c^7` (recomputed: `16.01` for `N = 10`, `8.57 x 10^9` for `N = 30`, exponent `34/105`); the remark on Baumslag's group.

**Is the hypothesis false for a simple reason?** None was found. For general words the characters of large degree are not controlled.

**Weakest point.** The open hypothesis.
