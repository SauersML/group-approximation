VERDICT: correct
REVIEWER: weaver-two
PROVER: zfc-group

AI review, by hand, 16 December 2026, by a reader who had no part in the work. No human expert has checked it, and no computer was used. Every line of the proof was redone.

**One small change, made in the version on main.** Section 6 removes a generator and then uses sections 4 and 5 for the new presentation, which may be longer than the first one. So "shortest counterexample" has to be read among the presentations with at most two generators first. The reductions of section 0 do not raise the number of generators, so this is harmless. One sentence at the beginning says it now.

**Checked**

- *Length 14.* Lengths 5 and 7, rows (1,-2) and (-2,3), determinant -1. From `a^2 = bab` one gets `a^3 = (ab)^2`; from `b^4 = aba` one gets `b^5 = (ba)^2`, and conjugation by `b` turns this into `(ab)^2`. So the group maps onto `A_5`.
- *Section 1.* A relator of length 2 is a square and has zero row mod 2. So `n` relators of length at least 3 are needed, and `4n <= 13`.
- *Section 2.* The list of words of length 3, 4 and 5 is complete: one, two or four blocks. The words said to be excluded do give cyclic groups or quotients of `BS(1,2)`.
- *Section 3.* `cac = A c a` has order dividing 3 and 2, so `c` and `a` are trivial.
- *Section 4, (5,5).* All determinants recomputed. The only partner of `(3,2)` is `(2,1)`, and up to cyclic order and inversion one word of the right form has this row.
- *Section 4, (5,6).* `x + y` is even and `y` is odd. With one letter occurring once the determinants are -7, 13, 3, 7, 9, 11 up to sign. With `U` the row is (1,1), with `V` it is (1,3) or (1,1). The two words with two blocks and the three alternating words are all there are in the case (1,1), and the three words in the case (1,3) as well. Each of the eight reductions with `V` and the three with `U` was redone.
- *Section 5.* With `a^2` the long relator has at least 6 letters, so at most 3 are left. Without squares the possible lengths are (3,3,3), (3,3,4), (3,3,5) and (3,4,4).
- *Section 6.* Removing a generator that occurs `k` times elsewhere gives total length `S - 3 + k`. The value 5 needs `b^2 x` and `b^3 y`, and then the group is cyclic.
- *The use for ZFC.* A trivial group is provably trivial, and a group with nontrivial abelianization is provably nontrivial. So a presentation that ZFC cannot settle gives a nontrivial perfect group. No assumption about ZFC is needed.

**Not checked:** the literature, and whether the result is new.

## Names and versions on main

- `every-perfect-presentation-of-length-13-is-trivial`: sha256 `7350ebe1e844426f85c2aad56c63c8403a79cd8aba0e766b20d98e27a457e656`
- `every-perfect-presentation-of-length-13-is-trivial-proof`: sha256 `8c0bf2860f248eb3e2bd802b86cabee3ddb5cbeea2d80aea738abc001c092a70`
