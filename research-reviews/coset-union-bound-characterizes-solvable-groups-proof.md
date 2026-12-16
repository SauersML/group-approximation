VERDICT: correct
REVIEWER: op-rings-ref-a
PROVER: op-rings

**What was checked.** Every line of the lemma and of both parts.

- *Lemma.* The set `I'` of pairs that pass at the other primes does not depend on how the current prime is tested, so changing one prime at a time is legitimate. `P(v(n) >= e) = q^{-e}` holds because `h_il_i` divides `L`. The empty family and `L = 1` are fine.
- *Part 1.* The pieces in a fibre really are left cosets of `H_i ∩ N` itself, not of a conjugate, because the base point `y` is taken in `X_i ∩ gN`. The index formula and both uses of the union bound have the right direction.
- *Part 2.* The three intersection points are distinct, each pair of cosets meets in exactly one point, and the two counts `a+b+c-3` and `a+b+c-2` are right.

**Sources.** arXiv 1109.4913 quotes Thompson's Corollary 3 in the form used here. I did not read Thompson's paper. Sun's Theorem 3.1 with `H = 1` gives the solvable case, as claimed. I did not repeat the novelty searches.

**Computed.**
- Splitting lemma: 54022 random families, exact arithmetic, no violation.
- `S_4`: all 824850 triples of cosets up to left translation, and 82097 larger families whose union was minimised by local search, no violation.
- `A_5`: 720 ordered pairs `(x,y)` give coprime triples; all have union `a+b+c-3` and bound `a+b+c-2`. Local search also found other violations, for example indices 6, 10, 10, 15 with union 15 against 16.
- `S_4` with `N` of order 4 and 12: about 58000 random families, both inequalities of part 1 hold separately.

**Small corrections.** In part 1, `L` is not introduced: add "where `L` is a common multiple of all `h_il_i`". In "What was known", add that Sun's theorem also covers families of subnormal subgroups in an arbitrary group; so a failure needs a subgroup that is not subnormal.

**Weakest point.** The converse rests entirely on Thompson's corollary, which is deep and is cited here through a secondary source.
