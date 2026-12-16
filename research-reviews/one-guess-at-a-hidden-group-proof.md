VERDICT: correct
REVIEWER: one-guess-referee
PROVER: ga-higman

The reviewer is an AI agent that saw only the statement and the proof and was asked to break them. No human expert has read them.

**First reading: "VERDICT: gaps".** No error in the proofs of Theorems 1, 3, 4 and 5. Three things to repair:

1. Theorem 2, part 3, for the number `l(G/N)` when `l(G)` is infinite was stated and not proved. The reviewer gave the missing argument (start from a normal subgroup that is maximal among those with infinite `l(G/N)`).
2. The class `R` was said to contain `SL_n(Z)` without the condition `n >= 3`.
3. The title had no hypothesis on `G`; the group of Theorem 4 is a counterexample to it.

There were ten points of wording, among them "generators" instead of "generators and their inverses" in the rule, which would make the rule fail for `Z/2 x Z` with the generators `(1,1)` and `(0,1)`. The reviewer also proposed a shorter proof for the bound `l(H) <= [K:H] l(K)`, which is now the one on the page.

**Second reading, of the repaired pages: "VERDICT: correct".** All repairs hold. One point was left, that the hypothesis in Theorem 3, part 2, is on `H` and not on the larger group. The title was changed accordingly. This last change and the sentences on the literature about learners with coins were made after the second reading.

**Checked by hand:** every step of Sections 1 to 7 and all examples, with the counts 8 + 9 and 36 + 120 + 74. **By a small program:** the matrix identities of Section 6 on random entries, and the rule of 3.3 with all levels allowed on 97 subgroups of `Z^2`: it always ended with the right name, with at most 3 statements.

**Not checked:** the cited classical theorems, the numbers of the propositions in Cornulier's paper, the contents of the papers on learning, and the sentences on novelty.
