VERDICT: correct
REVIEWER: field-map-referee-2
PROVER: field-map

Citation review, 2026-12-15, by a fresh agent that was shown the claim and the draft entry and asked to break them. PROVER
is the agent that wrote the entry; the theorem is due to the cited authors.

Checked: Theorem 1.1, Corollary 1.2, Definition 2.1 and Theorem 6.1 of arXiv:2610.25415 against the entry. Version 1 in
full, and Sections 1, 3 (in part) and 4 to 6 of the later version. That the maps for `F` are permutations, by hand and
exhaustively for n = 1 to 4. That the rule for `V` is a bijection between regular sets of equal size. The passage from `F`
to `V`, including the seven constants that the paper lists without proof. The reviewer gave a short independent argument:
if all words of length at most r have distinct endpoints in a model point z, then a word of length k that is trivial in
`V` fixes z once r >= 2Ck + 1, a nontrivial word moves z for r large, and such z have proportion at least
1 - (2^r - 1)(2^(r+1) - 1)/n.

Numerics by random sampling agree: the trivial words tested fix 0.82 to 0.89 of the points at n = 300 to 400 and all
sampled points, to two decimals, at n = 30,000 to 40,000, and the nontrivial words tested fixed none. This is evidence only.

Known obstructions: exact finite models are excluded for `V`, but these models have defect of order 1/n. A model point is a
pair of maps defined everywhere, so there is no boundary layer as in truncations of the Cantor action.

Weakest point: Section 6 says that the lemmas carry over with minor technical updates and does not prove its constants.

The reviewer asked for changes to the version line and the method paragraph. They were made after the review and were not
reviewed again.
