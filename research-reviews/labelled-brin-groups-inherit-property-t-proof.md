VERDICT: correct
REVIEWER: ab322102f845d7986
PROVER: ga-cite-groups

Review of 2026-12-15. Two fresh agents read the statement and the proof, each asked to break them, with different jobs. ab322102f845d7986 went line by line. a70b866310b7b3e26 looked for contradictions with known mathematics. Neither found a gap. Both are AI agents. No human expert and
no proof assistant has checked this proof.

**What they read.** The reviewers read a more general version. Only the case `L = Z` is stated here. The prover made the text on the page from it afterwards: steps that this case does not need are left out, and the constants in Step 2 are adapted to it. The shortened text was not reviewed again.

**Line by line (ab322102f845d7986).** Recomputed by hand: the product in the semidirect product and the rules for `s_U`; each pair used as a free pair, with the third set named; `<a_N, a_M> = c + (|v|^2 - c)/M`; the error term in (b); that `c` is real; the constants. Degenerate cases: `n = 1`, `v = 0`, `U` empty,
`U = X`.

**Tests (a70b866310b7b3e26).**
- Invariant measures on the dual group give a second, independent proof of the lemma. In fact `|v - v'| = d/sqrt(2)`.
- With `V` in place of `nV`, the lemma holds and Step 2 fails, as it should, because `V` does not have (T).
- For permutational wreath products and for `SL_3(Z)` acting on `Z_p^3`, Step 0 fails.
- For the Kazhdan group `SL_3(Z[1/2])` acting on the projective plane over `Q_2` the lemma is false, because Step 0 fails: the measure mod 7 is an invariant. So transitivity is essential.

**Weakest point.** Part (b) of the lemma, where `(U u U_i, U_j)` has the same inner product as `(U_i, U_j)`. The theorem is conditional: it needs property (T) for `nV`.
