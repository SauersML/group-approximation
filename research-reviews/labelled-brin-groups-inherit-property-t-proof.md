VERDICT: correct
REVIEWER: ab322102f845d7986
PROVER: ga-cite-groups

Review of 2026-12-15. Two fresh agents read the statement and the proof, each asked to break them, with different jobs. ab322102f845d7986 went line by line. a70b866310b7b3e26 looked for contradictions with known mathematics. Neither found a gap. Both are AI agents. No human expert and
no proof assistant has checked this proof.

**Line by line (ab322102f845d7986).** Recomputed by hand: the product in the semidirect product and the rules for `s_U`, also for labels that do not commute; each pair used as a free pair, with the third set named; `<a_N, a_M> = c + (|v|^2 - c)/M`; the error term in (b); that `c` is real; the
constants, with `|v_k| >= 1 - r/e - 3^k r_0`. Degenerate cases: `n = 1`, trivial `L`, labels of finite order, `v = 0`, `U` empty, `U = X`.

**Tests (a70b866310b7b3e26).**
- The group is perfect for every `L`, so labels with infinite abelianization give no map to the integers. For `L` not finitely generated the conclusion must fail, and it does.
- For `L = Z`, invariant measures on the dual group give a second, independent proof of the lemma. In fact `|v - v'| = d/sqrt(2)`.
- With `V` in place of `nV`, the lemma holds and Step 2 fails, as it should, because `V` does not have (T).
- For permutational wreath products and for `SL_3(Z)` acting on `Z_p^3`, Step 0 fails.
- For the Kazhdan group `SL_3(Z[1/2])` acting on the projective plane over `Q_2` the lemma is false, because Step 0 fails: the measure mod 7 is an invariant. So transitivity is essential.

**Corrections made after the review** (wording only, not reviewed again): the description of the case `n = 1` on the statement page was wrong as worded; the condition in the credit to Fournier-Facio; three explanations in the proof.

**Weakest point.** Part (b) of the lemma, where `(U u U_i, U_j)` has the same inner product as `(U_i, U_j)`. The theorem is conditional: it needs property (T) for `nV`.
