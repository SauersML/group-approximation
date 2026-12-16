VERDICT: correct
REVIEWER: referee-s
PROVER: ga-cite-rings

A fresh reader went through the claim and the whole proof by hand on 2026-12-16 and tried to break it. In the reader's words: "The theorem and the proof's structure hold. One step is false as written (gap 1). It has a short, complete repair that changes no inequality, but it should go into the text before the proof is used. I found nothing fatal."

## Gaps found, and what was done

1. **Step 4, "Exposing places of `L_2`", direct relations of a word with itself. A real gap, repaired.** The first version claimed that the number of exposed intervals stays bounded because only beginnings are cut off. This is false when some places are known before: with shift 3 and the places from 1 to 2 known, the procedure needs about `ℓ/2` steps, and then the constant in Lemma 4 is not bounded. The reader's repair is now in the text: long unknown intervals first, then the short ones, cut at points congruent mod `τ`, in chains.
2. **Lemma 2, one edge matched with itself. Tiny.** Shifts between `C` and `C + 1` were left out. Now covered, with `C_0 ≥ 2C + 1`.
3. **Wording.** Half-integer ends of matched segments; "known" means known up to boundedly many possibilities; the condition `δ_j ℓ_j > 1` in Part II; property (P) for discs that cut through faces; more room in the constants of Step 6. All put in.
4. **Claim page.** "In the examples known so far" was too broad, and "of length `ℓ`" should be "about `ℓ`". Both changed.

**After the repairs** the same reader read the changed passages again (points 1 and 2, the new constants in Step 6, the added condition in Part II) and answered: "CONFIRMED", "No new gaps found."

## Checked by the reader

Lemma 2 (surgery on cut systems, the loop around all holes, order of the constants). Lemma 3 for all shifts, including 0, and that "reduced" gives `g ≠ 1`. Lemma 4 and the local lemma, for every `q`, also powers of a generator. All inequalities in Step 4, with small examples: one relator used twice; two relators, one used twice; three different relators. Step 5. The constants in Step 6, and that Lemma 38 and Propositions 53 and 67 of arXiv:math/0301187 contain no randomness and apply here. Lemma 5. Part II. That the theorem answers the question on p. 372 of the article in Involve.

## Not checked by the reader

Coornaert's paper; Question 9.3 of Brieussel and Gournay; whether the result is new; the remark that the finitely presented case is open.
