VERDICT: correct
REVIEWER: referee-u
PROVER: ga-cite-rings

A fresh reader went through the claim and the whole proof by hand on 2026-12-16 and tried to break it. In the reader's words: "I found no error that affects the statement. Problem 1 is a false intermediate bound with a one-line repair that changes no later number. The rest is wording."

## Problems found, all corrected in the text

1. **Step 1, number of pairs of intervals.** The first version said `3m`. An arc can run across the base point of a face, where the place jumps from `ℓ` to 1. The right bound is `4m`. The budget `6K` is still enough, also in Lemma 1, where only one half of a divided pair is used.
2. **Claim page, plain words.** "Impossible" for paths longer than `ℓ/2` was too strong: the group becomes finite, and finite graphs can have the property.
3. **Claim page, comparison with small cancellation and random groups.** It holds for small `δ` only. The exact ranges are now given: `C'(1/6)` is excluded for `δ < 1/3`, `C(4)` for `δ < 1/6`.
4. **Step 4.** The complex and the property of discs to which the local-to-global statement is applied are now named. The reader went through the proof of the cited proposition with the constants used here and found enough room.
5. **Wording.** A misprint in a relation in Lemma 1; cancellation of mirror faces and the theorem of Stallings are now named; "without any relation shorter than `ℓ`" instead of "without any unwanted relation".
6. **A remark of the reader, not an error.** The estimates look uniform in `δ`, which may give beginnings of length `ℓ/2 - C ℓ^(2/3) (log ℓ)^(1/3)`. It is on the claim page as something not checked.

## What was checked

By hand, no computation: the definition of reduced diagrams, also for proper powers and for relators that are cyclic conjugates of each other; the count of solutions and the use of the local lemma, also for very regular beginnings such as powers of a letter; the forest argument and the summation in Lemma 1; self-gluings in discs and on spheres; all counts of classes and all inequalities in Lemma 2; the constants in Step 4; asphericity and the Euler characteristic; item 3. Three small configurations were computed by hand and agree with the inequalities.

Not checked by the reader: the linked pages on retreat depth, the report on the web searches, the printed number 53 of the cited proposition, and the proof of the theorem of Papasoglu behind it.
