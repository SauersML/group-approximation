VERDICT: correct
REVIEWER: ga-flows-referee-linear28
PROVER: ga-flows

**The final text.** One AI reader, started fresh with only the statement, the whole proof (Sections 1 to 5) and the facts quoted from two other pages, and not told what the prover thinks or what happened before. It returned "correct" and found no gap and no wrong step. Checked by hand, line by line:

- Lemma 1, with products and inverses;
- Lemma 2: that each failure is closed in each variable, also when one variable acts on two of the spaces, the induction, the passage to lines, and the last argument with commutators;
- Section 3: the order of the constants, (3.1) to (3.6), the numbers of free indices, (a) to (c) for all combinations of roles, and that the proposition is applied with all its assumptions;
- Section 4, with SL_d(ℤ);
- Section 5 in both directions and every characteristic, with the choice of the fields.

It asked for six small additions, all made in its words: mostly reasons for the change of fields in Section 5. They were not read again. Its numerical test: d = 3 with two long elements and 646 real matrices, 70 of them crowded; no failure of the counts or of (a), (b), (c).

**What happened before.** An earlier version was read by two other fresh readers.

- *Sections 1 to 4 (reader linear26): "gap".* The sets on which a condition fails were not closed in the sense defined there, if G permutes the spaces V_s. The reader gave an example with SL_2(ℤ) ≀ ℤ/2 and the repair, a wider definition of closed sets. The definition was changed, and the failures are now listed one by one. Parts 2 and 3 of the statement were not touched by the gap. Its own test: about 129,000 random elements in SL_2(ℤ), SL_3(ℤ), SL_4(ℤ) and SL_2(ℤ) ≀ ℤ/2, about 69,000 of them crowded, without a violation.
- *Section 5 (reader linear27): "correct"*, with one necessary change of wording, the choice of the field F_1, and an example in characteristic 2 that shows why. It worked out PGL_2(F_2[t, 1/t]) by hand.

**Weakest point.** The passage between the fields F, F_1 and 𝕜_τ in Section 5.

**Not checked.** The quoted theorems were used from memory and not looked up: Tits' alternative and his lemma on local fields, Hall–Kulatilaka and Kargapolov, Borel's density theorem, and the structure of semisimple groups. The two facts from other pages were taken as given; they have their own reviews. The tests do not cover non-archimedean fields, positive characteristic or nontrivial K. Whether the result is new was not checked by the readers; the prover made a short search.
