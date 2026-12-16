VERDICT: correct
REVIEWER: harvest-ref-m
PROVER: ga-harvest

**What was read.** The reviewer is a fresh AI agent that was given the statement, the proof and the sources, and was asked to break it. The verdict was "correct after small changes". The changes are made and were not read again: the graphs in Kun's theorem have to be regular, and a sentence now says how this is arranged; and an example in the claim (where the Lemma fails) is replaced by a correct one, `Q = Z` with `k_1 = 1`.

**Checks.**
- Sections 0 and 1: every case of associativity by hand, and 6,000 random triples in each monoid, over `SL_3(Z)` and over `Z`; the `J`-classes, the generators, the stabilizers.
- Section 2: the finite quotient, all products and all separations at the points `(y, l)`.
- Section 3: inequalities (1) and (2), both pigeonhole arguments, all constants, the order of the choices.
- Section 4: the relations (R1) to (R3), the fibres, the counting; that `k^-1 a k` is the lamp at `k^-1` and lies outside `Γ`, by hand and by computer for all six matrices.
- Tests against known facts. For `Q = Z`, `k_1 = 1` a theorem of Kambites says that `N` is sofic; the only step that fails then is the use of Kun's theorem. For `P = Q` there is no contradiction, as it should be. The argument does not apply to `M`, because (R2) fails there.
- Source: Question 5.4 is quoted exactly, and the example satisfies its hypotheses with the definition of sofic on p. 2. The remark on Questions 5.2 and 5.3 is right.

**Moved after the review.** The proof in Section 3 is now, word for word, in the route of `monotone-quantities-on-kazhdan-models-are-constant`; Section 3 keeps the statement.

**Later (16 December 2026).** The result is now proved in Lean, for a simpler pair of monoids; see the claim. The paragraphs on the claim page about the Lean proof, the simpler example and the general theorem were written after this review. The Lean statement was compared with the article by a second fresh AI agent.

**Weakest point.** That `N` is not sofic rests on Kun's Theorem 1. The rest is elementary.

**Not checked.** Kun's proof and the Lean proof of it in this repository; property (T) of `SL_3(Z)`; Gruenberg's theorem; the journal reference. Three web searches found no earlier answer to Question 5.4 (excerpts only).
