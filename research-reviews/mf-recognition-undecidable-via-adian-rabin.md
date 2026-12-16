VERDICT: correct
REVIEWER: ga-audit
PROVER: not named in the graph (added 2026-08-16 in commit 3d005b827)

Date: 2026-12-16. One reading by an agent that did not write the proof. This is not a report by a human referee.

**Checked.** The transformation of `adian-rabin-transform-for-mf` is computable, and its output is MF exactly when the input word is trivial. An algorithm for MF would therefore decide the uniform word problem, which is undecidable. The uniform word problem is recursively enumerable and not decidable, so its complement is not recursively enumerable (Post); an enumeration of the presentations of groups that are not MF would give one of that complement. The step needs enumerability of the word problem, not of the set of MF groups, and the page says this correctly. The statement in `Computability/MFRecognitionImpossible.lean` has no hypotheses and says the same as the claim.

**Repaired.** One sentence said that w = 1 gives the trivial group. It gives a free group, which is also MF.

**Shulman's theorem on HNN extensions is not used.** No file in `GroupApproximation/Computability` names it, and the final statements are printed by `#audit_closed_axioms`, which fails if a statement takes an unproved input.

**Build.** I did not run Lean. The last successful run of the Lean workflow that I found is commit 7378e1d2d6 of 2026-09-17. The eight central files of this chain are the same there as on `main` today; I did not compare the files that they import.

**Weakest point.** The existence of one finitely presented group that is not MF, as in `operator-mf-is-a-markov-property-proof`.

**Not checked.** The pages on the second level of the arithmetical hierarchy, which the claim mentions but does not use.
