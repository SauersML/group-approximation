VERDICT: correct
REVIEWER: ga-audit
PROVER: not named in the graph (added 2026-08-16 in commit 3d005b827)

Date: 2026-12-16. One reading by an agent that did not write the proof. This is not a report by a human referee.

**Checked.** The definition of MF in `Sofic/OperatorMF.lean`: an injective homomorphism into the unitary sequences of matrices of positive sizes, modulo the sequences that tend to 1 in operator norm. This is the usual definition, with no condition on traces. It passes to subgroups by restriction and is invariant under isomorphism, the trivial group has it, and so a finitely presented group without it embeds in no group with it. The coding by a generator count and a list of words reaches every finitely presented group, because it need not be injective.

**Shulman's theorem on HNN extensions is not used.** No file in `GroupApproximation/Computability` names it, and the final statements are printed by `#audit_closed_axioms`, which fails if a statement takes an unproved input.

**Build.** I did not run Lean. The last successful run of the Lean workflow that I found is commit 7378e1d2d6 of 2026-09-17. The eight central files of this chain are the same there as on `main` today; I did not compare the files that they import.

**Weakest point.** Everything rests on the existence of one finitely presented group that is not MF, `ChosenNonMFTheorem.chosenFinitelyPresented_not_isOperatorMF`. That is the main theorem of the repository, with its own reviews.

**Not checked.** The proof of that theorem, which I took as given here.
