import GroupApproximation.Analysis.AmenableMFInput
import GroupApproximation.Manuscript.NonMFNotes.Full.FixedRadicalMembership.Bridge
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.SolvableAmenable
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.WordProblem

/-!
# The fixed-group radical theorem, from one input

Manuscript `non_mf_group_notes.tex`, `thm:fixed-radical-membership`:

> "There is one fixed finitely presented non-MF group `U` for which membership in
> `Res_MF(U)` is undecidable."

The printed proof uses two theorems from the literature.  Kharlampovich's theorem is
proved in `Kharlampovich.WordProblem`.  The other one, that countable amenable groups are
MF, is not proved in the library; its name there is `QuasidiagonalMF.AmenableMFInput`.  It is
the theorem of Tikuisis, White and Winter that the C*-algebras of these groups are
quasidiagonal, with the standard step from quasidiagonal to MF.  So this assumption is the
only one here, and it is used for a single group: a finitely presented solvable group with
undecidable word problem.
-/

namespace GroupApproximation.Full.NN03

open PresentationCodes AdianRabinWordProblem

/-- **`thm:fixed-radical-membership`, if countable amenable groups are MF.**  Then there is
a finitely presented group that is not MF and for which no algorithm decides which words lie
in its MF residual.

The assumption is the theorem of Tikuisis, White and Winter with the standard step from
quasidiagonal to MF.  It is not proved in the library, so this is not the closed theorem. -/
theorem notesFixedRadicalMembership_of_amenableMFInput
    (hMF : QuasidiagonalMF.AmenableMFInput.{0}) :
    ∃ u : PresentationCode, ¬ IsOperatorMF (Carrier u) ∧
      ¬ ComputablePred fun v : List (ℕ × Bool) ↦
        GroupApproximation.Full.NN02.RadicalWordCode (u, v) := by
  obtain ⟨c, h3, hc⟩ :=
    Kharlampovich.exists_code_derivedSeries_wordProblem_not_computablePred
  haveI : IsSolvable (Carrier c) := ⟨⟨3, h3⟩⟩
  exact notesFixedRadicalMembership_of_mfFactor c
    (hMF.mf (Carrier c) (Kharlampovich.isAmenable_of_isSolvable (Carrier c))) hc

#audit_axioms GroupApproximation.Full.NN03.notesFixedRadicalMembership_of_amenableMFInput

end GroupApproximation.Full.NN03
