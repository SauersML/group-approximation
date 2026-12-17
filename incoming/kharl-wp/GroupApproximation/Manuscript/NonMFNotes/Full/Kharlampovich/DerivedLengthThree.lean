import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.Backward.SecondDerived
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.WordProblem

/-!
# A finitely presented group of derived length three with undecidable word problem

`thm:fixed-radical-membership` of `non_mf_group_notes.tex` uses Kharlampovich's finitely
presented solvable group *of derived length three* with undecidable word problem.
`WordProblem` proves this with "at most three".  Here the length is exactly three
(`exists_presentation_derivedLength_three_wordProblem_undecidable`): the second derived
subgroup of the group is not trivial (`KMS.Backward.derivedSeries_two_ne_bot`).
-/

namespace GroupApproximation.Full.Kharlampovich

open Computability PresentationCodes AdianRabinWordProblem

/-- **Kharlampovich's theorem, with the exact derived length.**  There are finitely many
generators and a finite set `R` of relators such that the third derived subgroup of the
presented group is trivial, the second is not, and no algorithm decides which words in the
generators and their inverses are trivial in the group.

Unconditional: no hypothesis, and no literature input. -/
theorem exists_presentation_derivedLength_three_wordProblem_undecidable :
    ∃ (n : ℕ) (R : Finset (FreeGroup (Fin n))),
      derivedSeries (PresentedGroup (R : Set (FreeGroup (Fin n)))) 3 = ⊥ ∧
      derivedSeries (PresentedGroup (R : Set (FreeGroup (Fin n)))) 2 ≠ ⊥ ∧
      ¬ ComputablePred fun w : List (Fin n × Bool) =>
        PresentedGroup.mk (R : Set (FreeGroup (Fin n))) (FreeGroup.mk w) = 1 := by
  obtain ⟨c, K, _, M, ⟨e⟩, hK, hc⟩ := exists_code_khGroup_wordProblem_not_computablePred
  refine ⟨genCount c, relatorFinset c, derivedSeries_three_eq_bot_of_equiv M e, fun h => ?_,
    not_computablePred_presentation_wordProblem hc⟩
  have h2 : derivedSeries (KMS.KhGroup M) 2 = ⊥ := by
    rw [← map_derivedSeries_eq (f := e.toMonoidHom) e.surjective 2]
    exact (congrArg (Subgroup.map e.toMonoidHom) h).trans (Subgroup.map_bot e.toMonoidHom)
  exact KMS.Backward.derivedSeries_two_ne_bot M ⟨0, hK⟩ h2

#audit_axioms GroupApproximation.Full.Kharlampovich.exists_presentation_derivedLength_three_wordProblem_undecidable

end GroupApproximation.Full.Kharlampovich
