import GroupApproximation.Computability.NovikovBoone
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.Backward.ConfigValue
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.Code.ExistsCode
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.Forward.Endpoint
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.MinskySim.Main
import GroupApproximation.Meta.AxiomGuard

/-!
# A finitely presented solvable group with undecidable word problem

> **Kharlampovich (1981).** There is a finitely presented solvable group whose word
> problem is undecidable.

This is an input of `thm:fixed-radical-membership` of `non_mf_group_notes.tex`.  Nothing
is assumed: the undecidable source is Mathlib's `ComputablePred.halting_problem`.

## What is stated

* `exists_solvable_presentation_wordProblem_undecidable`: there are a number `n` of
  generators and a finite set `R` of relators such that the group they present is
  solvable, of derived length at most three, and no algorithm decides which words in the
  generators and their inverses are trivial in it.  The presentation is fixed, and the
  input of the algorithm is the word.
* `exists_solvable_finitelyPresented_wordProblem_undecidable`: there is a finitely
  presented solvable group such that for **every** finite list of generators no algorithm
  decides which words in them are trivial.

## The proof

* `exists_modularMachine_config_halting_not_computablePred`: a modular machine for which no
  algorithm decides which configurations halt.  Modular machines are due to Aanderaa and
  Cohen; the library follows Simpson's account of them.
* `exists_minsky_simulating`: a deterministic Minsky machine `M` that reaches its stop
  configuration from `(α, β, 0, …, 0)` exactly when `(α, β)` halts.
* `KMS.KhGroup M`: the group `G(M)` of Kharlampovich--Myasnikov--Sapir, *Algorithmically
  complex residually finite groups* (arXiv:1204.6506), Sec. 4.1, with `p = 2`.  It has
  finitely many relators (`KMS.relators_finite`), and its third derived subgroup is trivial
  (`KMS.derivedSeries_three_eq_bot`).
* `KMS.configElem_eq_iff_equiv`: two configurations give the same element of `G(M)` exactly
  when they are equivalent under `M`.
* `KMS.exists_code_wordProblem_iff`: these equalities are a computable family of instances of
  the word problem of `G(M)`.
-/

namespace GroupApproximation.Full.Kharlampovich

open Computability PresentationCodes AdianRabinWordProblem

namespace KMS

/-- **Kharlampovich--Myasnikov--Sapir, Theorem `tmm`(b) (`p = 2`).**  Two configurations of a
Minsky machine `M` give the same element of `G(M)` exactly when they are equivalent
under `M`. -/
theorem configElem_eq_iff_equiv {K N : ℕ} (M : Minsky.Machine K N) (c d : Minsky.Cfg K N) :
    configElem M c = configElem M d ↔ M.Equiv c d :=
  ⟨Backward.equiv_of_configElem_eq, configElem_eq_of_equiv M⟩

/-- The third derived subgroup of `G(M)` is trivial. -/
theorem derivedSeries_three_eq_bot {K N : ℕ} (M : Minsky.Machine K N) :
    derivedSeries (KhGroup M) 3 = ⊥ := by
  have h1 : derivedSeries (KhGroup M) 1 ≤ QS.naSub M :=
    (derivedSeries_succ (KhGroup M) 0).trans_le (by
      rw [derivedSeries_zero]
      exact QS.top_comm_le_na M)
  have h2 : derivedSeries (KhGroup M) 2 ≤ QS.tSub M :=
    (derivedSeries_succ (KhGroup M) 1).trans_le
      ((Subgroup.commutator_mono h1 h1).trans (QS.na_comm_le_t M))
  have h3 : derivedSeries (KhGroup M) 3 ≤ ⊥ :=
    (derivedSeries_succ (KhGroup M) 2).trans_le
      ((Subgroup.commutator_mono h2 h2).trans (QS.t_comm_le_bot M (conj_x_commute M)))
  exact le_bot_iff.mp h3

end KMS

/-- A presentation code whose group has trivial third derived subgroup and whose word
problem is undecidable. -/
theorem exists_code_derivedSeries_wordProblem_not_computablePred :
    ∃ c : PresentationCode, derivedSeries (Carrier c) 3 = ⊥ ∧
      ¬ ComputablePred fun w : List (ℕ × Bool) => WordProblem c w := by
  obtain ⟨mm, hmm⟩ := exists_modularMachine_config_halting_not_computablePred
  obtain ⟨K, N, M, s, hdet, hM⟩ := exists_minsky_simulating mm
  obtain ⟨c, e, w, hw, hspec⟩ := KMS.exists_code_wordProblem_iff M s
  refine ⟨c, ?_, fun h => hmm ?_⟩
  · have hmap : (derivedSeries (Carrier c) 3).map e.toMonoidHom = ⊥ := by
      rw [map_derivedSeries_eq (f := e.toMonoidHom) e.surjective 3]
      exact KMS.derivedSeries_three_eq_bot M
    exact (Subgroup.map_eq_bot_iff_of_injective _ (f := e.toMonoidHom) e.injective).mp hmap
  · refine (MarkovMFConsequences.computablePred_comp h hw).of_eq fun p => ?_
    exact (hspec p).trans ((KMS.configElem_eq_iff_equiv M _ _).trans
      ((M.equiv_stopCfg_iff_reaches hdet _).trans (hM p)))

/-- **Kharlampovich's theorem.**  There are finitely many generators and a finite set `R`
of relators such that the presented group is solvable, of derived length at most three, and
no algorithm decides which words in the generators and their inverses are trivial in it.

Unconditional: no hypothesis, and no literature input. -/
theorem exists_solvable_presentation_wordProblem_undecidable :
    ∃ (n : ℕ) (R : Finset (FreeGroup (Fin n))),
      IsSolvable (PresentedGroup (R : Set (FreeGroup (Fin n)))) ∧
      derivedSeries (PresentedGroup (R : Set (FreeGroup (Fin n)))) 3 = ⊥ ∧
      ¬ ComputablePred fun w : List (Fin n × Bool) =>
        PresentedGroup.mk (R : Set (FreeGroup (Fin n))) (FreeGroup.mk w) = 1 := by
  obtain ⟨c, h3, hc⟩ := exists_code_derivedSeries_wordProblem_not_computablePred
  refine ⟨genCount c, relatorFinset c, ⟨⟨3, h3⟩⟩, h3, fun h => hc ?_⟩
  have hlift : FreeGroup.lift (PresentedGroup.of (rels := relatorSet c)) =
      PresentedGroup.mk (relatorSet c) := by
    ext i
    exact FreeGroup.lift_apply_of
  refine BooneGroup.computablePred_wordProblem_of_generators c
    (PresentedGroup.of (rels := relatorSet c)) (PresentedGroup.closure_range_of _) ?_
  refine h.of_eq fun w => ?_
  show PresentedGroup.mk (relatorSet c) (FreeGroup.mk w) = 1 ↔
    FreeGroup.lift (PresentedGroup.of (rels := relatorSet c)) (FreeGroup.mk w) = 1
  rw [hlift]

/-- **Kharlampovich's theorem, for all generators.**  There is a finitely presented solvable
group such that for every finite list `x` of generators no algorithm decides which words in
them are trivial.

Unconditional: no hypothesis, and no literature input. -/
theorem exists_solvable_finitelyPresented_wordProblem_undecidable :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ IsSolvable G ∧
      ∀ (n : ℕ) (x : Fin n → G), Subgroup.closure (Set.range x) = ⊤ →
        ¬ ComputablePred fun w : List (Fin n × Bool) =>
          FreeGroup.lift x (FreeGroup.mk w) = 1 := by
  obtain ⟨c, h3, hc⟩ := exists_code_derivedSeries_wordProblem_not_computablePred
  exact ⟨Carrier c, inferInstance, inferInstance, ⟨⟨3, h3⟩⟩, fun _ x hx h =>
    hc (BooneGroup.computablePred_wordProblem_of_generators c x hx h)⟩

#audit_axioms GroupApproximation.Full.Kharlampovich.KMS.configElem_eq_iff_equiv
#audit_axioms GroupApproximation.Full.Kharlampovich.exists_solvable_presentation_wordProblem_undecidable
#audit_axioms GroupApproximation.Full.Kharlampovich.exists_solvable_finitelyPresented_wordProblem_undecidable

end GroupApproximation.Full.Kharlampovich
