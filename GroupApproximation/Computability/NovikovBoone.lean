import GroupApproximation.Computability.BooneWordProblemUndecidable

/-!
# Novikov--Boone, in full

> There is a **finitely presented** group whose word problem is undecidable.

Unconditionally, with no hypothesis and no literature input.  The undecidable
source is Mathlib's `ComputablePred.halting_problem`; every step between it and
here is in this repository.

## What is stated

The input of a word problem is a *word*, a list of letters, and the group and
its presentation are fixed.

* `exists_code_wordProblem_not_computablePred`: there is one presentation code
  `c`, that is, a number of generators and a finite list of relators, such that
  no algorithm decides which words are trivial in the group of `c`.
* `exists_finitelyPresented_wordProblem_not_computablePred`: the same without
  codes.  There is a finitely presented group `G` such that for **every** finite
  list of generators `x 0, …, x (n - 1)` of `G` no algorithm decides which words
  in them are trivial.  (A finitely presented group has such lists, so this is
  not empty.)  The step from the first statement to this one is
  `computablePred_wordProblem_of_generators`: the choice of generators does not
  matter.

## A warning about sequences of elements

Until 2026-12-16 this file stated only that some sequence `g : ℕ → G` of
*elements* of a finitely presented group has `fun m => g m = 1` not computable.
That is true for a trivial reason, already in the group with two elements: let
`g m` be `1` exactly for the `m` in a set that is not computable.  Nothing there
asked for `g` to be computable.  In the statements below there is no sequence at
all.

## The proof

* `BooneGroupGoodness.conj_k_finalTw_eq_iff` is Simpson's Theorem 8: for every
  modular machine, `k` commutes with `t(α,β)` in `G_M` exactly when `(α,β)`
  halts.
* `ModularMachineConfigHalting` gives a machine for which no algorithm decides
  which configurations halt.
* `BooneGroupCode.finalGroupCode` is a code for `G_M`.
* `exists_boone_words` gives a **computable** map from configurations to words of
  this code which are trivial exactly when the configuration halts.

The route is Aanderaa--Cohen modular machines in Simpson's writeup rather than
Boone--Britton; Britton's Lemma itself is used in exactly one place, the
good-subgroup lemma of S4.
-/

namespace GroupApproximation
namespace BooneGroup

open Computability PresentationCodes AdianRabinWordProblem

/-- **Novikov--Boone, for one presentation code.**  There is a finite
presentation such that no algorithm decides which words are trivial in its
group.  The input of the algorithm is the word; the presentation is fixed.

Unconditional: no hypothesis, and no literature input. -/
theorem exists_code_wordProblem_not_computablePred :
    ∃ c : PresentationCode,
      ¬ ComputablePred fun w : List (ℕ × Bool) => WordProblem c w := by
  obtain ⟨mm, hmm⟩ := exists_modularMachine_config_halting_not_computablePred
  have hM : (mm.size : ℤ) ≠ 0 := by
    have h := mm.size_pos
    exact_mod_cast h.ne'
  obtain ⟨w, hw, hspec⟩ := exists_boone_words mm hM
  exact ⟨finalGroupCode mm hM, fun h =>
    hmm ((MarkovMFConsequences.computablePred_comp h hw).of_eq hspec)⟩

/-- **The choice of generators does not matter.**  If an algorithm decides which
words in *some* finite list `x` of generators are trivial in the group of `c`,
then an algorithm decides the word problem of the code `c`: replace each letter
of `c` by a word in `x`, from a finite table. -/
theorem computablePred_wordProblem_of_generators (c : PresentationCode) {n : ℕ}
    (x : Fin n → Carrier c) (hx : Subgroup.closure (Set.range x) = ⊤)
    (h : ComputablePred fun w : List (Fin n × Bool) =>
      FreeGroup.lift x (FreeGroup.mk w) = 1) :
    ComputablePred fun w : List (ℕ × Bool) => WordProblem c w := by
  have hsurj : Function.Surjective (FreeGroup.lift x) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hx, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeGroup.of i, by simp⟩
  have hword : ∀ q : Fin (genCount c) × Bool, ∃ u : List (Fin n × Bool),
      FreeGroup.lift x (FreeGroup.mk u) =
        PresentedGroup.mk (relatorSet c) (FreeGroup.mk [q]) := by
    intro q
    obtain ⟨y, hy⟩ := hsurj (PresentedGroup.mk (relatorSet c) (FreeGroup.mk [q]))
    exact ⟨y.toWord, by rw [FreeGroup.mk_toWord, hy]⟩
  choose u hu using hword
  have hletter : Primrec fun i : ℕ => letterOf c i :=
    Primrec.fin_val_iff.mp
      (Primrec.nat_mod.comp Primrec.id (Primrec.const (genCount c)))
  have hsub : Primrec fun w : List (ℕ × Bool) =>
      w.flatMap fun p => u (letterOf c p.1, p.2) :=
    Primrec.list_flatMap Primrec.id ((Primrec.dom_finite u).comp
      (Primrec.pair (hletter.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))).to₂
  have heval : ∀ w : List (ℕ × Bool),
      FreeGroup.lift x (FreeGroup.mk (w.flatMap fun p => u (letterOf c p.1, p.2))) =
        PresentedGroup.mk (relatorSet c) (wordOf c w) := by
    intro w
    induction w with
    | nil =>
      exact (map_one (FreeGroup.lift x)).trans
        (map_one (PresentedGroup.mk (relatorSet c))).symm
    | cons p w ih =>
      have h1 : wordOf c (p :: w) =
          FreeGroup.mk [(letterOf c p.1, p.2)] * wordOf c w := by
        simp only [wordOf, FreeGroup.mul_mk, List.map_cons, List.singleton_append]
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, ih, hu, h1, map_mul]
  exact (MarkovMFConsequences.computablePred_comp h hsub.to_comp).of_eq fun w => by
    rw [heval w]
    exact Iff.rfl

/-- **Novikov--Boone.**  There is a finitely presented group whose word problem
is undecidable: for every finite list `x` of generators, no algorithm decides
which words in them are trivial.

Unconditional: no hypothesis, and no literature input. -/
theorem exists_finitelyPresented_wordProblem_not_computablePred :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
      ∀ (n : ℕ) (x : Fin n → G), Subgroup.closure (Set.range x) = ⊤ →
        ¬ ComputablePred fun w : List (Fin n × Bool) =>
          FreeGroup.lift x (FreeGroup.mk w) = 1 := by
  obtain ⟨c, hc⟩ := exists_code_wordProblem_not_computablePred
  exact ⟨Carrier c, inferInstance, inferInstance, fun _ x hx h =>
    hc (computablePred_wordProblem_of_generators c x hx h)⟩

/-- The same statement under the name that the lists for the manuscript use. -/
theorem exists_finitelyPresented_wordProblem_undecidable :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
      ∀ (n : ℕ) (x : Fin n → G), Subgroup.closure (Set.range x) = ⊤ →
        ¬ ComputablePred fun w : List (Fin n × Bool) =>
          FreeGroup.lift x (FreeGroup.mk w) = 1 :=
  exists_finitelyPresented_wordProblem_not_computablePred

end BooneGroup
end GroupApproximation
