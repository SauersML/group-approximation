/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.Defs

/-!
# Actions of free groups

An action of a free group is given by one permutation for each generator. This file reduces
statements about all elements of the group to the generators.

* `actionOfPerms`: the action of the free group on two generators that is given by two permutations.
* `measurePreserving_of_generators`: a measure is invariant if the generators and their inverses
  preserve it.
* `asymptoticallyInvariant_of_generators`: sets are asymptotically invariant if they are so for the
  generators; for two generators.
* `ergodicSMul_of_ergodic`: an action, of any group, is ergodic if one element acts ergodically.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped Pointwise symmDiff

namespace JewettKriegerFreeGroups

universe u w

/-- The free group on two generators. -/
abbrev F2 := FreeGroup (Fin 2)

/-- The free group with the generators `0, 1, 2, ...`. -/
abbrev FN := FreeGroup ℕ

/-- Induction over a free group. -/
theorem freeGroup_induction {S : Type u} {p : FreeGroup S → Prop} (h1 : p 1)
    (hof : ∀ s, p (FreeGroup.of s)) (hinv : ∀ g, p g → p g⁻¹)
    (hmul : ∀ g h, p g → p h → p (g * h)) : ∀ g, p g := by
  intro g
  refine FreeGroup.induction_on g h1 hof ?_ ?_
  · exact fun _ hi => hinv _ hi
  · exact fun g h hg hh => hmul g h hg hh

/-- Induction over the free group on two generators. -/
theorem free_induction {p : F2 → Prop} (h1 : p 1) (h0 : p (FreeGroup.of 0))
    (h0' : p (FreeGroup.of 1)) (hinv : ∀ g, p g → p g⁻¹) (hmul : ∀ g h, p g → p h → p (g * h)) :
    ∀ g, p g :=
  freeGroup_induction h1 (Fin.forall_fin_two.mpr ⟨h0, h0'⟩) hinv hmul

/-! ### The action that is given by two permutations -/

section Perms

variable {X : Type w} (s t : Equiv.Perm X)

/-- The homomorphism that maps the two generators to `s` and `t`. -/
def permHom : F2 →* Equiv.Perm X := FreeGroup.lift ![s, t]

theorem permHom_zero : permHom s t (FreeGroup.of 0) = s := FreeGroup.lift_apply_of

theorem permHom_one : permHom s t (FreeGroup.of 1) = t := FreeGroup.lift_apply_of

/-- The first generator acts by `s` and the second one by `t`. -/
@[reducible] def actionOfPerms : MulAction F2 X where
  smul g x := permHom s t g x
  one_smul x := congrArg (fun e : Equiv.Perm X => e x) (map_one (permHom s t))
  mul_smul g h x := congrArg (fun e : Equiv.Perm X => e x) (map_mul (permHom s t) g h)

end Perms

/-! ### Reduction to the generators -/

section Reduction

variable {X : Type w} [MeasurableSpace X] {μ : Measure X}

/-- A measure is invariant if all generators and their inverses preserve it. -/
theorem measurePreserving_of_generators {S : Type u} [MulAction (FreeGroup S) X]
    (h0 : ∀ s, MeasurePreserving (fun x : X => (FreeGroup.of s : FreeGroup S) • x) μ μ ∧
      MeasurePreserving (fun x : X => (FreeGroup.of s : FreeGroup S)⁻¹ • x) μ μ)
    (g : FreeGroup S) : MeasurePreserving (fun x : X => g • x) μ μ := by
  have h : ∀ g : FreeGroup S, MeasurePreserving (fun x : X => g • x) μ μ ∧
      MeasurePreserving (fun x : X => g⁻¹ • x) μ μ := by
    refine freeGroup_induction ?_ h0 ?_ ?_
    · have e : (fun x : X => (1 : FreeGroup S) • x) = id :=
        funext fun x => one_smul (FreeGroup S) x
      rw [inv_one, e]
      exact ⟨MeasurePreserving.id μ, MeasurePreserving.id μ⟩
    · intro g hg
      rw [inv_inv]
      exact ⟨hg.2, hg.1⟩
    · intro g h hg hh
      have e1 : (fun x : X => (g * h) • x) = (fun x => g • x) ∘ fun x => h • x :=
        funext fun x => mul_smul g h x
      have e2 : (fun x : X => (g * h)⁻¹ • x) = (fun x => h⁻¹ • x) ∘ fun x => g⁻¹ • x := by
        rw [mul_inv_rev]
        exact funext fun x => mul_smul h⁻¹ g⁻¹ x
      rw [e1, e2]
      exact ⟨hg.1.comp hh.1, hh.2.comp hg.2⟩
  exact (h g).1

/-- Sets are asymptotically invariant if they are so for the two generators. -/
theorem asymptoticallyInvariant_of_generators [MulAction F2 X] [MeasurableConstSMul F2 X]
    [IsFiniteMeasure μ] [SMulInvariantMeasure F2 X μ] {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n))
    (hA0 : ∀ n, μ (A n) ≠ 0)
    (h0 : Tendsto (fun n => μ.real (((FreeGroup.of 0 : F2) • A n) ∆ A n) / μ.real (A n)) atTop
      (𝓝 0))
    (h1 : Tendsto (fun n => μ.real (((FreeGroup.of 1 : F2) • A n) ∆ A n) / μ.real (A n)) atTop
      (𝓝 0)) : AsymptoticallyInvariant F2 μ A := by
  have hsmul : ∀ (g : F2) (B : Set X), μ.real (g • B) = μ.real B := fun g B =>
    congrArg ENNReal.toReal (measure_smul μ g B)
  refine ⟨hA, hA0, free_induction ?_ h0 h1 ?_ ?_⟩
  · have e : ∀ n, μ.real (((1 : F2) • A n) ∆ A n) / μ.real (A n) = 0 := by
      intro n
      rw [one_smul, symmDiff_self, Set.bot_eq_empty, measureReal_empty, zero_div]
    simp only [e]
    exact tendsto_const_nhds
  · intro g hg
    have e : ∀ n, μ.real ((g⁻¹ • A n) ∆ A n) = μ.real ((g • A n) ∆ A n) := by
      intro n
      have e1 : (g⁻¹ • A n) ∆ A n = g⁻¹ • (A n ∆ (g • A n)) := by
        rw [Set.smul_set_symmDiff, inv_smul_smul]
      rw [e1, hsmul, symmDiff_comm]
    simp only [e]
    exact hg
  · intro g h hg hh
    have hsum := hh.add hg
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)
      (fun n => ?_) hsum
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
    have e1 : μ.real (((g * h) • A n) ∆ (g • A n)) = μ.real ((h • A n) ∆ A n) := by
      rw [mul_smul, ← Set.smul_set_symmDiff, hsmul]
    rw [← e1]
    exact measureReal_symmDiff_le _ (measure_ne_top _ _) (measure_ne_top _ _)

end Reduction

/-- An action is ergodic if one element of the group acts ergodically. -/
theorem ergodicSMul_of_ergodic {G : Type u} [Group G] {X : Type w} [MeasurableSpace X]
    [MulAction G X] {μ : Measure X} [SMulInvariantMeasure G X μ] {g : G}
    (h : Ergodic (fun x : X => g • x) μ) : ErgodicSMul G X μ :=
  ⟨fun {_} hs hinv => h.quasiErgodic.aeconst_set hs.nullMeasurableSet (hinv g)⟩

end JewettKriegerFreeGroups
