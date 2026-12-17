/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import CyclicMeasureFreeFactors.Solution

/-!
# Tests of the definitions

Both definitions of the shared block are tried where the answer is known, so that a definition that
is always true or always false by accident is caught. Nothing here is part of the compared
statements.
-/

set_option autoImplicit false

open MeasureTheory

namespace CyclicMeasureFreeFactors

/-! ## Free products of equivalence relations -/

/-- Every equivalence relation is the free product of itself and equality. -/
example {X : Type} [MeasurableSpace X] (μ : Measure X) (R : Setoid X) : IsFreeProduct μ R R ⊥ where
  generates := Filter.Eventually.of_forall fun x y => by rw [sup_bot_eq]
  no_cycle := Filter.Eventually.of_forall fun x p hp c _ _ h => ⟨1, by omega, (h 0 hp).2⟩

/-- Let all points of a space with two points be related. This relation is not the free product of
itself with itself, because of the cycle `x, y, x`. -/
example : ¬ IsFreeProduct (Measure.dirac true) (⊤ : Setoid Bool) ⊤ ⊤ := by
  intro h
  obtain ⟨x, hx⟩ := h.no_cycle.exists
  obtain ⟨j, _, h1⟩ := hx 1 le_rfl (fun i => if Even i then x else !x) (by simp) (by simp)
    fun _ _ => ⟨trivial, trivial⟩
  by_cases hj : Even j <;> simp [hj, Nat.even_add_one] at h1

/-- It is not the free product of equality with equality either, because these two do not generate
it. -/
example : ¬ IsFreeProduct (Measure.dirac true) (⊤ : Setoid Bool) ⊥ ⊥ := by
  intro h
  obtain ⟨x, hx⟩ := h.generates.exists
  have h1 : (⊥ ⊔ ⊥ : Setoid Bool) x (!x) := (hx (!x)).1 trivial
  rw [sup_idem] at h1
  have h2 : x = !x := h1
  simp at h2

/-! ## The rank of the free group in the first theorem -/

/-- A free group of finite rank is countable, so the first theorem covers it. -/
example {F : Type} [Group F] [IsFreeGroup F] [Group.FG F] (C : Subgroup F)
    (hC : Maximal (fun D : Subgroup F => IsCyclic D) C) : IsMeasureFreeFactor C := by
  haveI : Countable F := by
    obtain ⟨S, hS, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.1 ‹Group.FG F›
    haveI : Countable S := hS.countable.to_subtype
    haveI : Countable (FreeGroup S) :=
      Function.Surjective.countable (f := (FreeGroup.mk : List (S × Bool) → FreeGroup S))
        Quot.mk_surjective
    exact hφ.countable
  exact bridsonTweedaleWilton C hC

/-! ## Measure free factors of the free group with two generators -/

/-- The free group with two generators is countable. -/
theorem countable_freeGroup_two : Countable (FreeGroup (Fin 2)) :=
  Function.Surjective.countable (f := (FreeGroup.mk : List (Fin 2 × Bool) → FreeGroup (Fin 2)))
    Quot.mk_surjective

/-- The exponent sum of the generator with the number `i`. -/
def exponentSum (i : Fin 2) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then 1 else 0)

/-- The exponent sums of a `k`-th power are divisible by `k`. -/
theorem dvd_exponentSum (i : Fin 2) {g h : FreeGroup (Fin 2)} {k : ℕ} (hk : h ^ k = g) :
    (k : ℤ) ∣ Multiplicative.toAdd (exponentSum i g) := by
  rw [← hk, map_pow, toAdd_pow, nsmul_eq_mul]
  exact dvd_mul_right _ _

/-- A generator generates a measure free factor. -/
example : IsMeasureFreeFactor (Subgroup.zpowers (FreeGroup.of (0 : Fin 2))) := by
  haveI := countable_freeGroup_two
  refine (isMeasureFreeFactor_zpowers_iff _ (FreeGroup.of_ne_one 0)).2 fun h k hk => ?_
  have h0 : (k : ℤ) ∣ 1 := by simpa [exponentSum] using dvd_exponentSum 0 hk
  exact Nat.dvd_one.1 (by exact_mod_cast h0)

/-- So does `a² b³`, which is not contained in a set of free generators. -/
example : IsMeasureFreeFactor
    (Subgroup.zpowers (FreeGroup.of (0 : Fin 2) ^ 2 * FreeGroup.of (1 : Fin 2) ^ 3)) := by
  haveI := countable_freeGroup_two
  have h0 : Multiplicative.toAdd
      (exponentSum 0 (FreeGroup.of (0 : Fin 2) ^ 2 * FreeGroup.of (1 : Fin 2) ^ 3)) = 2 := by
    simp [exponentSum]
  have h1 : Multiplicative.toAdd
      (exponentSum 1 (FreeGroup.of (0 : Fin 2) ^ 2 * FreeGroup.of (1 : Fin 2) ^ 3)) = 3 := by
    simp [exponentSum]
  refine (isMeasureFreeFactor_zpowers_iff _ fun h => ?_).2 fun h k hk => ?_
  · rw [h, map_one, toAdd_one] at h0
    exact absurd h0 (by norm_num)
  · have h2 := dvd_exponentSum 0 hk
    have h3 := dvd_exponentSum 1 hk
    rw [h0] at h2
    rw [h1] at h3
    have h4 : (k : ℤ) ∣ 3 - 2 := dvd_sub h3 h2
    norm_num at h4
    exact Nat.dvd_one.1 (by exact_mod_cast h4)

/-- The square of a generator does not generate a measure free factor. -/
example : ¬ IsMeasureFreeFactor (Subgroup.zpowers (FreeGroup.of (0 : Fin 2) ^ 2)) := by
  haveI := countable_freeGroup_two
  have hg : FreeGroup.of (0 : Fin 2) ^ 2 ≠ 1 := by
    intro h
    have h1 : Multiplicative.toAdd (exponentSum 0 (FreeGroup.of (0 : Fin 2) ^ 2)) = 2 := by
      simp [exponentSum]
    rw [h, map_one, toAdd_one] at h1
    exact absurd h1 (by norm_num)
  intro h
  exact absurd ((isMeasureFreeFactor_zpowers_iff _ hg).1 h _ 2 rfl) (by norm_num)

end CyclicMeasureFreeFactors
