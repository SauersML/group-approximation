/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kazhdan.KazhdanFixedSpace

/-!
# Averaging finite orthogonal group actions
-/

@[expose] public section

namespace GroupApproximation

universe u v

namespace FiniteGroupAverage

variable {G : Type u} [Group G] [Finite G]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized average of the orbit of a vector under a finite group. -/
noncomputable def orbitAverage (rho : G →* (E ≃ₗᵢ[ℝ] E)) (x : E) : E := by
  letI := Fintype.ofFinite G
  exact (Nat.card G : ℝ)⁻¹ • ∑ g : G, rho g x

/-- Orbit averaging produces an invariant vector. -/
theorem orbitAverage_fixed (rho : G →* (E ≃ₗᵢ[ℝ] E)) (x : E) (h : G) :
    rho h (orbitAverage rho x) = orbitAverage rho x := by
  letI := Fintype.ofFinite G
  unfold orbitAverage
  rw [map_smul, map_sum]
  congr 1
  calc
    ∑ g : G, rho h (rho g x) = ∑ g : G, rho (h * g) x := by
      apply Finset.sum_congr rfl
      intro g _
      rw [map_mul]
      rfl
    _ = ∑ g : G, rho g x := by
      exact Fintype.sum_equiv (Equiv.mulLeft h)
        (fun g : G ↦ rho (h * g) x) (fun g : G ↦ rho g x) fun _ ↦ rfl

/-- Averaging does not change the inner product against an invariant
vector. -/
theorem inner_orbitAverage_eq_of_fixed_right
    (rho : G →* (E ≃ₗᵢ[ℝ] E)) (x y : E)
    (hy : ∀ g : G, rho g y = y) :
    inner ℝ (orbitAverage rho x) y = inner ℝ x y := by
  letI := Fintype.ofFinite G
  unfold orbitAverage
  rw [real_inner_smul_left, sum_inner]
  have hterm : ∀ g : G, inner ℝ (rho g x) y = inner ℝ x y := by
    intro g
    calc
      inner ℝ (rho g x) y = inner ℝ (rho g x) (rho g y) := by rw [hy g]
      _ = inner ℝ x y := (rho g).inner_map_map x y
  simp_rw [hterm, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [Nat.card_eq_fintype_card]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  simp only [smul_eq_mul]
  field_simp

end FiniteGroupAverage
end GroupApproximation
