/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.IsomGroup
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# The isometry group of a two-point homogeneous space is unimodular

Let `X` be a metric space with compact closed balls, in which two pairs of points with the same
distance are always carried to each other by an isometry. Then every left Haar measure of the
isometry group is right invariant.

The proof: the modular character is 1 at an isometry `k` that fixes a point `x₀`, because the compact
neighbourhood `{g | dist (g x₀) x₀ ≤ 1}` of `1` does not change when it is multiplied by `k` from the
right. For any isometry `g` the points `g x₀` and `g⁻¹ x₀` have the same distance from `x₀`. So some
`k` fixes `x₀` and takes `g x₀` to `g⁻¹ x₀`. Then `g k g` fixes `x₀`, and the square of the modular
character is 1 at `g`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.IsomGroup

variable (X : Type*) [MetricSpace X]

/-- Two pairs of points with the same distance are carried to each other by an isometry. -/
def TwoPointHomogeneous : Prop :=
  ∀ x y x' y' : X, dist x y = dist x' y' → ∃ g : X ≃ᵢ X, g x = x' ∧ g y = y'

variable {X} [ProperSpace X] [Nonempty X]

theorem modularCharacterFun_eq_one_of_fixes (x₀ : X) {k : X ≃ᵢ X} (hk : k x₀ = x₀) :
    Measure.modularCharacterFun k = 1 := by
  have key : ∀ (μ : Measure (X ≃ᵢ X)) [μ.IsHaarMeasure],
      Measure.modularCharacterFun k = 1 := by
    intro μ _
    have hS : IsCompact {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ 1} := isCompact_setOf_dist_le x₀ 1
    have h0 : μ {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ 1} ≠ 0 :=
      (Measure.measure_pos_of_mem_nhds μ (setOf_dist_le_mem_nhds x₀)).ne'
    have ht : μ {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ 1} ≠ ∞ := hS.measure_lt_top.ne
    have hp : (fun g : X ≃ᵢ X => g * k) ⁻¹' {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ 1} =
        {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ 1} := by
      ext g
      change dist (g (k x₀)) x₀ ≤ 1 ↔ dist (g x₀) x₀ ≤ 1
      rw [hk]
    have h1 : μ.map (fun g : X ≃ᵢ X => g * k) {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ 1} =
        μ {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ 1} := by
      rw [Measure.map_apply (measurable_mul_const k) hS.measurableSet, hp]
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul μ k, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul] at h1
    have h2 : ((Measure.modularCharacterFun k : ℝ≥0) : ℝ≥0∞) = 1 :=
      (ENNReal.mul_left_inj h0 ht).1 (h1.trans (one_mul _).symm)
    exact_mod_cast h2
  exact key Measure.haar

theorem modularCharacterFun_eq_one (h : TwoPointHomogeneous X) (g : X ≃ᵢ X) :
    Measure.modularCharacterFun g = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hd : dist x₀ (g x₀) = dist x₀ (g⁻¹ x₀) := by
    rw [← g.dist_eq x₀ (g⁻¹ x₀), IsometryEquiv.apply_inv_self, dist_comm]
  obtain ⟨k, hk, hk'⟩ := h _ _ _ _ hd
  have h1 : (g * k * g) x₀ = x₀ := by
    change g (k (g x₀)) = x₀
    rw [hk', IsometryEquiv.apply_inv_self]
  have h2 := modularCharacterFun_eq_one_of_fixes x₀ h1
  rw [Measure.modularCharacterFun_map_mul, Measure.modularCharacterFun_map_mul,
    modularCharacterFun_eq_one_of_fixes x₀ hk, mul_one, ← sq] at h2
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 h2

/-- **The isometry group of a proper two-point homogeneous space is unimodular.** -/
theorem isMulRightInvariant (h : TwoPointHomogeneous X) (μ : Measure (X ≃ᵢ X))
    [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  ⟨fun g => by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul μ g, modularCharacterFun_eq_one h,
      one_smul]⟩

end QuaternionicCayleyMERigidity.Lib.Taut.IsomGroup
