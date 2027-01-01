/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unordered pairs of points

A point `z` of `C × C` stands for the set `{z.1, z.2}`.

* `exists_common_point`: suppose that a random pair meets an independent copy of itself in exactly
  one point, almost surely.  Then one point lies in almost every pair, and it is unique
  (`common_point_unique`).
* `crossNum`, `crossDen`: numerator and denominator of an invariant cross-ratio of two pairs.  It
  is zero exactly when the pairs meet.
* `pairKernel`: the family of measures `(δ_u + δ_v) / 2`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

variable {C : Type*}

/-- The two pairs have a common point. -/
def Meet (x y : C × C) : Prop :=
  x.1 = y.1 ∨ x.1 = y.2 ∨ x.2 = y.1 ∨ x.2 = y.2

/-- The two pairs are equal as sets, up to the order of the points. -/
def SamePair (x y : C × C) : Prop :=
  (x.1 = y.1 ∧ x.2 = y.2) ∨ (x.1 = y.2 ∧ x.2 = y.1)

theorem SamePair.trans_symm {x y z : C × C} (hx : SamePair x z) (hy : SamePair y z) :
    SamePair x y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  simp only [SamePair] at *
  grind

theorem samePair_congr {x y x' y' : C × C} (hx : SamePair x' x) (hy : SamePair y' y) :
    SamePair x' y' ↔ SamePair x y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := x'
  obtain ⟨w1, w2⟩ := y'
  simp only [SamePair] at *
  grind

theorem SamePair.mem_iff {x y : C × C} (h : SamePair x y) (c : C) :
    (c = x.1 ∨ c = x.2) ↔ (c = y.1 ∨ c = y.2) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [SamePair] at *
  grind

/-- Two different pairs with a common point `p`: a pair that meets both contains `p` or is the
third side of the triangle. -/
theorem exists_corner {x y : C × C} (hm : Meet x y) (hn : ¬ SamePair x y) :
    ∃ p q r : C, ∀ z : C × C, Meet x z → Meet y z →
      (p = z.1 ∨ p = z.2) ∨ SamePair z (q, r) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [Meet, SamePair] at *
  rcases hm with h | h | h | h
  · refine ⟨x1, x2, y2, ?_⟩
    rintro ⟨z1, z2⟩ h1 h2
    grind
  · refine ⟨x1, x2, y1, ?_⟩
    rintro ⟨z1, z2⟩ h1 h2
    grind
  · refine ⟨x2, x1, y2, ?_⟩
    rintro ⟨z1, z2⟩ h1 h2
    grind
  · refine ⟨x2, x1, y1, ?_⟩
    rintro ⟨z1, z2⟩ h1 h2
    grind

section Fibre

variable {B : Type*} [MeasurableSpace B] {ν : Measure B} [IsProbabilityMeasure ν] {w : B → C × C}

/-- If almost all pairs of the family `w` meet almost all others, and are different from them, then
one point lies in almost all of them. -/
theorem exists_common_point
    (h : ∀ᵐ x ∂ν.prod ν, Meet (w x.1) (w x.2) ∧ ¬ SamePair (w x.1) (w x.2)) :
    ∃ p : C, ∀ᵐ b ∂ν, p = (w b).1 ∨ p = (w b).2 := by
  have h3 := Measure.ae_ae_of_ae_prod h
  obtain ⟨b₁, hb1⟩ := h3.exists
  obtain ⟨b₂, hb2, hb12⟩ := (h3.and hb1).exists
  obtain ⟨p, q, r, hp⟩ := exists_corner hb12.1 hb12.2
  refine ⟨p, ?_⟩
  have hT : ν {b | SamePair (w b) (q, r)} = 0 := by
    have h4 : (ν.prod ν) ({b | SamePair (w b) (q, r)} ×ˢ {b | SamePair (w b) (q, r)}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h)
      rintro ⟨b, b'⟩ ⟨hb, hb'⟩
      exact fun h5 => h5.2 (SamePair.trans_symm hb hb')
    rwa [Measure.prod_prod, mul_self_eq_zero] at h4
  filter_upwards [hb1, hb2, measure_eq_zero_iff_ae_notMem.1 hT] with b h4 h5 h6
  exact (hp (w b) h4.1 h5.1).resolve_right h6

/-- The common point is unique. -/
theorem common_point_unique (h : ∀ᵐ x ∂ν.prod ν, ¬ SamePair (w x.1) (w x.2)) {p p' : C}
    (hp : ∀ᵐ b ∂ν, p = (w b).1 ∨ p = (w b).2) (hp' : ∀ᵐ b ∂ν, p' = (w b).1 ∨ p' = (w b).2) :
    p = p' := by
  by_contra hne
  obtain ⟨b, hb, hb1, hb2⟩ := ((Measure.ae_ae_of_ae_prod h).and (hp.and hp')).exists
  obtain ⟨b', hb', hb3, hb4⟩ := (hb.and (hp.and hp')).exists
  refine hb' ?_
  simp only [SamePair]
  grind

end Fibre

section Action

variable {Λ : Type*} [Group Λ] [MulAction Λ C]

theorem samePair_smul (l : Λ) (x y : C × C) :
    SamePair (l • x.1, l • x.2) (l • y.1, l • y.2) ↔ SamePair x y := by
  simp only [SamePair, smul_left_cancel_iff]

/-- Numerator of the cross-ratio of two pairs. -/
noncomputable def crossNum (κ : C → C → ℝ) (x y : C × C) : ℝ :=
  κ x.1 y.1 * κ x.1 y.2 * (κ x.2 y.1 * κ x.2 y.2)

/-- One of the two factors of the denominator. -/
noncomputable def crossDen (κ : C → C → ℝ) (x : C × C) : ℝ :=
  κ x.1 x.2 * κ x.2 x.1

theorem crossNum_congr (κ : C → C → ℝ) {x y x' y' : C × C} (hx : SamePair x' x)
    (hy : SamePair y' y) : crossNum κ x' y' = crossNum κ x y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := x'
  obtain ⟨w1, w2⟩ := y'
  simp only [SamePair, crossNum] at *
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

theorem crossDen_congr (κ : C → C → ℝ) {x x' : C × C} (hx : SamePair x' x) :
    crossDen κ x' = crossDen κ x := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨z1, z2⟩ := x'
  simp only [SamePair, crossDen] at *
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- The condition "the cross-ratio is less than `ε`" is invariant. -/
theorem cross_lt_iff {κ : C → C → ℝ} (l : Λ) {j : C → ℝ} (hj : ∀ x, 0 < j x)
    (hκ : ∀ x y, κ (l • x) (l • y) = j x * j y * κ x y) (ε : ℝ) {x y x' y' : C × C}
    (hx : SamePair x' (l • x.1, l • x.2)) (hy : SamePair y' (l • y.1, l • y.2)) :
    crossNum κ x' y' < ε * (crossDen κ x' * crossDen κ y') ↔
      crossNum κ x y < ε * (crossDen κ x * crossDen κ y) := by
  rw [crossNum_congr κ hx hy, crossDen_congr κ hx, crossDen_congr κ hy]
  have hc : 0 < (j x.1 * j x.2 * (j y.1 * j y.2)) ^ 2 := by
    have h1 := hj x.1
    have h2 := hj x.2
    have h3 := hj y.1
    have h4 := hj y.2
    positivity
  have e1 : crossNum κ (l • x.1, l • x.2) (l • y.1, l • y.2) =
      (j x.1 * j x.2 * (j y.1 * j y.2)) ^ 2 * crossNum κ x y := by
    simp only [crossNum, hκ]
    ring
  have e2 : ε * (crossDen κ (l • x.1, l • x.2) * crossDen κ (l • y.1, l • y.2)) =
      (j x.1 * j x.2 * (j y.1 * j y.2)) ^ 2 * (ε * (crossDen κ x * crossDen κ y)) := by
    simp only [crossDen, hκ]
    ring
  rw [e1, e2]
  exact ⟨fun h => lt_of_mul_lt_mul_left h hc.le, fun h => mul_lt_mul_of_pos_left h hc⟩

/-- If the cross-ratio is less than every positive number, then the pairs meet. -/
theorem meet_of_cross_lt {κ : C → C → ℝ} (h0 : ∀ x y, 0 ≤ κ x y)
    (hd : ∀ x y, κ x y = 0 ↔ x = y) {x y : C × C}
    (h : ∀ n : ℕ, crossNum κ x y < 1 / (n + 1 : ℝ) * (crossDen κ x * crossDen κ y)) :
    Meet x y := by
  have hX : 0 ≤ crossDen κ x * crossDen κ y :=
    mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (mul_nonneg (h0 _ _) (h0 _ _))
  have hF : 0 ≤ crossNum κ x y :=
    mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (mul_nonneg (h0 _ _) (h0 _ _))
  have hzero : crossNum κ x y = 0 := by
    by_contra hne
    have hpos : 0 < crossNum κ x y := lt_of_le_of_ne hF (Ne.symm hne)
    have hX1 : 0 < crossDen κ x * crossDen κ y + 1 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hpos hX1)
    have h1 : 1 / (n + 1 : ℝ) * (crossDen κ x * crossDen κ y) ≤
        crossNum κ x y / (crossDen κ x * crossDen κ y + 1) *
          (crossDen κ x * crossDen κ y + 1) :=
      mul_le_mul hn.le (by linarith) hX (div_pos hpos hX1).le
    rw [div_mul_cancel₀ _ hX1.ne'] at h1
    exact absurd (h n) (not_lt.2 h1)
  simp only [crossNum, mul_eq_zero, hd] at hzero
  simp only [Meet]
  tauto

end Action

section Kernel

variable {T : Type*} [MeasurableSpace T] [MeasurableSpace C]

/-- The family of measures `(δ_u + δ_v) / 2`, for `w = (u, v)`. -/
noncomputable def pairKernel (w : T → C × C) (hw : Measurable w) : Kernel T C where
  toFun t := (2⁻¹ : ℝ≥0∞) • Measure.dirac (w t).1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (w t).2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (((Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp (measurable_fst.comp hw))).const_mul _).add
      (((Measure.measurable_coe hs).comp
        (Measure.measurable_dirac.comp (measurable_snd.comp hw))).const_mul _)

theorem pairKernel_apply (w : T → C × C) (hw : Measurable w) (t : T) :
    pairKernel w hw t =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (w t).1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (w t).2 := rfl

instance (w : T → C × C) (hw : Measurable w) : IsMarkovKernel (pairKernel w hw) :=
  ⟨fun t => ⟨by
    rw [pairKernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp [ENNReal.inv_two_add_inv_two]⟩⟩

theorem pairKernel_congr {w : T → C × C} (hw : Measurable w) {t t' : T}
    (h : SamePair (w t) (w t')) : pairKernel w hw t = pairKernel w hw t' := by
  rw [pairKernel_apply, pairKernel_apply]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

theorem pairKernel_map {w : T → C × C} (hw : Measurable w) {t t' : T} {f : C → C}
    (hf : Measurable f) (h : SamePair (w t') (f (w t).1, f (w t).2)) :
    pairKernel w hw t' = (pairKernel w hw t).map f := by
  rw [pairKernel_apply, pairKernel_apply, Measure.map_add _ _ hf, Measure.map_smul,
    Measure.map_smul, Measure.map_dirac' hf, Measure.map_dirac' hf]
  all_goals try exact hf.aemeasurable
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

theorem half_le_pairKernel (w : T → C × C) (hw : Measurable w) {t : T} {c : C}
    (h : c = (w t).1 ∨ c = (w t).2) : 2⁻¹ ≤ pairKernel w hw t {c} := by
  rw [pairKernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  rcases h with h | h
  · rw [← h, Measure.dirac_apply_of_mem (Set.mem_singleton c), smul_eq_mul, mul_one]
    exact le_self_add
  · rw [← h, Measure.dirac_apply_of_mem (a := c) (Set.mem_singleton c), smul_eq_mul, smul_eq_mul,
      mul_one]
    exact le_add_self

end Kernel

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
