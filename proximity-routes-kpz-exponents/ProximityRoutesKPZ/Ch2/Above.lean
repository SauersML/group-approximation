/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Move
public import ProximityRoutesKPZ.Ch2.Nondeg

/-!
# Chapter 2, §3: the first step of Lemma 3.2

At a large record `L`, if the cost rarely falls below `L - R(L) / 4`, then with probability bounded
below it exceeds `L + R(L) / 8` uniformly for all ends on two short segments across the axis.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

set_option maxHeartbeats 800000 in
/-- **Above, uniformly on boxes.** -/
theorem exists_above_box (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) :
    ∃ p δ η L0 : ℝ, 0 < p ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L : ℕ,
          IsRecord (fun n : ℕ => qdev E μ P ω n) α L → L0 ≤ (L : ℝ) → ∀ R : ℝ,
          R = Rq (fun n : ℕ => qdev E μ P ω n) α L → R ≤ η * L →
          P {a | cst E μ (ω a) 0 ((L : ℝ) : ℂ) ≤ L - R / 4} ≤ ENNReal.ofReal p →
          ENNReal.ofReal p ≤ P {a | ∀ b1 b2 : ℝ, |b1| ≤ δ * √(L * R) → |b2| ≤ δ * √(L * R) →
            (nearest (ω a) (⟨0, b1⟩ : ℂ)).Subsingleton →
            (nearest (ω a) (⟨L, b2⟩ : ℂ)).Subsingleton →
              L + R / 8 ≤ cst E μ (ω a) (⟨0, b1⟩ : ℂ) (⟨L, b2⟩ : ℂ)} := by
  obtain ⟨p0, η0, L1, hp0, hη0, hL1, hnd⟩ := exists_nondegenerate.{u} E hE α hα hα3 μ hμ
  obtain ⟨δ, η1, L2, hδ, hδ1, hη1, hL2, hmv⟩ :=
    exists_move.{u} E hE α hα hα3 μ hμ 1 (1 / 16) (p0 / 4) le_rfl (by norm_num) (by positivity)
  refine ⟨p0 / 4, δ, min η0 η1, max L1 L2, by positivity, hδ, hδ1, lt_min hη0 hη1,
    hL1.trans (le_max_left _ _), fun Ω _ P _ ω hω L hrec hL R hR hRL hlow => ?_⟩
  have hLL1 : L1 ≤ (L : ℝ) := (le_max_left _ _).trans hL
  have hLL2 : L2 ≤ (L : ℝ) := (le_max_right _ _).trans hL
  have hL1' : (1 : ℝ) ≤ L := hL1.trans hLL1
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1'
  have hS : Setting E μ P ω α L R := hR ▸ setting_Rq hL1'
  have hR0 : 0 < R := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  have hR0' : R ≤ η0 * L := hRL.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le)
  have hR1' : R ≤ η1 * L := hRL.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0.le)
  have hn := hnd Ω P ω hω L hrec hLL1 (hR ▸ hR0')
  rw [← hR] at hn
  set W : ℝ := √(L * R) with hW
  have hW0 : 0 ≤ W := sqrt_nonneg _
  have hδW : δ * W ≤ W := mul_le_of_le_one_left hW0 hδ1
  have hm1 := hmv Ω P ω hω L R hS hLL2 hR1' 0 1 norm_one L le_rfl (by linarith)
  have hm2 := hmv Ω P ω hω L R hS hLL2 hR1' ((L : ℝ) : ℂ) (-1) (by rw [norm_neg, norm_one]) L
    le_rfl (by linarith)
  rw [← hW] at hm1 hm2
  set B : Set Ω := {a | R / 4 < |tau E μ ω L a - L|} with hB
  set G : Set Ω := {a | ∀ b1 b2 : ℝ, |b1| ≤ δ * W → |b2| ≤ δ * W →
    (nearest (ω a) (⟨0, b1⟩ : ℂ)).Subsingleton → (nearest (ω a) (⟨L, b2⟩ : ℂ)).Subsingleton →
      L + R / 8 ≤ cst E μ (ω a) (⟨0, b1⟩ : ℂ) (⟨L, b2⟩ : ℂ)} with hG
  have e00 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  set M1 : Set Ω := {a | ∃ a0 b0 a1 b1 : ℝ, ∃ z' : ℂ, |a0| ≤ 1 * R ∧ |a1| ≤ 1 * R ∧
    |b0| ≤ 1 * W ∧ |b1| ≤ 1 * W ∧ |b1 - b0| ≤ δ * W ∧
    dist z' (0 + 1 * ((L : ℝ) : ℂ)) ≤ W ∧
    (nearest (ω a) (0 + 1 * ⟨a0, b0⟩)).Subsingleton ∧
    (nearest (ω a) (0 + 1 * ⟨a1, b1⟩)).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
    cst E μ (ω a) (0 + 1 * ⟨a1, b1⟩) z' + (a1 - a0) + 1 / 16 * R
      < cst E μ (ω a) (0 + 1 * ⟨a0, b0⟩) z'} with hM1
  set M2 : Set Ω := {a | ∃ a0 b0 a1 b1 : ℝ, ∃ z' : ℂ, |a0| ≤ 1 * R ∧ |a1| ≤ 1 * R ∧
    |b0| ≤ 1 * W ∧ |b1| ≤ 1 * W ∧ |b1 - b0| ≤ δ * W ∧
    dist z' (((L : ℝ) : ℂ) + -1 * ((L : ℝ) : ℂ)) ≤ W ∧
    (nearest (ω a) (((L : ℝ) : ℂ) + -1 * ⟨a0, b0⟩)).Subsingleton ∧
    (nearest (ω a) (((L : ℝ) : ℂ) + -1 * ⟨a1, b1⟩)).Subsingleton ∧
    (nearest (ω a) z').Subsingleton ∧
    cst E μ (ω a) (((L : ℝ) : ℂ) + -1 * ⟨a1, b1⟩) z' + (a1 - a0) + 1 / 16 * R
      < cst E μ (ω a) (((L : ℝ) : ℂ) + -1 * ⟨a0, b0⟩) z'} with hM2
  set Lo : Set Ω := {a | cst E μ (ω a) 0 ((L : ℝ) : ℂ) ≤ L - R / 4} with hLo
  have incl : ∀ᵐ a ∂P, a ∈ B → a ∈ G ∪ (M1 ∪ M2 ∪ Lo) := by
    filter_upwards [Rate.ae_nearest_unique hω 0, Rate.ae_nearest_unique hω ((L : ℝ) : ℂ)]
      with a n0 nL ha
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨hnG, ⟨h1, h2⟩, h3⟩ := hcon
    apply hnG
    intro b1 b2 hb1 hb2 nb1 nb2
    have hX : L + R / 4 < cst E μ (ω a) 0 ((L : ℝ) : ℂ) := by
      have h4 : L - R / 4 < cst E μ (ω a) 0 ((L : ℝ) : ℂ) := not_le.1 h3
      have ha' : R / 4 < |cst E μ (ω a) 0 ((L : ℝ) : ℂ) - L| := ha
      rcases lt_abs.1 ha' with h | h <;> linarith
    have z0 : |(0 : ℝ)| ≤ 1 * R := by rw [abs_zero, one_mul]; exact hR0.le
    have z1 : |(0 : ℝ)| ≤ 1 * W := by rw [abs_zero, one_mul]; exact hW0
    have s1 : |b1| ≤ 1 * W := by rw [one_mul]; exact hb1.trans hδW
    have s2 : |-b2| ≤ 1 * W := by rw [abs_neg, one_mul]; exact hb2.trans hδW
    have k1 : cst E μ (ω a) 0 ((L : ℝ) : ℂ)
        ≤ cst E μ (ω a) (⟨0, b1⟩ : ℂ) ((L : ℝ) : ℂ) + R / 16 := by
      by_contra h
      refine h1 ⟨0, 0, 0, b1, ((L : ℝ) : ℂ), z0, z0, z1, s1, by rwa [sub_zero], ?_, ?_, ?_,
        nL, ?_⟩
      · rw [zero_add, one_mul, dist_self]; exact hW0
      · rw [zero_add, one_mul, e00]; exact n0
      · rw [zero_add, one_mul]; exact nb1
      · rw [zero_add, one_mul, zero_add, one_mul, e00]
        have := not_le.1 h
        linarith
    have eL0 : ((L : ℝ) : ℂ) + -1 * ⟨0, 0⟩ = ((L : ℝ) : ℂ) := by rw [e00, mul_zero, add_zero]
    have eL2 : ((L : ℝ) : ℂ) + -1 * ⟨0, -b2⟩ = (⟨L, b2⟩ : ℂ) := by
      apply Complex.ext <;> simp
    have k2 : cst E μ (ω a) ((L : ℝ) : ℂ) (⟨0, b1⟩ : ℂ)
        ≤ cst E μ (ω a) (⟨L, b2⟩ : ℂ) (⟨0, b1⟩ : ℂ) + R / 16 := by
      by_contra h
      refine h2 ⟨0, 0, 0, -b2, (⟨0, b1⟩ : ℂ), z0, z0, z1, s2, ?_, ?_, ?_, ?_, nb1, ?_⟩
      · rw [sub_zero, abs_neg]; exact hb2
      · have e : ((L : ℝ) : ℂ) + -1 * ((L : ℝ) : ℂ) = 0 := by ring
        have e' : ‖(⟨0, b1⟩ : ℂ)‖ = |b1| := by
          have e'' : (⟨0, b1⟩ : ℂ) = (b1 : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [e'', norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs]
        rw [e, dist_zero_right, e']
        exact hb1.trans hδW
      · rw [eL0]; exact nL
      · rw [eL2]; exact nb2
      · rw [eL0, eL2]
        have := not_le.1 h
        linarith
    rw [cst_comm hE μ ((L : ℝ) : ℂ), cst_comm hE μ (⟨L, b2⟩ : ℂ)] at k2
    linarith
  -- the probabilities
  have h1 : P B ≤ P G + (P M1 + P M2 + P Lo) := by
    refine (measure_mono_ae incl).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  have h2 : ENNReal.ofReal p0 ≤ P G + ENNReal.ofReal (3 * (p0 / 4)) := by
    refine hn.trans (h1.trans (add_le_add le_rfl ?_))
    refine (add_le_add (add_le_add hm1 hm2) hlow).trans (le_of_eq ?_)
    have g : 0 ≤ p0 / 4 := by positivity
    rw [← ENNReal.ofReal_add g g, ← ENNReal.ofReal_add (add_nonneg g g) g]
    congr 1
    ring
  have e : ENNReal.ofReal p0 = ENNReal.ofReal (p0 / 4) + ENNReal.ofReal (3 * (p0 / 4)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [e] at h2
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2

end Ch2
end ProximityRoutesKPZ
