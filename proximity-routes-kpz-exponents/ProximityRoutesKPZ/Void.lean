/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Routes

/-!
# Empty regions

The probability that a bounded set holds no point, and the existence of nearest points.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Set Filter
open scoped Topology

namespace ProximityRoutesKPZ

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}

/-- A bounded Borel set of area `v` holds no point with probability `e ^ (-v)`. -/
lemma IsPoissonProcess.void (h : IsPoissonProcess P ω) {A : Set ℂ} (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) :
    P {a | (ω a ∩ A).ncard = 0} = ENNReal.ofReal (Real.exp (-(volume A).toReal)) := by
  have hd : Pairwise (Function.onFun Disjoint fun _ : Fin 1 => A) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  have := h.law 1 (fun _ => A) (fun _ => hA) (fun _ => hAb) hd (fun _ => 0)
  simpa using this

/-- Almost surely there is a point. -/
lemma IsPoissonProcess.ae_nonempty (h : IsPoissonProcess P ω) : ∀ᵐ a ∂P, (ω a).Nonempty := by
  rw [ae_iff]
  refine le_antisymm ?_ zero_le
  have hle : ∀ n : ℕ, P {a | ¬ (ω a).Nonempty} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
    intro n
    have hvol : (n : ℝ) ≤ (volume (ball (0 : ℂ) (n : ℝ))).toReal := by
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (Nat.cast_nonneg n), ENNReal.coe_toReal, NNReal.coe_real_pi]
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      have h2 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) h2)
    refine (measure_mono fun a ha => ?_).trans
      ((h.void measurableSet_ball isBounded_ball).trans_le
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hvol))))
    have e : ω a = ∅ := not_nonempty_iff_eq_empty.1 ha
    simp [e]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop)
  exact ge_of_tendsto' hlim hle

/-- Almost surely every place has a nearest point, and only finitely many. -/
lemma IsPoissonProcess.ae_nearest (h : IsPoissonProcess P ω) :
    ∀ᵐ a ∂P, ∀ y : ℂ, (nearest (ω a) y).Nonempty ∧ (nearest (ω a) y).Finite := by
  filter_upwards [h.ae_nonempty] with a ha y
  exact ⟨nonempty_nearest (h.locallyFinite a) ha y, finite_nearest (h.locallyFinite a) y⟩

end ProximityRoutesKPZ
