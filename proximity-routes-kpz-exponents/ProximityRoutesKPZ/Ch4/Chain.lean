/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch4.Spread

/-!
# Chapter 4, Theorem 7.1: no law is a chain of independent pieces of every length

The end of the proof of Theorem 7.1. A law on the line cannot be, for every large `k`, the law of a
sum of `k` independent terms of variance at least `c k^(-2/3)` and third moment at most `C / k`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Real Filter
open scoped Topology

namespace ProximityRoutesKPZ
namespace Ch4

theorem not_chain (lam : Measure ℝ) [IsProbabilityMeasure lam] {c C : ℝ} (c0 : 0 < c)
    (C0 : 0 < C)
    (h : ∀ᶠ k : ℕ in atTop, ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (m v ρ : ℝ),
      lam = (Measure.pi fun _ : Fin k => ν).map total ∧
      Integrable (fun a => |a - m| ^ 3) ν ∧ ∫ a, a ∂ν = m ∧ ∫ a, (a - m) ^ 2 ∂ν = v ∧
      ∫ a, |a - m| ^ 3 ∂ν = ρ ∧ 0 < ρ ∧ c * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ v ∧ ρ ≤ C / k) :
    False := by
  have zero : ∀ K : ℝ, 0 ≤ K → lam.real {y | |y| ≤ K} = 0 := by
    intro K K0
    set M : ℝ := max K (8 * C / (3 * c)) with hM
    have M0 : 0 ≤ M := K0.trans (le_max_left _ _)
    set b : ℕ → ℝ := fun k => 4 * √π * M / √(c * (k : ℝ) ^ (1 / 3 : ℝ)) with hb
    have lim : Tendsto b atTop (𝓝 0) := by
      have t : Tendsto (fun k : ℕ => c * (k : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop c0
      exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp t)
    have le : ∀ᶠ k : ℕ in atTop, lam.real {y | |y| ≤ K} ≤ b k := by
      filter_upwards [h, eventually_ge_atTop 1] with k hk k1
      obtain ⟨ν, _, m, v, ρ, e, h3, hm, hv, hρ, ρ0, vlow, ρup⟩ := hk
      have kR : (1 : ℝ) ≤ k := by exact_mod_cast k1
      have k0 : (0 : ℝ) < k := one_pos.trans_le kR
      have v0 : 0 < v := lt_of_lt_of_le (mul_pos c0 (rpow_pos_of_pos k0 _)) vlow
      have S : MeasurableSet {y : ℝ | |y| ≤ K} :=
        measurableSet_le measurable_id.abs measurable_const
      have eq : lam.real {y | |y| ≤ K}
          = (Measure.pi fun _ : Fin k => ν).real {x | |total x| ≤ K} := by
        rw [e, map_measureReal_apply measurable_total S]
        rfl
      have s := spread (ν := ν) (k := k) (K := K) h3 hm hv hρ v0 ρ0 (by omega)
      rw [eq]
      have kv : c * (k : ℝ) ^ (1 / 3 : ℝ) ≤ k * v := by
        have a := mul_le_mul_of_nonneg_left vlow k0.le
        have e1 : (k : ℝ) * (c * (k : ℝ) ^ (-(2 / 3) : ℝ)) = c * (k : ℝ) ^ (1 / 3 : ℝ) := by
          have e2 : (1 / 3 : ℝ) = 1 + -(2 / 3) := by norm_num
          rw [e2, rpow_add k0, rpow_one]
          ring
        linarith
      have ratio : 8 * ρ / (3 * v) ≤ 8 * C / (3 * c) := by
        have p : (k : ℝ) ^ (-1 : ℝ) ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) :=
          rpow_le_rpow_of_exponent_le kR (by norm_num)
        rw [rpow_neg_one] at p
        have q : ρ ≤ C / c * v := by
          have a := mul_le_mul_of_nonneg_left p C0.le
          have b' := mul_le_mul_of_nonneg_left vlow (div_nonneg C0.le c0.le)
          have e1 : C / c * (c * (k : ℝ) ^ (-(2 / 3) : ℝ)) = C * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
            field_simp
          rw [div_eq_mul_inv C (k : ℝ)] at ρup
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have a := mul_le_mul_of_nonneg_left q (show 0 ≤ 24 * c by positivity)
        have e1 : 24 * c * (C / c * v) = 24 * C * v := by
          field_simp
        linarith
      have top : max K (8 * ρ / (3 * v)) ≤ M := max_le_max le_rfl ratio
      refine s.trans ?_
      have q0 : 0 < c * (k : ℝ) ^ (1 / 3 : ℝ) := mul_pos c0 (rpow_pos_of_pos k0 _)
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left top (by positivity)) (sqrt_pos.2 q0) (sqrt_le_sqrt kv)
    exact le_antisymm (ge_of_tendsto lim le) measureReal_nonneg
  have cover : (⋃ K : ℕ, {y : ℝ | |y| ≤ (K : ℝ)}) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨K, hK⟩ := exists_nat_ge |y|
    exact mem_iUnion.2 ⟨K, hK⟩
  have null : lam (⋃ K : ℕ, {y : ℝ | |y| ≤ (K : ℝ)}) = 0 :=
    measure_iUnion_null fun K =>
      (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (zero K (Nat.cast_nonneg K))
  rw [cover, measure_univ] at null
  exact one_ne_zero null

end Ch4
end ProximityRoutesKPZ
