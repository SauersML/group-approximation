/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Contact
public import KExclusionFlux.KExclusion.Price.Several

/-!
# The law of the least prices to a flat end

`flat K p ω 0 n x` is the least price of a way that begins at the place `x` and goes on for `n`
units of time, to any place.  Together for finitely many places `x` these prices have the law of
the heights of K-exclusion minus their straight start, for the slope `K - p`
(`integral_heights_eq_flat`, `tendsto_semi_flat`).

For two places this gives the law of the difference (`tendsto_semi_flat_sub`), with all its
absolute moments (`tendsto_semi_flat_pow`): they are limits of means in large boxes.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped Nat

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings

variable {K p : ℝ}

theorem flat_eq_toEnds (K p : ℝ) (ω : Blocks) (n : ℕ) (x : ℤ) :
    flat K p ω 0 n x = toEnds (K - p) p (fun _ ↦ 0) ω n x :=
  iInf_congr fun _ ↦ (add_zero _).symm

section Several

variable {κ : Type*} [Fintype κ] {G : (κ → ℝ) → ℝ} {C c : ℝ}

omit [Fintype κ] in
/-- **The heights over their straight start have jointly the law of the least prices to a flat
end.**  For what an equation of means says about the laws see `integral_heights_eq_toEnds`. -/
theorem integral_heights_eq_flat (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (x : κ → ℤ)
    (hGm : Measurable G) :
    ∫ ω, G (fun i ↦ heightAt K (K - p) (line (K - p)) ω n (x i) - (K - p) * (x i : ℝ))
        ∂blockLaw = ∫ ω, G (fun i ↦ flat K p ω 0 n (x i)) ∂blockLaw := by
  have hq : 0 ≤ K - p := sub_nonneg.2 hpK
  have hqK : K - p ≤ K := sub_le_self K hp
  have h1 := integral_heights_eq_toEnds (admissible_line hq hqK) hq hqK n x
    (G := fun r ↦ G fun i ↦ r i - (K - p) * (x i : ℝ))
    (hGm.comp (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).sub_const _))
  refine h1.trans (integral_congr_ae (ae_of_all _ fun ω ↦ congrArg G (funext fun i ↦ ?_)))
  change (K - p) * (x i : ℝ) + toEnds (K - p) (K - (K - p))
    (fun y ↦ line (K - p) y - (K - p) * (y : ℝ)) ω n (x i) - (K - p) * (x i : ℝ) =
      flat K p ω 0 n (x i)
  have h2 : (fun y : ℤ ↦ line (K - p) y - (K - p) * (y : ℝ)) = fun _ ↦ 0 :=
    funext fun _ ↦ sub_self _
  rw [flat_eq_toEnds, h2, sub_sub_cancel, add_sub_cancel_left]

/-- **In large boxes the heights over their straight start have jointly nearly the law of the least
prices to a flat end.** -/
theorem tendsto_semi_flat (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (x : κ → ℤ) (hGm : Measurable G)
    (hc : 0 ≤ c) (hG : ∀ r, |G r| ≤ C * Real.exp (c * ∑ i, |r i|)) :
    Tendsto (fun m : ℕ ↦ (box K (wide m)).semi n
      (fun h ↦ G fun i ↦ h (x i) - (K - p) * (x i : ℝ)) (line (K - p))) atTop
      (𝓝 (∫ ω, G (fun i ↦ flat K p ω 0 n (x i)) ∂blockLaw)) := by
  have hq : 0 ≤ K - p := sub_nonneg.2 hpK
  have hqK : K - p ≤ K := sub_le_self K hp
  have h1 := tendsto_semi_heights (admissible_line hq hqK) hq hqK n x
    (G := fun r ↦ G fun i ↦ r i + -((K - p) * (x i : ℝ)))
    (hGm.comp (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).add_const _)) hc
    (growth_shift hc hG fun i ↦ -((K - p) * (x i : ℝ)))
  simp only [← sub_eq_add_neg] at h1
  rw [← integral_heights_eq_flat hp hpK n x hGm]
  exact h1

end Several

/-- **Two places:** the law of the difference of the least prices to a flat end. -/
theorem tendsto_semi_flat_sub (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (x y : ℤ) {G : ℝ → ℝ}
    (hGm : Measurable G) {C c : ℝ} (hc : 0 ≤ c) (hG : ∀ r, |G r| ≤ C * Real.exp (c * |r|)) :
    Tendsto (fun m : ℕ ↦ (box K (wide m)).semi n
      (fun h ↦ G (h x - h y - (K - p) * ((x : ℝ) - y))) (line (K - p))) atTop
      (𝓝 (∫ ω, G (flat K p ω 0 n x - flat K p ω 0 n y) ∂blockLaw)) := by
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hG 0)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (Real.exp_pos (c * |(0 : ℝ)|))
  have h0 : ∀ r : Fin 2 → ℝ, |G (r 0 - r 1)| ≤ C * Real.exp (c * ∑ i, |r i|) := by
    intro r
    refine (hG _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [Fin.sum_univ_two]
    exact abs_sub (r 0) (r 1)
  have h1 := tendsto_semi_flat hp hpK n ![x, y] (G := fun r ↦ G (r 0 - r 1))
    (hGm.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))) hc h0
  refine h1.congr fun m ↦ ?_
  refine congrArg (fun F : (ℤ → ℝ) → ℝ ↦ (box K (wide m)).semi n F (line (K - p)))
    (funext fun h ↦ congrArg G ?_)
  change h x - (K - p) * (x : ℝ) - (h y - (K - p) * (y : ℝ)) =
    h x - h y - (K - p) * ((x : ℝ) - y)
  ring

/-- **Two places, all moments.** -/
theorem tendsto_semi_flat_pow (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (x y : ℤ) (q : ℕ) :
    Tendsto (fun m : ℕ ↦ (box K (wide m)).semi n
      (fun h ↦ |h x - h y - (K - p) * ((x : ℝ) - y)| ^ q) (line (K - p))) atTop
      (𝓝 (∫ ω, |flat K p ω 0 n x - flat K p ω 0 n y| ^ q ∂blockLaw)) := by
  have hm : Measurable fun r : ℝ ↦ |r| ^ q := (continuous_abs.pow q).measurable
  refine tendsto_semi_flat_sub hp hpK n x y (G := fun r ↦ |r| ^ q) hm (C := (q ! : ℝ)) (c := 1)
    zero_le_one fun r ↦ ?_
  have h1 := Real.pow_div_factorial_le_exp |r| (abs_nonneg r) q
  rw [div_le_iff₀' (Nat.cast_pos.2 q.factorial_pos)] at h1
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg r) q), one_mul]
  exact h1

end KExclusionFlux.KExclusion.Price
