/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Energy.Operator
public import FiniteRangeExclusion.Growth.Energy.Weights

/-!
# Energy is paid for by the end value

Let `g s` be a bounded function `G` at time `s`, and `T ≥ 0`.  Then `g T - g T ^ 2` is the function
`G - G ^ 2` at time `T` plus the integral over `s` of `carre (g s)` at time `T - s`, where
`carre g x = ∑ i, rate i * (g (move i x) - g x) ^ 2`.  All terms are nonnegative, so one may sum over
the states with the weights `μ` without asking for convergence.  The set of states may be
uncountable, but only countably many of them may have a weight (`integral_mass`).  The rule multiplies the weights by
`exp (lam * (T - s))` in the time `T - s`, and the flips of local extrema are a part of `carre`:
this is `energyBound`.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory
open scoped BoundedContinuousFunction ENNReal

namespace FiniteRangeExclusion.Growth.Energy

/-! ### The flips are a part of `carre` -/

variable {Ω I ι : Type*} [Fintype I] [Fintype ι] {R : Rings Ω I} {μ : Ω → ℝ} {lam : ℝ}
  {flip : ι → Ω → Ω} {low : ι → Ω → Prop} {p q : ℝ}

theorem mass_mono (hμ : ∀ x, 0 ≤ μ x) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    mass μ f ≤ mass μ g :=
  ENNReal.tsum_le_tsum fun x ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h x) (hμ x))

theorem mass_add (hμ : ∀ x, 0 ≤ μ x) {f g : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    mass μ (fun x ↦ f x + g x) = mass μ f + mass μ g := by
  unfold mass
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun x ↦ ?_
  rw [mul_add, ENNReal.ofReal_add (mul_nonneg (hμ x) (hf x)) (mul_nonneg (hμ x) (hg x))]

theorem mass_const_mul {c : ℝ} (hc : 0 ≤ c) (f : Ω → ℝ) :
    mass μ (fun x ↦ c * f x) = ENNReal.ofReal c * mass μ f := by
  unfold mass
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_mul hc]
  congr 1
  ring

theorem mass_sum (hμ : ∀ x, 0 ≤ μ x) {f : ι → Ω → ℝ} (hf : ∀ y x, 0 ≤ f y x) :
    mass μ (fun x ↦ ∑ y, f y x) = ∑ y, mass μ (f y) := by
  unfold mass
  rw [sum_tsum_comm]
  refine tsum_congr fun x ↦ ?_
  rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hμ x) (hf y x)]

/-- The energy in the flips is at most the mass of `carre`, up to the factor `(p + q) / 2`. -/
theorem energy_le (h : HasFlips R μ flip low p q) (hμ : ∀ x, 0 ≤ μ x) (G : Ω → ℝ) :
    ENNReal.ofReal (p + q) * energy μ flip G ≤
      2 * mass μ fun x ↦ ∑ i, R.rate i * (G (R.move i x) - G x) ^ 2 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : ι → Ω → ℝ,
      ∀ y x, a y x = if low y x then (G (flip y x) - G x) ^ 2 else 0 := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ι → Ω → ℝ,
      ∀ y x, b y x = if low y (flip y x) then (G (flip y x) - G x) ^ 2 else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have ha0 : ∀ y x, 0 ≤ a y x := fun y x ↦ by
    rw [ha]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hb0 : ∀ y x, 0 ≤ b y x := fun y x ↦ by
    rw [hb]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  -- minima and maxima contribute equally
  have hab : ∀ y, mass μ (b y) = mass μ (a y) := by
    intro y
    have e : ∀ x, ENNReal.ofReal (μ x * b y x) =
        ENNReal.ofReal (μ (flip y x) * a y (flip y x)) := by
      intro x
      have e1 : b y x = a y (flip y x) := by
        rw [ha, hb, h.flip_flip]
        by_cases hx : low y (flip y x)
        · rw [if_pos hx, if_pos hx]
          ring
        · rw [if_neg hx, if_neg hx]
      rw [e1, h.weight]
    unfold mass
    rw [tsum_congr e]
    exact (Function.Involutive.toPerm (flip y) (h.flip_flip y)).tsum_eq
      fun x ↦ ENNReal.ofReal (μ x * a y x)
  -- a flip starts at a minimum, or ends there, or does nothing
  have hD : ∀ y, mass μ (fun x ↦ (G (flip y x) - G x) ^ 2) = mass μ (a y) + mass μ (b y) := by
    intro y
    rw [← mass_add hμ (ha0 y) (hb0 y)]
    congr 1
    funext x
    rw [ha, hb]
    by_cases h1 : low y x
    · rw [if_pos h1, if_neg (h.low_flip y x h1), add_zero]
    · by_cases h2 : low y (flip y x)
      · rw [if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, h.eq_self y x h1 h2, sub_self, add_zero]
        norm_num
  have hD' : ∀ y, mass μ (fun x ↦ (G (flip y x) - G x) ^ 2) = mass μ (a y) + mass μ (a y) :=
    fun y ↦ by rw [hD y, hab y]
  have h1 : energy μ flip G = 2 * ∑ y, mass μ (a y) := by
    unfold energy
    rw [sum_congr rfl fun y _ ↦ hD' y, sum_add_distrib, two_mul]
  have h2 : ENNReal.ofReal (p + q) * ∑ y, mass μ (a y) ≤
      mass μ fun x ↦ ∑ i, R.rate i * (G (R.move i x) - G x) ^ 2 := by
    have e1 : ENNReal.ofReal (p + q) * ∑ y, mass μ (a y) =
        mass μ fun x ↦ p * ∑ y, a y x + q * ∑ y, b y x := by
      have sa : ∀ x, 0 ≤ p * ∑ y, a y x := fun x ↦
        mul_nonneg h.up_nonneg (sum_nonneg fun y _ ↦ ha0 y x)
      have sb : ∀ x, 0 ≤ q * ∑ y, b y x := fun x ↦
        mul_nonneg h.down_nonneg (sum_nonneg fun y _ ↦ hb0 y x)
      rw [mass_add hμ sa sb,
        mass_const_mul h.up_nonneg fun x ↦ ∑ y, a y x,
        mass_const_mul h.down_nonneg fun x ↦ ∑ y, b y x, mass_sum hμ ha0, mass_sum hμ hb0,
        sum_congr rfl fun y _ ↦ hab y, ENNReal.ofReal_add h.up_nonneg h.down_nonneg, add_mul]
    rw [e1]
    refine mass_mono hμ fun x ↦ ?_
    have e2 := h.le_rings G x
    have e3 : ∑ y, a y x = ∑ y, if low y x then (G (flip y x) - G x) ^ 2 else 0 :=
      sum_congr rfl fun y _ ↦ ha y x
    have e4 : ∑ y, b y x = ∑ y, if low y (flip y x) then (G (flip y x) - G x) ^ 2 else 0 :=
      sum_congr rfl fun y _ ↦ hb y x
    rw [e3, e4]
    convert e2
  calc ENNReal.ofReal (p + q) * energy μ flip G
      = 2 * (ENNReal.ofReal (p + q) * ∑ y, mass μ (a y)) := by rw [h1, mul_left_comm]
    _ ≤ _ := mul_le_mul' le_rfl h2

/-! ### The bound -/

theorem abs_le_one_of_mem {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) : |a| ≤ 1 :=
  abs_le.2 ⟨by linarith [h.1], h.2⟩

/-- States without a weight may be left out. -/
theorem mass_support (f : Ω → ℝ) :
    mass μ f = ∑' x : Function.support μ, ENNReal.ofReal (μ x * f x) := by
  symm
  refine tsum_subtype_eq_of_support_subset (s := Function.support μ)
    (f := fun x ↦ ENNReal.ofReal (μ x * f x)) fun x hx hμ ↦ hx ?_
  show ENNReal.ofReal (μ x * f x) = 0
  rw [hμ, zero_mul, ENNReal.ofReal_zero]

theorem measurable_mass (hc : (Function.support μ).Countable) {F : Ω → ℝ → ℝ}
    (hF : ∀ x, Measurable (F x)) : Measurable fun r ↦ mass μ fun x ↦ F x r := by
  haveI : Countable (Function.support μ) := hc.to_subtype
  have e : (fun r ↦ mass μ fun x ↦ F x r) = fun r ↦ ⨆ s : Finset (Function.support μ),
      ∑ x ∈ s, ENNReal.ofReal (μ x * F x r) :=
    funext fun r ↦ (mass_support _).trans ENNReal.tsum_eq_iSup_sum
  rw [e]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun x _ ↦
    ((hF x).const_mul (μ x)).ennreal_ofReal

/-- A sum with the weights `μ` and an integral over the time may be exchanged, if only countably
many states have a weight. -/
theorem integral_mass (hc : (Function.support μ).Countable) {F : Ω → ℝ → ℝ}
    (hF : ∀ x, Measurable (F x)) (s : Set ℝ) :
    ∫⁻ r in s, mass μ (fun x ↦ F x r) = ∑' x, ∫⁻ r in s, ENNReal.ofReal (μ x * F x r) := by
  haveI : Countable (Function.support μ) := hc.to_subtype
  have e2 : ∑' x : Function.support μ, ∫⁻ r in s, ENNReal.ofReal (μ x * F x r) =
      ∑' x, ∫⁻ r in s, ENNReal.ofReal (μ x * F x r) := by
    refine tsum_subtype_eq_of_support_subset
      (f := fun x ↦ ∫⁻ r in s, ENNReal.ofReal (μ x * F x r)) fun x hx hμ ↦ hx ?_
    show ∫⁻ r in s, ENNReal.ofReal (μ x * F x r) = 0
    have e3 : (fun r ↦ ENNReal.ofReal (μ x * F x r)) = fun _ ↦ 0 := funext fun r ↦ by
      rw [hμ, zero_mul, ENNReal.ofReal_zero]
    rw [e3, lintegral_zero]
  rw [← e2, lintegral_congr fun r ↦ mass_support fun x ↦ F x r]
  exact lintegral_tsum fun x ↦ ((hF x).const_mul (μ x)).ennreal_ofReal.aemeasurable

/-- **Energy is paid for by the end value.** -/
theorem energyBound (hc : (Function.support μ).Countable) (h : GrowsAt R μ lam)
    (hf : HasFlips R μ flip low p q) : EnergyBound R μ lam flip p q := by
  intro G hG T hT
  letI : TopologicalSpace Ω := ⊥
  haveI : DiscreteTopology Ω := ⟨rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Ω →ᵇ ℝ, ∀ x, g x = G x :=
    ⟨toBdd G 1 fun x ↦ abs_le_one_of_mem (hG x), fun _ ↦ rfl⟩
  have hgG : (g : Ω → ℝ) = G := funext hg
  have hs : ∀ s, R.semi s G = flow R s g := fun s ↦ by
    rw [← hgG]
    exact semi_eq_flow R s g
  -- the integrand, as a function of the state and of the time
  obtain ⟨F, hF⟩ : ∃ F : Ω → ℝ → ℝ, ∀ x s, F x s =
      flow R (T - s) (carre (genOp R) (flow R s g)) x :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hFc : ∀ x, Continuous (F x) := fun x ↦ by
    have e : F x = fun s ↦ flow R (T - s) (carre (genOp R) (flow R s g)) x := funext (hF x)
    rw [e]
    exact continuous_integrand (genOp R) T g (evalAt x)
  have hcarre : ∀ u : Ω →ᵇ ℝ, ∀ x, 0 ≤ carre (genOp R) u x := fun u x ↦ by
    rw [carre_apply]
    exact sum_nonneg fun i _ ↦ mul_nonneg (h.rates i) (sq_nonneg _)
  have hF0 : ∀ x, ∀ s ∈ Set.Icc 0 T, 0 ≤ F x s := fun x s hsT ↦ by
    rw [hF]
    exact flow_nonneg h.rates (sub_nonneg.2 hsT.2) (hcarre _) x
  -- at each time
  have h1 : ∀ s ∈ Set.Icc 0 T,
      ENNReal.ofReal (p + q) *
          (ENNReal.ofReal (Real.exp (lam * (T - s))) * energy μ flip (R.semi s G)) ≤
        2 * ∑' x, ENNReal.ofReal (μ x * F x s) := by
    intro s hsT
    have e1 : ∑' x, ENNReal.ofReal (μ x * F x s) =
        ENNReal.ofReal (Real.exp (lam * (T - s))) *
          mass μ ⇑(carre (genOp R) (flow R s g)) := by
      have e0 := mass_semi h (sub_nonneg.2 hsT.2) (Rings.tame_of_bounded fun x ↦
        (carre (genOp R) (flow R s g)).norm_coe_le_norm x) (hcarre (flow R s g))
      rw [semi_eq_flow] at e0
      rw [← e0]
      exact tsum_congr fun x ↦ by rw [hF]
    have e2 := energy_le hf h.nonneg (flow R s g)
    have e3 : (mass μ fun x ↦ ∑ i, R.rate i * (flow R s g (R.move i x) - flow R s g x) ^ 2) =
        mass μ ⇑(carre (genOp R) (flow R s g)) := by
      congr 1
      funext x
      exact (carre_apply R _ x).symm
    rw [e3] at e2
    rw [hs s, e1, mul_left_comm, mul_left_comm 2]
    exact mul_le_mul' le_rfl e2
  -- integrate over the time, for each state
  have h2 : ∀ x, ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (μ x * F x s) ≤
      ENNReal.ofReal (μ x * (R.semi T G x - R.semi T G x ^ 2)) := by
    intro x
    have c1 : Continuous fun s ↦ μ x * F x s := continuous_const.mul (hFc x)
    have e1 : ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (μ x * F x s) =
        ENNReal.ofReal (∫ s in Set.Icc 0 T, μ x * F x s) :=
      (ofReal_integral_eq_lintegral_ofReal c1.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hsT ↦
          mul_nonneg (h.nonneg x) (hF0 x s hsT))).symm
    have e2 : ∫ s in Set.Icc 0 T, μ x * F x s = μ x * ∫ s in (0 : ℝ)..T, F x s := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hT]
    have e3 : ∫ s in (0 : ℝ)..T, F x s =
        flow R T g x - flow R T g x ^ 2 - flow R T (g - g * g) x := by
      have e0 : ∫ s in (0 : ℝ)..T, F x s =
          ∫ s in (0 : ℝ)..T, evalAt x (expo (genOp R) (T - s)
            (carre (genOp R) (expo (genOp R) s g))) :=
        intervalIntegral.integral_congr fun s _ ↦ hF x s
      rw [e0, duhamel, pow_two]
      rfl
    have e4 : 0 ≤ flow R T (g - g * g) x := by
      refine flow_nonneg h.rates hT (fun y ↦ ?_) x
      have e5 : (g - g * g) y = G y - G y * G y := by
        rw [← hg y]
        rfl
      rw [e5]
      nlinarith [(hG y).1, (hG y).2]
    rw [e1, e2, e3, hs T]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by linarith) (h.nonneg x))
  have h3 : ∫⁻ s in Set.Icc 0 T, ∑' x, ENNReal.ofReal (μ x * F x s) ≤
      mass μ fun x ↦ R.semi T G x - R.semi T G x ^ 2 :=
    (integral_mass hc (fun x ↦ (hFc x).measurable) _).le.trans (ENNReal.tsum_le_tsum h2)
  calc ENNReal.ofReal (p + q) * ∫⁻ s in Set.Icc 0 T,
        ENNReal.ofReal (Real.exp (lam * (T - s))) * energy μ flip (R.semi s G)
      = ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (p + q) *
          (ENNReal.ofReal (Real.exp (lam * (T - s))) * energy μ flip (R.semi s G)) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in Set.Icc 0 T, 2 * ∑' x, ENNReal.ofReal (μ x * F x s) :=
        setLIntegral_mono' measurableSet_Icc h1
    _ = 2 * ∫⁻ s in Set.Icc 0 T, ∑' x, ENNReal.ofReal (μ x * F x s) :=
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top
    _ ≤ _ := mul_le_mul' le_rfl h3

end FiniteRangeExclusion.Growth.Energy
