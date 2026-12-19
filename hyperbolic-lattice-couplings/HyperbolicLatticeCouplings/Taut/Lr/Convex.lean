/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Overlap
public import HyperbolicLatticeCouplings.Taut.Lr.Power
public import HyperbolicLatticeCouplings.Taut.Lr.Weight
public import Mathlib.Analysis.MeanInequalitiesPow

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Averages contract in a uniformly convex space

Let `Γ` be a cocompact subgroup of `G` that acts by linear isometries on a Banach space `E` with

  `‖a + b‖ ^ r + ‖a - b‖ ^ r ≤ 2 ^ (r - 1) (‖a‖ ^ r + ‖b‖ ^ r)`   (`IsConvexNorm`).

This is J. A. Clarkson's inequality (1936) if `E` is `L ^ r`, `2 ≤ r`, with values in a Hilbert
space (`isConvexNorm_Lp`). Suppose that some element of a fixed finite set moves each vector `x ≠ 0`
by at least `ε ‖x‖`. Then the average over a density `p` of an equivariant function `Φ : G → E` is
shorter than `Φ`, by a factor that depends only on `p`, `ε` and `r` (`exists_contraction_rpow`).

The reason is as follows. Let `Ψ` be the average and `V g = ∫ p k ‖Φ (g k) - Ψ g‖ ^ r` (`spread`).
The inequality above bounds `V g` by a multiple of `∫ p k ‖Φ (g k)‖ ^ r - ‖Ψ g‖ ^ r` (`spread_le`).
The averages at `g` and at `γ g` use the same values of `Φ` with different weights, so their
distance is at most a constant times the root of order `r` of `V g`, as long as the weights overlap.
But `Ψ (γ g)` is the image of `Ψ g` under `γ`, and some `γ` of the finite set moves `Ψ g` by at
least `ε ‖Ψ g‖`.

That such a gap makes averages contract on uniformly convex spaces is due to C. Druţu and P. Nowak
(J. reine angew. Math. 754, 2019), for averages over the group that acts.
-/

@[expose] public section

open MeasureTheory Topology
open HyperbolicLatticeCouplings.Lib.Taut.Kazhdan (Domain)
open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

/-! ### Clarkson's inequality -/

/-- Clarkson's inequality for the exponent `r`. -/
def IsConvexNorm (E : Type*) [NormedAddCommGroup E] (r : ℝ) : Prop :=
  ∀ a b : E, ‖a + b‖ ^ r + ‖a - b‖ ^ r ≤ 2 ^ (r - 1) * (‖a‖ ^ r + ‖b‖ ^ r)

theorem sq_rpow_half {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : (a ^ 2) ^ (r / 2) = a ^ r := by
  rw [sq_rpow ha]
  congr 1
  ring

theorem isConvexNorm_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r : ℝ}
    (hr : 2 ≤ r) : IsConvexNorm F r := fun a b => by
  have h1 : 1 ≤ r / 2 := by linarith
  have e : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 1 / 2 * (2 * ‖a‖) ^ 2 + 1 / 2 * (2 * ‖b‖) ^ 2 := by
    rw [parallelogram_law_with_norm ℝ a b]
    ring
  have ha : 0 ≤ 2 * ‖a‖ := mul_nonneg two_pos.le (norm_nonneg a)
  have hb : 0 ≤ 2 * ‖b‖ := mul_nonneg two_pos.le (norm_nonneg b)
  calc ‖a + b‖ ^ r + ‖a - b‖ ^ r = (‖a + b‖ ^ 2) ^ (r / 2) + (‖a - b‖ ^ 2) ^ (r / 2) := by
        rw [sq_rpow_half (norm_nonneg _), sq_rpow_half (norm_nonneg _)]
    _ ≤ (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) ^ (r / 2) :=
        Real.add_rpow_le_rpow_add (sq_nonneg _) (sq_nonneg _) h1
    _ = (1 / 2 * (2 * ‖a‖) ^ 2 + 1 / 2 * (2 * ‖b‖) ^ 2) ^ (r / 2) := by rw [e]
    _ ≤ 1 / 2 * ((2 * ‖a‖) ^ 2) ^ (r / 2) + 1 / 2 * ((2 * ‖b‖) ^ 2) ^ (r / 2) :=
        (convexOn_rpow h1).2 (Set.mem_Ici.2 (sq_nonneg (2 * ‖a‖)))
          (Set.mem_Ici.2 (sq_nonneg (2 * ‖b‖))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    _ = 2 ^ (r - 1) * (‖a‖ ^ r + ‖b‖ ^ r) := by
        rw [sq_rpow_half ha, sq_rpow_half hb, Real.mul_rpow two_pos.le (norm_nonneg a),
          Real.mul_rpow two_pos.le (norm_nonneg b), Real.rpow_sub_one two_ne_zero]
        ring

theorem isConvexNorm_Lp {X : Type*} [MeasurableSpace X] {m : Measure X} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 2 ≤ r) : IsConvexNorm (Lp H (ENNReal.ofReal r) m) r := fun u v => by
  have h0 : 0 < r := two_pos.trans_le hr
  have i1 := integrable_norm_rpow h0 (u + v)
  have i2 := integrable_norm_rpow h0 (u - v)
  have i3 := integrable_norm_rpow h0 u
  have i4 := integrable_norm_rpow h0 v
  rw [norm_rpow_eq h0 (u + v), norm_rpow_eq h0 (u - v), norm_rpow_eq h0 u, norm_rpow_eq h0 v,
    ← integral_add i1 i2, ← integral_add i3 i4, ← integral_const_mul]
  refine integral_mono_ae (i1.add i2) ((i3.add i4).const_mul _) ?_
  filter_upwards [Lp.coeFn_add u v, Lp.coeFn_sub u v] with x h1 h2
  change ‖(u + v : Lp H (ENNReal.ofReal r) m) x‖ ^ r + ‖(u - v : Lp H (ENNReal.ofReal r) m) x‖ ^ r ≤
    2 ^ (r - 1) * (‖u x‖ ^ r + ‖v x‖ ^ r)
  rw [h1, h2]
  exact isConvexNorm_inner hr (u x) (v x)

/-! ### The variance -/

universe v w

variable {G : Type w} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] {p : G → ℝ} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Φ : G → E} {r : ℝ}

theorem norm_conv_rpow_le (hp : Continuous p) (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g)
    (hp1 : ∫ k, p k ∂μ = 1) (hr : 1 ≤ r) (hΦ : Continuous Φ) (g : G) :
    ‖conv μ p Φ g‖ ^ r ≤ conv μ p (fun x => ‖Φ x‖ ^ r) g := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  haveI := isProbabilityMeasure_density (μ := μ) hp hc h0 hp1
  have hn : Continuous fun x => ‖Φ x‖ ^ r := hΦ.norm.rpow_const fun _ => Or.inr hr0
  have i1 : Integrable (fun k => ‖Φ (g * k)‖) (density μ p) :=
    integrable_density hp h0 (integrable_conv hp hc hΦ.norm g)
  have i2 : Integrable (fun k => ‖Φ (g * k)‖ ^ r) (density μ p) :=
    integrable_density hp h0 (integrable_conv hp hc hn g)
  have h1 : (∫ k, ‖Φ (g * k)‖ ∂density μ p) ^ r ≤ ∫ k, ‖Φ (g * k)‖ ^ r ∂density μ p :=
    (convexOn_rpow hr).map_integral_le
      (continuousOn_id.rpow_const fun _ _ => Or.inr hr0) isClosed_Ici
      (ae_of_all _ fun k => norm_nonneg _) i1 i2
  have h2 : conv μ p Φ g = ∫ k, Φ (g * k) ∂density μ p := (integral_density hp h0 _).symm
  have h3 : conv μ p (fun x => ‖Φ x‖ ^ r) g = ∫ k, ‖Φ (g * k)‖ ^ r ∂density μ p :=
    (integral_density hp h0 _).symm
  rw [h2, h3]
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) hr0).trans h1

/-- The mean distance of the values of `Φ` from their average, to the power `r`. -/
def spread (μ : Measure G) (r : ℝ) (p : G → ℝ) (Φ : G → E) (g : G) : ℝ :=
  ∫ k, p k * ‖Φ (g * k) - conv μ p Φ g‖ ^ r ∂μ

theorem continuous_dist_rpow (hr : 0 ≤ r) (hΦ : Continuous Φ) (g : G) (a : E) :
    Continuous fun k => ‖Φ (g * k) - a‖ ^ r :=
  ((hΦ.comp (continuous_const_mul g)).sub continuous_const).norm.rpow_const fun _ => Or.inr hr

theorem spread_le [CompleteSpace E] (hE : IsConvexNorm E r) (hp : Continuous p)
    (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g) (hp1 : ∫ k, p k ∂μ = 1) (hr : 1 ≤ r)
    (hΦ : Continuous Φ) (g : G) :
    spread μ r p Φ g ≤
      2 ^ (r - 1) * (conv μ p (fun x => ‖Φ x‖ ^ r) g - ‖conv μ p Φ g‖ ^ r) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  obtain ⟨a, ha⟩ : ∃ a, a = conv μ p Φ g := ⟨_, rfl⟩
  have ip : Integrable p μ := hp.integrable_of_hasCompactSupport hc
  have i1 : Integrable (fun k => p k * ‖Φ (g * k)‖ ^ r) μ := by
    have h := integrable_weight (μ := μ) hp hc (continuous_dist_rpow hr0 hΦ g 0)
    simpa only [sub_zero] using h
  have hv : Continuous fun x => Φ x + a := hΦ.add continuous_const
  have i2 : Integrable (fun k => p k * ‖Φ (g * k) + a‖ ^ r) μ := by
    have h := integrable_weight (μ := μ) hp hc (continuous_dist_rpow hr0 hΦ g (-a))
    simpa only [sub_neg_eq_add] using h
  have i3 : Integrable (fun k => p k * ‖Φ (g * k) - a‖ ^ r) μ :=
    integrable_weight hp hc (continuous_dist_rpow hr0 hΦ g a)
  -- the average of `Φ + a` is `2 a`
  have h1 : 2 ^ r * ‖a‖ ^ r ≤ ∫ k, p k * ‖Φ (g * k) + a‖ ^ r ∂μ := by
    have e : conv μ p (fun x => Φ x + a) g = (2 : ℝ) • a := by
      have e1 : conv μ p (fun x => Φ x + a) g = conv μ p Φ g + (∫ k, p k ∂μ) • a := by
        rw [conv, conv, ← integral_smul_const, ← integral_add (integrable_conv hp hc hΦ g)
          (ip.smul_const a)]
        exact integral_congr_ae (ae_of_all _ fun k => smul_add _ _ _)
      rw [e1, hp1, ← ha, one_smul, two_smul]
    have h := norm_conv_rpow_le (μ := μ) hp hc h0 hp1 hr hv g
    rw [e, norm_smul, Real.norm_of_nonneg two_pos.le, Real.mul_rpow two_pos.le (norm_nonneg a)] at h
    exact h
  have h2 : ∫ k, (p k * ‖Φ (g * k) + a‖ ^ r + p k * ‖Φ (g * k) - a‖ ^ r) ∂μ ≤
      ∫ k, 2 ^ (r - 1) * (p k * ‖Φ (g * k)‖ ^ r + p k * ‖a‖ ^ r) ∂μ := by
    refine integral_mono (i2.add i3) ((i1.add (ip.mul_const _)).const_mul _) fun k => ?_
    change p k * ‖Φ (g * k) + a‖ ^ r + p k * ‖Φ (g * k) - a‖ ^ r ≤
      2 ^ (r - 1) * (p k * ‖Φ (g * k)‖ ^ r + p k * ‖a‖ ^ r)
    have h := mul_le_mul_of_nonneg_left (hE (Φ (g * k)) a) (h0 k)
    linarith
  rw [integral_add i2 i3, integral_const_mul, integral_add i1 (ip.mul_const _),
    integral_mul_const, hp1, one_mul] at h2
  have h3 : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  have h4 : spread μ r p Φ g = ∫ k, p k * ‖Φ (g * k) - a‖ ^ r ∂μ := by rw [ha, spread]
  have h5 : conv μ p (fun x => ‖Φ x‖ ^ r) g = ∫ k, p k * ‖Φ (g * k)‖ ^ r ∂μ := rfl
  rw [h4, h5, ← ha]
  rw [h3] at h1
  linarith

/-- Two averages whose weights overlap are close if the variances are small. -/
theorem overlap_mul_rpow_le (hE : IsConvexNorm E r) (hp : Continuous p) (hc : HasCompactSupport p)
    (h0 : ∀ g, 0 ≤ p g) (hr : 0 ≤ r) (hΦ : Continuous Φ) (g x : G) :
    overlap μ p x * ‖conv μ p Φ (g * x) - conv μ p Φ g‖ ^ r ≤
      2 ^ (r - 1) * (spread μ r p Φ g + spread μ r p Φ (g * x)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = conv μ p Φ g := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = conv μ p Φ (g * x) := ⟨_, rfl⟩
  have hp' : Continuous fun k => p (x⁻¹ * k) := hp.comp (continuous_const_mul x⁻¹)
  have hc' : HasCompactSupport fun k => p (x⁻¹ * k) := hc.comp_homeomorph (Homeomorph.mulLeft x⁻¹)
  have i1 : Integrable (fun k => p k * ‖Φ (g * k) - a‖ ^ r) μ :=
    integrable_weight hp hc (continuous_dist_rpow hr hΦ g a)
  have i2 : Integrable (fun k => p (x⁻¹ * k) * ‖Φ (g * k) - b‖ ^ r) μ :=
    integrable_weight hp' hc' (continuous_dist_rpow hr hΦ g b)
  have h1 : spread μ r p Φ (g * x) = ∫ k, p (x⁻¹ * k) * ‖Φ (g * k) - b‖ ^ r ∂μ := by
    rw [← integral_mul_left_eq_self (μ := μ) (fun k => p (x⁻¹ * k) * ‖Φ (g * k) - b‖ ^ r) x]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change p k * ‖Φ (g * x * k) - conv μ p Φ (g * x)‖ ^ r =
      p (x⁻¹ * (x * k)) * ‖Φ (g * (x * k)) - b‖ ^ r
    rw [inv_mul_cancel_left, mul_assoc, ← hb]
  have h2 : spread μ r p Φ g = ∫ k, p k * ‖Φ (g * k) - a‖ ^ r ∂μ := by rw [ha, spread]
  have i3 : Integrable (fun k => min (p k) (p (x⁻¹ * k)) * ‖b - a‖ ^ r) μ :=
    ((continuous_min hp x).integrable_of_hasCompactSupport
      (hasCompactSupport_min hc h0 x)).mul_const _
  rw [h1, h2, ← ha, ← hb, overlap, ← integral_mul_const, ← integral_add i1 i2,
    ← integral_const_mul]
  refine integral_mono i3 ((i1.add i2).const_mul _) fun k => ?_
  change min (p k) (p (x⁻¹ * k)) * ‖b - a‖ ^ r ≤
    2 ^ (r - 1) * (p k * ‖Φ (g * k) - a‖ ^ r + p (x⁻¹ * k) * ‖Φ (g * k) - b‖ ^ r)
  have h3 : 0 ≤ min (p k) (p (x⁻¹ * k)) := le_min (h0 _) (h0 _)
  have h4 : ‖b - a‖ ^ r ≤ 2 ^ (r - 1) * (‖Φ (g * k) - a‖ ^ r + ‖Φ (g * k) - b‖ ^ r) := by
    have h := hE (Φ (g * k) - a) (Φ (g * k) - b)
    rw [sub_sub_sub_cancel_left] at h
    exact (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)).trans h
  have h5 := mul_le_mul_of_nonneg_right (min_le_left (p k) (p (x⁻¹ * k)))
    (Real.rpow_nonneg (norm_nonneg (Φ (g * k) - a)) r)
  have h6 := mul_le_mul_of_nonneg_right (min_le_right (p k) (p (x⁻¹ * k)))
    (Real.rpow_nonneg (norm_nonneg (Φ (g * k) - b)) r)
  have h7 : (0 : ℝ) ≤ 2 ^ (r - 1) := Real.rpow_nonneg two_pos.le _
  calc min (p k) (p (x⁻¹ * k)) * ‖b - a‖ ^ r
      ≤ min (p k) (p (x⁻¹ * k)) *
          (2 ^ (r - 1) * (‖Φ (g * k) - a‖ ^ r + ‖Φ (g * k) - b‖ ^ r)) :=
        mul_le_mul_of_nonneg_left h4 h3
    _ = 2 ^ (r - 1) * (min (p k) (p (x⁻¹ * k)) * ‖Φ (g * k) - a‖ ^ r +
          min (p k) (p (x⁻¹ * k)) * ‖Φ (g * k) - b‖ ^ r) := by ring
    _ ≤ 2 ^ (r - 1) * (p k * ‖Φ (g * k) - a‖ ^ r + p (x⁻¹ * k) * ‖Φ (g * k) - b‖ ^ r) :=
        mul_le_mul_of_nonneg_left (add_le_add h5 h6) h7

/-! ### The contraction -/

variable {Γ : Subgroup G}

/-- **Averages contract.** There is a compact set such that every density that is positive on it
has a factor `c < 1` for all actions of `Γ` by linear isometries on a space with Clarkson's
inequality for which some element of `Q` moves each vector `x ≠ 0` by at least `ε ‖x‖`. -/
theorem exists_contraction_rpow [Countable Γ] [μ.IsMulRightInvariant] (Q : Finset Γ)
    (D : Domain μ Γ) (hD : IsCompact (closure D.carrier)) :
    ∃ K : Set G, IsCompact K ∧ ∀ p : G → ℝ, Continuous p → HasCompactSupport p → (∀ g, 0 ≤ p g) →
      ∫ k, p k ∂μ = 1 → (∀ x ∈ K, 0 < p x) → ∀ {ε r : ℝ}, 0 < ε → 1 ≤ r → ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
        ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
          (π : Γ →* (E ≃ₗᵢ[ℝ] E)), IsConvexNorm E r →
          (∀ x : E, x ≠ 0 → ∃ q ∈ Q, ε * ‖x‖ ≤ ‖π q x - x‖) → ∀ Φ : G → E, Continuous Φ →
            (∀ (γ : Γ) (g : G), Φ (γ • g) = π γ (Φ g)) →
              ∫ g in D.carrier, ‖conv μ p Φ g‖ ^ r ∂μ ≤ c * ∫ g in D.carrier, ‖Φ g‖ ^ r ∂μ := by
  let j : Γ → G → G := fun q g => g⁻¹ * ((q : G) * g)
  have hj : ∀ q, Continuous (j q) := fun q =>
    continuous_id.inv.mul (continuous_const.mul continuous_id)
  refine ⟨{1} ∪ ⋃ q ∈ Q, j q '' closure D.carrier,
    isCompact_singleton.union (Q.isCompact_biUnion fun q _ => hD.image (hj q)), ?_⟩
  intro p hp hc h0 hp1 hpos ε r hε hr
  obtain ⟨a, ha, hov⟩ := exists_overlap_le (μ := μ) hp hc h0 (hpos 1 (Or.inl rfl))
    (Q.isCompact_biUnion fun q _ => hD.image (hj q)) fun x hx => hpos x (Or.inr hx)
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hea : 0 < a * ε ^ r := mul_pos ha (Real.rpow_pos_of_pos hε r)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ (r - 1) := ⟨_, rfl⟩
  have hT0 : 0 < T := by
    rw [hT]
    exact Real.rpow_pos_of_pos two_pos _
  have hB : 0 < 2 * (T * T) := mul_pos two_pos (mul_pos hT0 hT0)
  have hAB : 0 < a * ε ^ r + 2 * (T * T) := add_pos hea hB
  refine ⟨2 * (T * T) / (a * ε ^ r + 2 * (T * T)), (div_pos hB hAB).le, ?_, ?_⟩
  · rw [div_lt_one hAB]
    exact lt_add_of_pos_left _ hea
  intro E _ _ _ π hE hπ Φ hΦ hi
  have hΨ : ∀ (γ : Γ) (g : G), conv μ p Φ (γ • g) = π γ (conv μ p Φ g) := fun γ g =>
    conv_equiv p fun k => (congrArg Φ (mul_assoc (γ : G) g k)).trans (hi γ (g * k))
  have hV : ∀ (γ : Γ) (g : G), spread μ r p Φ (γ • g) = spread μ r p Φ g := fun γ g => by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have h1 : Φ (γ • g * k) = π γ (Φ (g * k)) :=
      (congrArg Φ (mul_assoc (γ : G) g k)).trans (hi γ (g * k))
    change p k * ‖Φ (γ • g * k) - conv μ p Φ (γ • g)‖ ^ r =
      p k * ‖Φ (g * k) - conv μ p Φ g‖ ^ r
    rw [h1, hΨ, ← map_sub, LinearIsometryEquiv.norm_map]
  -- the inequality at one point
  have key : ∀ g ∈ D.carrier, (a * ε ^ r + 2 * (T * T)) * ‖conv μ p Φ g‖ ^ r ≤
      2 * (T * T) * conv μ p (fun x => ‖Φ x‖ ^ r) g := fun g hg => by
    rcases eq_or_ne (conv μ p Φ g) 0 with hz | hz
    · rw [hz, norm_zero, Real.zero_rpow (one_pos.trans_le hr).ne', mul_zero]
      exact mul_nonneg hB.le (integral_nonneg fun k =>
        mul_nonneg (h0 k) (Real.rpow_nonneg (norm_nonneg _) _))
    have h1 := spread_le (μ := μ) hE hp hc h0 hp1 hr hΦ g
    obtain ⟨q, hq, hqm⟩ := hπ (conv μ p Φ g) hz
    have h3 : g * j q g = q • g := mul_inv_cancel_left g _
    have h4 := overlap_mul_rpow_le (μ := μ) hE hp hc h0 hr0 hΦ g (j q g)
    rw [h3, hV, hΨ] at h4
    have h5 : a ≤ overlap μ p (j q g) :=
      hov _ (Set.mem_biUnion hq (Set.mem_image_of_mem _ (subset_closure hg)))
    have h6 := Real.rpow_le_rpow (mul_nonneg hε.le (norm_nonneg _)) hqm hr0
    rw [Real.mul_rpow hε.le (norm_nonneg _)] at h6
    have h7 : a * ε ^ r * ‖conv μ p Φ g‖ ^ r ≤ T * (spread μ r p Φ g + spread μ r p Φ g) := by
      rw [hT]
      calc a * ε ^ r * ‖conv μ p Φ g‖ ^ r = a * (ε ^ r * ‖conv μ p Φ g‖ ^ r) := mul_assoc _ _ _
        _ ≤ a * ‖π q (conv μ p Φ g) - conv μ p Φ g‖ ^ r := mul_le_mul_of_nonneg_left h6 ha.le
        _ ≤ overlap μ p (j q g) * ‖π q (conv μ p Φ g) - conv μ p Φ g‖ ^ r :=
          mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ _ := h4
    rw [← hT] at h1
    have h8 := mul_le_mul_of_nonneg_left h1 (mul_pos two_pos hT0).le
    linarith
  have hn : Continuous fun x => ‖Φ x‖ ^ r := hΦ.norm.rpow_const fun _ => Or.inr hr0
  have hc2 : Continuous fun g => ‖conv μ p Φ g‖ ^ r :=
    (continuous_conv hp hc hΦ).norm.rpow_const fun _ => Or.inr hr0
  have h1 := setIntegral_mono_on
    ((integrableOn_domain D hD hc2).const_mul (a * ε ^ r + 2 * (T * T)))
    ((integrableOn_domain D hD (continuous_conv (μ := μ) hp hc hn)).const_mul (2 * (T * T)))
    D.measurableSet key
  rw [integral_const_mul, integral_const_mul, setIntegral_conv D hD hp hc hn fun γ g => by
    rw [hi, LinearIsometryEquiv.norm_map], hp1, one_mul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hAB, mul_comm]
  exact h1

end HyperbolicLatticeCouplings.Lib.Taut.Lr
