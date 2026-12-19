/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Kazhdan.DelormeFixedPoint
public import HyperbolicLatticeCouplings.Kazhdan.KazhdanNearInvariantVector
public import HyperbolicLatticeCouplings.Taut.Lr.Mazur
public import HyperbolicLatticeCouplings.Taut.Lr.Weight

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The part of `L ^ r` without invariant vectors

Let a group `Γ` act on `L ^ r`, `2 ≤ r`, by linear isometries `π γ` that move the norms of the
values by an action on the space that preserves the measure. For `w` and `f` in `L ^ r` put

  `pair w f = ∫ ‖w‖ ^ (r - 2) ⟪f, w⟫`.

The functions `f` with `pair w f = 0` for all invariant `w` form a closed invariant subspace
(`moving`). If `Γ` has property (T), some element of a fixed finite set moves each vector `f` of
this subspace by at least `ε ‖f‖` (`exists_moved_of_mem`), and the subspace contains the values of
all cocycles for `π` (`cocycle_mem_moving`).

For the first statement the maps of Mazur carry an almost invariant `f` to `L ^ 2`, where there is
an invariant vector near it, and carry this one back. So there is an invariant `w` near `f`. But
`pair w f = 0` gives `‖w‖ ≤ ‖w - f‖`. This argument is due to U. Bader, A. Furman, T. Gelander and
N. Monod (2007). For the second statement, `γ ↦ pair w (a γ)` is a homomorphism to `ℝ`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

/-! ### The pairing -/

section Pairing

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {s : ℝ}

/-- The derivative of `‖w‖ ^ (s + 2) / (s + 2)` in the direction `f`. -/
def pair (w f : Lp H (ENNReal.ofReal (s + 2)) m) : ℝ := ∫ x, ‖w x‖ ^ s * ⟪f x, w x⟫ ∂m

theorem weight_single (u v : H) :
    weight s ((WithLp.toLp 2 fun _ => u : PiLp 2 fun _ : Unit => H), WithLp.toLp 2 fun _ => v) =
      ‖u‖ ^ s * ⟪v, u⟫ := by
  have h1 : ∀ a b : H, ⟪(WithLp.toLp 2 fun _ => a : PiLp 2 fun _ : Unit => H),
      WithLp.toLp 2 fun _ => b⟫ = ⟪a, b⟫ := fun a b => by
    rw [PiLp.inner_apply]
    exact Fintype.sum_unique _
  have h2 : ‖(WithLp.toLp 2 fun _ => u : PiLp 2 fun _ : Unit => H)‖ = ‖u‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h1]
  change ‖(WithLp.toLp 2 fun _ => u : PiLp 2 fun _ : Unit => H)‖ ^ s *
    ⟪(WithLp.toLp 2 fun _ => v : PiLp 2 fun _ : Unit => H), WithLp.toLp 2 fun _ => u⟫ = _
  rw [h1, h2]

variable [Fact (1 ≤ ENNReal.ofReal (s + 2))]

theorem weight_pack_ae (w f : Lp H (ENNReal.ofReal (s + 2)) m) :
    ∀ᵐ x ∂m, weight s (pack (H := H) (K := Unit) m (ENNReal.ofReal (s + 2)) (fun _ : Unit => w, fun _ => f) x) = ‖w x‖ ^ s * ⟪f x, w x⟫ := by
  filter_upwards [pack_ae (K := Unit) (fun _ => w) fun _ => f] with x hx
  rw [hx]
  exact weight_single _ _

theorem pair_eq (w f : Lp H (ENNReal.ofReal (s + 2)) m) :
    pair w f = ∫ x, weight s (pack (H := H) (K := Unit) m (ENNReal.ofReal (s + 2)) (fun _ : Unit => w, fun _ => f) x) ∂m :=
  (integral_congr_ae (weight_pack_ae w f)).symm

theorem integrable_pair (hs : 0 ≤ s) (w f : Lp H (ENNReal.ofReal (s + 2)) m) :
    Integrable (fun x => ‖w x‖ ^ s * ⟪f x, w x⟫) m :=
  ((isGrowth_weight (F := PiLp 2 fun _ : Unit => H) hs).integrable_comp (by linarith)
    (pack (H := H) (K := Unit) m (ENNReal.ofReal (s + 2)) (fun _ : Unit => w, fun _ => f))).congr (weight_pack_ae w f)

theorem continuous_pair (hs : 0 ≤ s) (w : Lp H (ENNReal.ofReal (s + 2)) m) :
    Continuous (pair w) := by
  have h1 : Continuous fun f : Lp H (ENNReal.ofReal (s + 2)) m =>
      ∫ x, weight s (pack (H := H) (K := Unit) m (ENNReal.ofReal (s + 2)) (fun _ : Unit => w, fun _ => f) x) ∂m :=
    ((isGrowth_weight (F := PiLp 2 fun _ : Unit => H) hs).continuous_integral (by linarith)).comp
      ((pack (H := H) (K := Unit) m (ENNReal.ofReal (s + 2))).continuous.comp
        (continuous_const.prodMk (continuous_pi fun _ => continuous_id)))
  exact h1.congr fun f => (pair_eq w f).symm

theorem pair_add (hs : 0 ≤ s) (w f g : Lp H (ENNReal.ofReal (s + 2)) m) :
    pair w (f + g) = pair w f + pair w g := by
  rw [pair, pair, pair, ← integral_add (integrable_pair hs w f) (integrable_pair hs w g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with x hx
  rw [hx, Pi.add_apply, inner_add_left, mul_add]

theorem pair_smul (w f : Lp H (ENNReal.ofReal (s + 2)) m) (c : ℝ) :
    pair w (c • f) = c * pair w f := by
  rw [pair, pair, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  rw [hx, Pi.smul_apply, real_inner_smul_left]
  ring

/-- The function `‖a‖ ^ (s + 2)` is above its tangents. -/
theorem tangent_le (hs : 0 ≤ s) (a v : H) :
    ‖a‖ ^ (s + 2) - (s + 2) * (‖a‖ ^ s * ⟪v, a⟫) ≤ ‖a - v‖ ^ (s + 2) := by
  have hr : 0 < s + 2 := by linarith
  have hA := norm_nonneg a
  have hB := norm_nonneg (a - v)
  have hS : 0 ≤ ‖a‖ ^ s := Real.rpow_nonneg hA s
  have h1 : ‖a‖ ^ s * ‖a‖ ^ 2 = ‖a‖ ^ (s + 2) := by
    rw [Real.rpow_add' hA hr.ne', Real.rpow_two]
  have h2 : ⟪v, a⟫ = ‖a‖ ^ 2 - ⟪a - v, a⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have h3 : ‖a‖ ^ s * ⟪a - v, a⟫ ≤ ‖a‖ ^ (s + 1) * ‖a - v‖ := by
    have h := mul_le_mul_of_nonneg_left (real_inner_le_norm (a - v) a) hS
    rw [Real.rpow_add_one' hA (by positivity : s + 1 ≠ 0)]
    linarith
  have h4 := Real.geom_mean_le_arith_mean2_weighted (w₁ := (s + 1) / (s + 2)) (w₂ := 1 / (s + 2))
    (p₁ := ‖a‖ ^ (s + 2)) (p₂ := ‖a - v‖ ^ (s + 2)) (div_nonneg (by linarith) hr.le)
    (div_nonneg zero_le_one hr.le) (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _) (by
      rw [← add_div]
      have e : s + 1 + 1 = s + 2 := by ring
      rw [e, div_self hr.ne'])
  have k1 : (s + 2) * ((s + 1) / (s + 2)) = s + 1 := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hr.ne', mul_one]
  have k2 : (s + 2) * (1 / (s + 2)) = 1 := mul_one_div_cancel hr.ne'
  rw [← Real.rpow_mul hA, ← Real.rpow_mul hB, k1, k2, Real.rpow_one] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 hr.le
  have h6 : (s + 2) * ((s + 1) / (s + 2) * ‖a‖ ^ (s + 2) + 1 / (s + 2) * ‖a - v‖ ^ (s + 2)) =
      (s + 1) * ‖a‖ ^ (s + 2) + ‖a - v‖ ^ (s + 2) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, k1, k2, one_mul]
  rw [h6] at h5
  have h7 := mul_le_mul_of_nonneg_left h3 hr.le
  rw [h2, mul_sub, h1]
  linarith

/-- If `f` is orthogonal to `w` for the pairing, the distance from `f` to `w` is at least `‖w‖`. -/
theorem norm_le_norm_sub (hs : 0 ≤ s) {w f : Lp H (ENNReal.ofReal (s + 2)) m} (h : pair w f = 0) :
    ‖w‖ ≤ ‖w - f‖ := by
  have hr : 0 < s + 2 := by linarith
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hr).1 ?_
  have i1 := integrable_norm_rpow hr w
  have i2 := (integrable_pair hs w f).const_mul (s + 2)
  have h1 : ∫ x, (‖w x‖ ^ (s + 2) - (s + 2) * (‖w x‖ ^ s * ⟪f x, w x⟫)) ∂m ≤
      ∫ x, ‖(w - f) x‖ ^ (s + 2) ∂m := by
    refine integral_mono_ae (i1.sub i2) (integrable_norm_rpow hr (w - f)) ?_
    filter_upwards [Lp.coeFn_sub w f] with x hx
    change ‖w x‖ ^ (s + 2) - (s + 2) * (‖w x‖ ^ s * ⟪f x, w x⟫) ≤ ‖(w - f) x‖ ^ (s + 2)
    rw [hx]
    exact tangent_le hs (w x) (f x)
  have h2 : ∫ x, ‖w x‖ ^ s * ⟪f x, w x⟫ ∂m = 0 := h
  rw [integral_sub i1 i2, integral_const_mul, h2, mul_zero, sub_zero] at h1
  rw [norm_rpow_eq hr, norm_rpow_eq hr]
  exact h1

end Pairing

/-! ### The subspace -/

section Subspace

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {m : Measure X} [MulAction Γ X]
  [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {s : ℝ} [Fact (1 ≤ ENNReal.ofReal (s + 2))]
  (π : Γ →* (Lp H (ENNReal.ofReal (s + 2)) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m))

theorem pair_map (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (γ : Γ)
    (w f : Lp H (ENNReal.ofReal (s + 2)) m) : pair (π γ w) (π γ f) = pair w f := by
  rw [pair_eq, pair_eq]
  exact integral_weight_smul (K := Unit) s (L := (π γ).toLinearEquiv.toLinearMap) (hπ γ)
    (fun _ => rfl) fun _ => rfl

/-- The functions that are orthogonal to all invariant ones, for the pairing. -/
def moving (hs : 0 ≤ s) : Submodule ℝ (Lp H (ENNReal.ofReal (s + 2)) m) where
  carrier := {f | ∀ w, (∀ γ, π γ w = w) → pair w f = 0}
  add_mem' := fun {f g} hf hg w hw => by rw [pair_add hs, hf w hw, hg w hw, add_zero]
  zero_mem' := fun w _ => by
    have h := pair_smul w (0 : Lp H (ENNReal.ofReal (s + 2)) m) 0
    rwa [zero_smul, zero_mul] at h
  smul_mem' := fun c f hf w hw => by rw [pair_smul, hf w hw, mul_zero]

theorem mem_moving {hs : 0 ≤ s} {f : Lp H (ENNReal.ofReal (s + 2)) m} :
    f ∈ moving π hs ↔ ∀ w, (∀ γ, π γ w = w) → pair w f = 0 := Iff.rfl

theorem isClosed_moving (hs : 0 ≤ s) :
    IsClosed (moving π hs : Set (Lp H (ENNReal.ofReal (s + 2)) m)) := by
  have h : (moving π hs : Set (Lp H (ENNReal.ofReal (s + 2)) m)) =
      ⋂ w : {w // ∀ γ, π γ w = w}, {f | pair w.1 f = 0} := by
    ext f
    rw [Set.mem_iInter]
    exact ⟨fun hf w => (mem_moving π).1 hf w.1 w.2, fun hf => (mem_moving π).2 fun w hw =>
      hf ⟨w, hw⟩⟩
  rw [h]
  exact isClosed_iInter fun w => isClosed_eq (continuous_pair hs w.1) continuous_const

variable (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
include hπ

theorem map_mem_moving {hs : 0 ≤ s} (γ : Γ) {f : Lp H (ENNReal.ofReal (s + 2)) m}
    (hf : f ∈ moving π hs) : π γ f ∈ moving π hs := (mem_moving π).2 fun w hw => by
  have h := pair_map π hπ γ w f
  rw [hw γ] at h
  rw [h]
  exact (mem_moving π).1 hf w hw

/-- The action on the subspace. -/
def onMoving (hs : 0 ≤ s) : Γ →* (moving π hs ≃ₗᵢ[ℝ] moving π hs) where
  toFun γ :=
    { toFun := fun f => ⟨π γ f, map_mem_moving π hπ γ f.2⟩
      map_add' := fun f g => Subtype.ext (map_add (π γ) f.1 g.1)
      map_smul' := fun c f => Subtype.ext (map_smul (π γ) c f.1)
      invFun := fun f => ⟨π γ⁻¹ f, map_mem_moving π hπ γ⁻¹ f.2⟩
      left_inv := fun f => Subtype.ext (inv_apply_apply π γ f.1)
      right_inv := fun f => Subtype.ext (by
        have h := inv_apply_apply π γ⁻¹ f.1
        rw [inv_inv] at h
        exact h)
      norm_map' := fun f => LinearIsometryEquiv.norm_map (π γ) f.1 }
  map_one' := LinearIsometryEquiv.ext fun f => Subtype.ext (DFunLike.congr_fun (map_one π) f.1)
  map_mul' γ δ := LinearIsometryEquiv.ext fun f =>
    Subtype.ext (DFunLike.congr_fun (map_mul π γ δ) f.1)

theorem coe_onMoving {hs : 0 ≤ s} (γ : Γ) (f : moving π hs) :
    (onMoving π hπ hs γ f : Lp H (ENNReal.ofReal (s + 2)) m) = π γ f := rfl

/-- An invariant vector of `L ^ 2` gives one of `L ^ r`. -/
theorem smul_ofTwo_eq (hr : 0 < s + 2) {ζ : Lp H 2 m}
    (hζ : ∀ γ, onTwo π hr hπ γ ζ = ζ) (γ : Γ) : π γ (ofTwo hr ζ) = ofTwo hr ζ := by
  rw [smul_ofTwo π hr hπ, hζ]

end Subspace

/-! ### Property (T) -/

section Kazhdan

universe u v

variable {Γ : Type u} [Group Γ] {X : Type v} [MeasurableSpace X] {m : Measure X} [MulAction Γ X]
  [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {s : ℝ} [Fact (1 ≤ ENNReal.ofReal (s + 2))]
  (π : Γ →* (Lp H (ENNReal.ofReal (s + 2)) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m))
  (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
include hπ

/-- For unit vectors: a vector of the subspace is not almost invariant. -/
theorem exists_moved_of_norm_eq_one (hs : 0 ≤ s) {Q : Finset Γ} {ε : ℝ}
    (hQ : IsKazhdanPair.{u, v} Γ Q ε) : ∃ ε' : ℝ, 0 < ε' ∧
      ∀ f ∈ moving π hs, ‖f‖ = 1 → ∃ q ∈ Q, ε' ≤ ‖π q f - f‖ := by
  have hr : 0 < s + 2 := by linarith
  have hr2 : 2 ≤ s + 2 := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ (s + 2) := ⟨_, rfl⟩
  have hT0 : 0 < T := by
    rw [hT]
    exact Real.rpow_pos_of_pos two_pos _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (1 + (s + 2) / 2) ^ 2 *
      (2 ^ (s + 2) * ((1 : ℝ) ^ (s + 2) + 1 ^ (s + 2)) + 1) := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (2 * T) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hTδ : T * δ = 1 / 2 := by
    rw [hδ, mul_one_div, mul_comm 2 T, ← div_div, div_self hT0.ne']
  have hεδ : 0 < ε * δ := mul_pos hQ.1 hδ0
  refine ⟨(ε * δ) ^ 2 / C, div_pos (pow_pos hεδ 2) hC0, fun f hf hf1 => ?_⟩
  by_contra hcon
  push Not at hcon
  -- an invariant vector near the image of `f` in `L ^ 2`
  obtain ⟨ζ, hζ, hζf⟩ := KazhdanNearInvariantVector.exists_invariant_near hQ (onTwo π hr hπ)
    (toTwo hr f) hδ0 fun q hq => by
      rw [onTwo_toTwo]
      have h1 := norm_toTwo_sub_sq_le hr hr2 (R := 1) (u := π q f) (v := f)
        (by rw [LinearIsometryEquiv.norm_map, hf1]) hf1.le
      rw [← hC] at h1
      have h2 : C * ‖π q f - f‖ < (ε * δ) ^ 2 := by
        have h3 := (lt_div_iff₀ hC0).1 (hcon q hq)
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hεδ.le (h1.trans_lt h2)
  -- the invariant vector near `f`
  have h1 := norm_le_norm_sub hs ((mem_moving π).1 hf (ofTwo hr ζ) (smul_ofTwo_eq π hπ hr hζ))
  have h2 := norm_ofTwo_sub_rpow_le hr hr2 (toTwo hr f) ζ
  rw [ofTwo_toTwo, ← hT] at h2
  have h3 : 1 ≤ 2 * ‖f - ofTwo hr ζ‖ := by
    have h4 := norm_sub_norm_le f (ofTwo hr ζ)
    rw [norm_sub_rev] at h1
    rw [hf1] at h4
    linarith
  have h4 : 1 ≤ T * ‖f - ofTwo hr ζ‖ ^ (s + 2) := by
    have h5 := Real.rpow_le_rpow zero_le_one h3 hr.le
    rwa [Real.one_rpow, Real.mul_rpow two_pos.le (norm_nonneg _), ← hT] at h5
  have h5 : ‖toTwo hr f - ζ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζf.le 2
  have h6 : T * ‖f - ofTwo hr ζ‖ ^ (s + 2) ≤ T * (T * δ ^ 2) :=
    mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h5 hT0.le)) hT0.le
  have h7 : T * (T * δ ^ 2) = 1 / 4 := by
    have e : T * (T * δ ^ 2) = (T * δ) ^ 2 := by ring
    rw [e, hTδ]
    norm_num
  rw [h7] at h6
  linarith

/-- **Property (T) on the subspace.** Some element of a Kazhdan set moves each vector `f` of the
subspace by at least `ε ‖f‖`. -/
theorem exists_moved_of_mem (hs : 0 ≤ s) {Q : Finset Γ} {ε : ℝ} (hQ : IsKazhdanPair.{u, v} Γ Q ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ f : moving π hs, f ≠ 0 → ∃ q ∈ Q,
      ε' * ‖f‖ ≤ ‖onMoving π hπ hs q f - f‖ := by
  obtain ⟨ε', hε', h⟩ := exists_moved_of_norm_eq_one π hπ hs hQ
  refine ⟨ε', hε', fun f hf => ?_⟩
  have h0 : 0 < ‖f‖ := norm_pos_iff.2 hf
  obtain ⟨q, hq, h1⟩ := h (‖f‖⁻¹ • f.1) ((moving π hs).smul_mem _ f.2) (by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ h0.ne')
  refine ⟨q, hq, ?_⟩
  rw [map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ h0] at h1
  exact h1

end Kazhdan

/-! ### Cocycles -/

/-- The values of a cocycle for `π` are in the subspace. -/
theorem cocycle_mem_moving {Γ : Type} [Group Γ] (hT : HasKazhdanPropertyT.{0, 0} Γ) {X : Type*}
    [MeasurableSpace X] {m : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X m] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (s + 2))]
    (π : Γ →* (Lp H (ENNReal.ofReal (s + 2)) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m))
    (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (hs : 0 ≤ s)
    {a : Γ → Lp H (ENNReal.ofReal (s + 2)) m} (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) (γ : Γ) :
    a γ ∈ moving π hs := (mem_moving π).2 fun w hw => by
  obtain ⟨t, ht⟩ := Delorme.exists_fixed_point_of_hasKazhdanPropertyT hT
    (1 : Γ →* (ℝ ≃ₗᵢ[ℝ] ℝ)) (b := fun γ => pair w (a γ)) fun γ δ => by
      have h := pair_map π hπ γ w (a δ)
      rw [hw γ] at h
      change pair w (a (γ * δ)) = pair w (a γ) + pair w (a δ)
      rw [ha, pair_add hs, h, add_comm]
  have h : t + pair w (a γ) = t := ht γ
  linarith

end HyperbolicLatticeCouplings.Lib.Taut.Lr
