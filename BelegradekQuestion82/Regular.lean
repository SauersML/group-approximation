/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The left regular representation

`leftReg 𝕜 G` is the action of `G` on `ℓ²(G)` by `(k • v)(y) = v (k⁻¹ y)`, as a homomorphism to the
group of linear isometries. Its matrix coefficients tend to zero (`tendsto_inner_leftReg`).
-/

@[expose] public section

set_option autoImplicit false

namespace BelegradekQuestion82

open Filter Topology

/-- The Hilbert space `ℓ²(G)`. -/
abbrev L2 (𝕜 G : Type*) [RCLike 𝕜] : Type _ :=
  lp (fun _ : G => 𝕜) 2

variable (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G]

theorem two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

theorem memℓp_translate (k : G) (v : L2 𝕜 G) : Memℓp (fun y : G => v (k⁻¹ * y)) 2 := by
  refine (memℓp_gen_iff two_toReal_pos).2 ?_
  exact ((Equiv.mulLeft k⁻¹).summable_iff (f := fun y => ‖v y‖ ^ (2 : ENNReal).toReal)).2
    ((lp.memℓp v).summable two_toReal_pos)

/-- Left translation by `k`, as a linear map. -/
def translate (k : G) : L2 𝕜 G →ₗ[𝕜] L2 𝕜 G where
  toFun v := ⟨fun y => v (k⁻¹ * y), memℓp_translate 𝕜 k v⟩
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)

theorem translate_apply (k : G) (v : L2 𝕜 G) (y : G) : translate 𝕜 k v y = v (k⁻¹ * y) := rfl

theorem norm_translate (k : G) (v : L2 𝕜 G) : ‖translate 𝕜 k v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
  exact congrArg (· ^ (1 / (2 : ENNReal).toReal))
    ((Equiv.mulLeft k⁻¹).tsum_eq fun y => ‖v y‖ ^ (2 : ENNReal).toReal)

theorem translate_mul (k l : G) (v : L2 𝕜 G) :
    translate 𝕜 (k * l) v = translate 𝕜 k (translate 𝕜 l v) :=
  lp.ext (funext fun y => by
    rw [translate_apply, translate_apply, translate_apply, mul_inv_rev, mul_assoc])

theorem translate_one (v : L2 𝕜 G) : translate 𝕜 (1 : G) v = v :=
  lp.ext (funext fun y => by rw [translate_apply, inv_one, one_mul])

variable (G) in
/-- The left regular representation. -/
noncomputable def leftReg : G →* (L2 𝕜 G ≃ₗᵢ[𝕜] L2 𝕜 G) where
  toFun k :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (translate 𝕜 k) (translate 𝕜 k⁻¹)
        (LinearMap.ext fun v => by
          rw [LinearMap.comp_apply, ← translate_mul, mul_inv_cancel, translate_one]
          rfl)
        (LinearMap.ext fun v => by
          rw [LinearMap.comp_apply, ← translate_mul, inv_mul_cancel, translate_one]
          rfl)
      norm_map' := norm_translate 𝕜 k }
  map_one' := LinearIsometryEquiv.ext fun v => translate_one 𝕜 v
  map_mul' k l := LinearIsometryEquiv.ext fun v => translate_mul 𝕜 k l v

theorem leftReg_apply (k : G) (v : L2 𝕜 G) (y : G) : leftReg 𝕜 G k v y = v (k⁻¹ * y) := rfl

theorem leftReg_single [DecidableEq G] (k g : G) (a : 𝕜) :
    leftReg 𝕜 G k (lp.single 2 g a) = lp.single 2 (k * g) a := by
  refine lp.ext (funext fun y => ?_)
  rw [leftReg_apply]
  by_cases h : y = k * g
  · rw [h, inv_mul_cancel_left, lp.single_apply_self, lp.single_apply_self]
  · have h' : k⁻¹ * y ≠ g := fun e => h (by rw [← e, mul_inv_cancel_left])
    exact (lp.single_apply_ne (E := fun _ : G => 𝕜) 2 g a h').trans
      (lp.single_apply_ne (E := fun _ : G => 𝕜) 2 (k * g) a h).symm

omit [Group G] in
theorem tendsto_apply (v : L2 𝕜 G) : Tendsto (fun g : G => v g) cofinite (𝓝 0) := by
  have h1 : Summable fun g : G => ‖v g‖ ^ (2 : ℕ) := by
    have h2 := (lp.memℓp v).summable two_toReal_pos
    refine h2.congr fun g => ?_
    norm_cast
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h1.tendsto_cofinite_zero
  rw [Real.sqrt_zero] at h3
  exact tendsto_zero_iff_norm_tendsto_zero.2
    (h3.congr fun g => Real.sqrt_sq (norm_nonneg (v g)))

/-- The matrix coefficients of the left regular representation tend to zero. -/
theorem tendsto_inner_leftReg {k : ℕ → G} (hk : Function.Injective k) (u v : L2 𝕜 G) :
    Tendsto (fun n => inner 𝕜 u (leftReg 𝕜 G (k n) v)) atTop (𝓝 0) := by
  classical
  have h1 : ∀ (y : G) (a : 𝕜), Tendsto
      (fun n => inner 𝕜 (lp.single 2 y a : L2 𝕜 G) (leftReg 𝕜 G (k n) v)) atTop (𝓝 0) := by
    intro y a
    have h2 : Function.Injective fun n => (k n)⁻¹ * y := fun n m e =>
      hk (inv_injective (mul_right_cancel e))
    have h3 := (tendsto_apply 𝕜 v).comp h2.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h3
    have h4 : Tendsto (fun n => inner 𝕜 a (v ((k n)⁻¹ * y))) atTop (𝓝 (inner 𝕜 a (0 : 𝕜))) :=
      (tendsto_const_nhds (x := a)).inner h3
    rw [inner_zero_right] at h4
    exact h4.congr fun n => (lp.inner_single_left y a (leftReg 𝕜 G (k n) v)).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsum : Tendsto (fun s : Finset G => ∑ y ∈ s, (lp.single 2 y (u y) : L2 𝕜 G)) atTop (𝓝 u) :=
    lp.hasSum_single ENNReal.ofNat_ne_top u
  have hv : 0 < ‖v‖ + 1 := by positivity
  have hδ : 0 < ε / 2 / (‖v‖ + 1) := by positivity
  obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.1 hsum) _ hδ).exists
  rw [dist_comm, dist_eq_norm] at hs
  have h2 : Tendsto (fun n => inner 𝕜 (∑ y ∈ s, (lp.single 2 y (u y) : L2 𝕜 G))
      (leftReg 𝕜 G (k n) v)) atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum s fun y _ => h1 y (u y)
    rw [Finset.sum_const_zero] at h3
    exact h3.congr fun n => (sum_inner s _ _).symm
  filter_upwards [(Metric.tendsto_nhds.1 h2) _ (half_pos hε)] with n hn
  rw [dist_zero_right] at hn ⊢
  have h3 : inner 𝕜 u (leftReg 𝕜 G (k n) v) =
      inner 𝕜 (∑ y ∈ s, (lp.single 2 y (u y) : L2 𝕜 G)) (leftReg 𝕜 G (k n) v) +
        inner 𝕜 (u - ∑ y ∈ s, (lp.single 2 y (u y) : L2 𝕜 G)) (leftReg 𝕜 G (k n) v) := by
    rw [← inner_add_left, add_sub_cancel]
  have h4 := norm_inner_le_norm (𝕜 := 𝕜)
    (u - ∑ y ∈ s, (lp.single 2 y (u y) : L2 𝕜 G)) (leftReg 𝕜 G (k n) v)
  rw [LinearIsometryEquiv.norm_map] at h4
  have h5 : ‖u - ∑ y ∈ s, (lp.single 2 y (u y) : L2 𝕜 G)‖ * ‖v‖ ≤ ε / 2 := by
    have h6 := (lt_div_iff₀ hv).1 hs
    have h7 := norm_nonneg (u - ∑ y ∈ s, (lp.single 2 y (u y) : L2 𝕜 G))
    rw [mul_add, mul_one] at h6
    linarith
  rw [h3]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

end BelegradekQuestion82
