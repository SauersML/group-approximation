/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Minors.Frames
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Trace

set_option autoImplicit false

/-!
# The minors of the derivative of a barycentre map

Let `H` be positive with trace at most 1 and norm less than 1, `κ = 1 - ‖H‖`, and `K ≥ I - H`. If `K D = B`
and `⟨B v, w⟩ ^ 2 ≤ c ^ 2 |v| ^ 2 ⟨H w, w⟩`, then

  `minorNorm k D ≤ c ^ k * 2 ^ (k - 1) * κ ^ ((k - 3) / 2)`     for `k ≥ 1`.

So the minors of order at least 3 are bounded without any condition on `κ`. The reason: both `B` and
`K⁻¹` have one bad direction only. Off the top eigenvector of `H` the form of `H` is at most `κ` and
at most `1/2`, because the trace is at most 1. So `|B v| ≤ c κ ^ (1/2) |v|` on a hyperplane, and
`|K⁻¹ y| ≤ 2 |y|` on another one, while `|B v| ≤ c |v|` and `|K⁻¹ y| ≤ κ⁻¹ |y|` everywhere.

For `k ≥ 3` a bound of this kind is due to G. Besson, G. Courtois and S. Gallot, *Lemme de Schwarz
réel et applications géométriques*, Acta Math. 183 (1999), 145-169.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private theorem inner_self_le_norm (H : E →L[ℝ] E) (x : E) : ⟪H x, x⟫ ≤ ‖H‖ * ‖x‖ ^ 2 := by
  calc ⟪H x, x⟫ ≤ ‖H x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ ‖H‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (H.le_opNorm x) (norm_nonneg x)
    _ = ‖H‖ * ‖x‖ ^ 2 := by ring

private theorem inner_unit (H : E →L[ℝ] E) (x : E) :
    ⟪H (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫ = ⟪H x, x⟫ / ‖x‖ ^ 2 := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, div_eq_inv_mul, ← inv_pow]
  ring

private theorem norm_unit {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- The norm of a positive map is attained by its quadratic form. -/
theorem exists_inner_eq_norm [FiniteDimensional ℝ E] [Nontrivial E] {H : E →L[ℝ] E}
    (hH : H.IsPositive) : ∃ u, ‖u‖ = 1 ∧ ⟪H u, u⟫ = ‖H‖ := by
  have hf : Continuous fun x => ⟪H x, x⟫ := H.continuous.inner continuous_id
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hf.continuousOn
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  refine ⟨u, hu1, le_antisymm ?_ ?_⟩
  · exact (inner_self_le_norm H u).trans_eq (by rw [hu1, one_pow, mul_one])
  · rw [H.norm_eq_iSup_rayleighQuotient hH.isSymmetric]
    refine ciSup_le fun x => ?_
    have e : H.rayleighQuotient x = ⟪H x, x⟫ / ‖x‖ ^ 2 := rfl
    rw [e, abs_of_nonneg (div_nonneg (hH.inner_nonneg_left x) (sq_nonneg _))]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [map_zero, inner_zero_left, zero_div]
      exact hH.inner_nonneg_left u
    · rw [← inner_unit]
      exact isMaxOn_iff.1 hmax _ (mem_sphere_zero_iff_norm.2 (norm_unit hx))

/-- Two orthogonal directions together take at most the trace. -/
theorem inner_add_inner_le_trace [FiniteDimensional ℝ E] {H : E →L[ℝ] E} (hH : H.IsPositive)
    {u x : E} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (hux : ⟪u, x⟫ = 0) :
    ⟪H u, u⟫ + ⟪H x, x⟫ ≤ LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) := by
  classical
  have hne : u ≠ x := by
    rintro rfl
    rw [real_inner_self_eq_norm_sq, hu] at hux
    norm_num at hux
  have hxu : ⟪x, u⟫ = 0 := by rw [real_inner_comm, hux]
  have ho : Orthonormal ℝ ((↑) : ({u, x} : Set E) → E) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl⟩
      · exact hu
      · exact hx
    · rintro ⟨y, rfl | rfl⟩ ⟨z, rfl | rfl⟩ h
      · exact (h rfl).elim
      · exact hux
      · exact hxu
      · exact (h rfl).elim
  obtain ⟨s, b, hs, hb⟩ := ho.exists_orthonormalBasis_extension
  have hsub : ({u, x} : Finset E) ⊆ s := by
    intro y hy
    refine Finset.mem_coe.1 (hs ?_)
    simpa using hy
  have ht : LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) = ∑ i ∈ s, ⟪H i, i⟫ := by
    rw [LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb]
    exact real_inner_comm _ _
  have hp : ∑ i ∈ ({u, x} : Finset E), ⟪H i, i⟫ = ⟪H u, u⟫ + ⟪H x, x⟫ := Finset.sum_pair hne
  rw [ht, ← hp]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hH.inner_nonneg_left i

/-- Off the top direction `u` of `H` the form of `H` is at most `κ = 1 - ‖H‖`, and at most `1/2`. -/
theorem BarycentrePair.exists_direction [FiniteDimensional ℝ E] {H K : E →L[ℝ] E}
    (h : BarycentrePair H K) : ∃ u : E, ∀ x, ⟪x, u⟫ = 0 →
      ⟪H x, x⟫ ≤ (1 - ‖H‖) * ‖x‖ ^ 2 ∧ 2 * ⟪H x, x⟫ ≤ ‖x‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, fun x _ => by simp [Subsingleton.elim x 0]⟩
  obtain ⟨u, hu, hHu⟩ := exists_inner_eq_norm h.pos
  refine ⟨u, fun x hx => ?_⟩
  have h1 : ⟪H x, x⟫ ≤ (1 - ‖H‖) * ‖x‖ ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have h2 := inner_add_inner_le_trace h.pos hu (norm_unit hx0)
        (by rw [real_inner_smul_right, real_inner_comm, hx, mul_zero])
      rw [hHu, inner_unit] at h2
      have h3 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0) 2
      rw [← div_le_iff₀ h3]
      linarith [h.trace_le]
  have h2 := inner_self_le_norm H x
  exact ⟨h1, by linarith⟩

/-- `K x` is not small. -/
theorem BarycentrePair.norm_le {H K : E →L[ℝ] E} (h : BarycentrePair H K) (x : E) :
    ‖x‖ ≤ (1 - ‖H‖)⁻¹ * ‖K x‖ := by
  have hκ : 0 < 1 - ‖H‖ := sub_pos.2 h.lt_one
  rw [← div_eq_inv_mul, le_div_iff₀ hκ]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have h1 := h.le x
    have h2 := inner_self_le_norm H x
    have h3 := real_inner_le_norm (K x) x
    have h4 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine le_of_mul_le_mul_right ?_ h4
    nlinarith

/-- Off the top direction of `H`, `|x| ≤ 2 |K x|`. -/
theorem BarycentrePair.norm_le_two {H K : E →L[ℝ] E} (h : BarycentrePair H K) {x : E}
    (hx : 2 * ⟪H x, x⟫ ≤ ‖x‖ ^ 2) : ‖x‖ ≤ 2 * ‖K x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have h1 := h.le x
    have h3 := real_inner_le_norm (K x) x
    have h4 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine le_of_mul_le_mul_right ?_ h4
    nlinarith

theorem BarycentrePair.isInvertible [FiniteDimensional ℝ E] {H K : E →L[ℝ] E}
    (h : BarycentrePair H K) : K.IsInvertible := by
  have hi : Function.Injective (K : E →ₗ[ℝ] E) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : K x = 0 := hx
    have h1 := h.norm_le x
    rw [hx', norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  exact ⟨(LinearEquiv.ofInjectiveEndo (K : E →ₗ[ℝ] E) hi).toContinuousLinearEquiv, by
    ext x
    rfl⟩

/-- The minors of `K⁻¹`. -/
theorem BarycentrePair.minorNorm_inverse_le [FiniteDimensional ℝ E] {H K : E →L[ℝ] E}
    (h : BarycentrePair H K) (k : ℕ) :
    minorNorm (k + 1) K.inverse ≤ (1 - ‖H‖)⁻¹ * 2 ^ k := by
  have hκ : 0 < 1 - ‖H‖ := sub_pos.2 h.lt_one
  have hK := h.isInvertible
  obtain ⟨u, hu⟩ := h.exists_direction
  refine minorNorm_succ_le_of_ker ((innerSL ℝ u ∘L K.inverse : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)
    (inv_nonneg.2 hκ.le) zero_le_two (fun y => ?_) fun y hy => ?_
  · have h1 := h.norm_le (K.inverse y)
    rwa [hK.self_apply_inverse] at h1
  · have hy' : ⟪u, K.inverse y⟫ = 0 := hy
    have h1 := h.norm_le_two (hu (K.inverse y) (by rw [real_inner_comm, hy'])).2
    rwa [hK.self_apply_inverse] at h1

omit [InnerProductSpace ℝ E₁] in
/-- From a bound for the square of `|w| ^ 2` to a bound for `|w|`. -/
private theorem norm_le_of_sq {w : E} {v : E₁} {s : ℝ} (hs : 0 ≤ s)
    (h : ⟪w, w⟫ ^ 2 ≤ (s * ‖v‖) ^ 2 * ‖w‖ ^ 2) : ‖w‖ ≤ s * ‖v‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [norm_zero]
    exact mul_nonneg hs (norm_nonneg v)
  · have h1 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
    rw [real_inner_self_eq_norm_sq, sq (‖w‖ ^ 2)] at h
    exact le_of_sq_le_sq (le_of_mul_le_mul_right h h1) (mul_nonneg hs (norm_nonneg v))

/-- The minors of `B`. -/
theorem BarycentrePair.minorNorm_right_le [FiniteDimensional ℝ E] {H K : E →L[ℝ] E}
    (h : BarycentrePair H K) {B : E₁ →L[ℝ] E} {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ v w, ⟪B v, w⟫ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 * ⟪H w, w⟫) (k : ℕ) :
    minorNorm (k + 1) B ≤ c * (c * √(1 - ‖H‖)) ^ k := by
  have hκ : 0 < 1 - ‖H‖ := sub_pos.2 h.lt_one
  obtain ⟨u, hu⟩ := h.exists_direction
  refine minorNorm_succ_le_of_ker ((innerSL ℝ u ∘L B : E₁ →L[ℝ] ℝ) : E₁ →ₗ[ℝ] ℝ)
    hc (mul_nonneg hc (Real.sqrt_nonneg _)) (fun v => ?_) fun v hv => ?_
  · refine norm_le_of_sq hc ((hB v (B v)).trans ?_)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (inner_self_le_norm H (B v)).trans (mul_le_of_le_one_left (sq_nonneg _) h.lt_one.le)
  · have hv' : ⟪u, B v⟫ = 0 := hv
    refine norm_le_of_sq (mul_nonneg hc (Real.sqrt_nonneg _)) ((hB v (B v)).trans ?_)
    have h1 := (hu (B v) (by rw [real_inner_comm, hv'])).1
    calc c ^ 2 * ‖v‖ ^ 2 * ⟪H (B v), B v⟫
        ≤ c ^ 2 * ‖v‖ ^ 2 * ((1 - ‖H‖) * ‖B v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (c * √(1 - ‖H‖) * ‖v‖) ^ 2 * ‖B v‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le]
          ring

private theorem inv_mul_sqrt_pow {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    κ⁻¹ * √κ ^ k = κ ^ ((((k + 1 : ℕ) : ℝ) - 3) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le, ← Real.rpow_neg_one κ,
    ← Real.rpow_add hκ]
  congr 1
  push_cast
  ring

variable (E E₁ E₂)

theorem lemmaTwoForDerivatives [FiniteDimensional ℝ E] : LemmaTwoForDerivatives E E₁ := by
  intro H K B D c h hc hB hD k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hκ : 0 < 1 - ‖H‖ := sub_pos.2 h.lt_one
  have hD' : D = K.inverse ∘L B := by
    rw [← hD, ← ContinuousLinearMap.comp_assoc, h.isInvertible.inverse_comp_self,
      ContinuousLinearMap.id_comp]
  rw [hD', Nat.add_sub_cancel, ← inv_mul_sqrt_pow hκ]
  calc minorNorm (m + 1) (K.inverse ∘L B)
      ≤ minorNorm (m + 1) K.inverse * minorNorm (m + 1) B := minorNorm_comp_le _ _ _
    _ ≤ ((1 - ‖H‖)⁻¹ * 2 ^ m) * (c * (c * √(1 - ‖H‖)) ^ m) :=
        mul_le_mul (h.minorNorm_inverse_le m) (h.minorNorm_right_le hc hB m)
          (minorNorm_nonneg _ _) (mul_nonneg (inv_nonneg.2 hκ.le) (pow_nonneg zero_le_two m))
    _ = c ^ (m + 1) * (2 ^ m * ((1 - ‖H‖)⁻¹ * √(1 - ‖H‖) ^ m)) := by
        rw [mul_pow]
        ring

theorem lemmaTwo [FiniteDimensional ℝ E] : LemmaTwo E := by
  intro H K R h hR hRH
  refine ⟨h.isInvertible, fun k hk => ?_⟩
  have hB : ∀ v w, ⟪R v, w⟫ ^ 2 ≤ (1 : ℝ) ^ 2 * ‖v‖ ^ 2 * ⟪H w, w⟫ := by
    intro v w
    have h1 : ⟪R v, w⟫ = ⟪v, R w⟫ := hR.isSymmetric v w
    have h2 : ⟪H w, w⟫ = ‖R w‖ ^ 2 := by
      rw [← hRH, ← real_inner_self_eq_norm_sq]
      exact hR.isSymmetric (R w) w
    rw [h1, h2, one_pow, one_mul, ← mul_pow]
    exact sq_le_sq.2 (by
      rw [abs_mul, abs_norm, abs_norm]
      exact abs_real_inner_le_norm v (R w))
  have h3 := lemmaTwoForDerivatives E E H K R (K.inverse ∘L R) 1 h zero_le_one hB
    (by rw [← ContinuousLinearMap.comp_assoc, h.isInvertible.self_comp_inverse,
      ContinuousLinearMap.id_comp]) k hk
  rwa [one_pow, one_mul] at h3

/-- The minors of the graph of `A`. -/
theorem minorNorm_graph_le (k : ℕ) (A : E₁ →L[ℝ] E₂) :
    ∃ G : E₁ →L[ℝ] WithLp 2 (E₁ × E₂), (∀ x, (G x).fst = x ∧ (G x).snd = A x) ∧
      minorNorm k G ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * minorNorm j A := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm
  let I₁ : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (e : E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)) ∘L ContinuousLinearMap.inl ℝ E₁ E₂
  let I₂ : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (e : E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)) ∘L ContinuousLinearMap.inr ℝ E₁ E₂
  have h1 : ‖I₁‖ ≤ 1 := I₁.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact (WithLp.norm_toLp_fst 2 E₁ E₂ x).le
  have h2 : ‖I₂‖ ≤ 1 := I₂.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact (WithLp.norm_toLp_snd 2 E₁ E₂ x).le
  have p1 : ∀ j, minorNorm j I₁ ≤ 1 := fun j =>
    (minorNorm_le_pow j I₁).trans (pow_le_one₀ (norm_nonneg _) h1)
  have p2 : ∀ j, minorNorm j I₂ ≤ 1 := fun j =>
    (minorNorm_le_pow j I₂).trans (pow_le_one₀ (norm_nonneg _) h2)
  refine ⟨I₂ ∘L A + I₁, fun x => ⟨?_, ?_⟩, ?_⟩
  · change (0 : E₁) + x = x
    exact zero_add x
  · change A x + (0 : E₂) = A x
    exact add_zero _
  · refine (minorNorm_add_le k (I₂ ∘L A) I₁).trans (Finset.sum_le_sum fun j _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc minorNorm j (I₂ ∘L A) * minorNorm (k - j) I₁
        ≤ minorNorm j (I₂ ∘L A) * 1 :=
          mul_le_mul_of_nonneg_left (p1 _) (minorNorm_nonneg _ _)
      _ ≤ minorNorm j I₂ * minorNorm j A := by
          rw [mul_one]
          exact minorNorm_comp_le j I₂ A
      _ ≤ minorNorm j A := mul_le_of_le_one_left (minorNorm_nonneg _ _) (p2 j)

theorem deformationBound [FiniteDimensional ℝ E] : DeformationBound E E₁ E₂ := by
  intro H K B₁ D B₂ A c h hc hB₁ hB₂ hD k hk
  have hκ : 0 < 1 - ‖H‖ := sub_pos.2 h.lt_one
  obtain ⟨G, hG, hGk⟩ := minorNorm_graph_le E₁ E₂ k A
  let B : WithLp 2 (E₁ × E₂) →L[ℝ] E :=
    B₁ ∘L WithLp.fstL 2 ℝ E₁ E₂ + B₂ ∘L WithLp.sndL 2 ℝ E₁ E₂
  have hBv : ∀ v, B v = B₁ v.fst + B₂ v.snd := fun v => rfl
  have hB : ∀ v w, ⟪B v, w⟫ ^ 2 ≤ (2 * c) ^ 2 * ‖v‖ ^ 2 * ⟪H w, w⟫ := by
    intro v w
    have h1 := hB₁ v.fst w
    have h2 := hB₂ v.snd w
    have h3 : 0 ≤ c ^ 2 * (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2) * ⟪H w, w⟫ :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (h.pos.inner_nonneg_left w)
    rw [hBv, inner_add_left, WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg (⟪B₁ v.fst, w⟫ - ⟪B₂ v.snd, w⟫)]
  have hKD : D = (K.inverse ∘L B) ∘L G := by
    have h1 : B ∘L G = B₁ + B₂ ∘L A := by
      ext x
      change B (G x) = B₁ x + B₂ (A x)
      rw [hBv, (hG x).1, (hG x).2]
    rw [ContinuousLinearMap.comp_assoc, h1, ← hD, ← ContinuousLinearMap.comp_assoc,
      h.isInvertible.inverse_comp_self, ContinuousLinearMap.id_comp]
  have hL := lemmaTwoForDerivatives E (WithLp 2 (E₁ × E₂)) H K B (K.inverse ∘L B) (2 * c) h
    (mul_nonneg zero_le_two hc) hB
    (by rw [← ContinuousLinearMap.comp_assoc, h.isInvertible.self_comp_inverse,
      ContinuousLinearMap.id_comp]) k (by omega)
  have hp : (1 - ‖H‖) ^ (((k : ℝ) - 3) / 2) ≤ 1 := by
    refine Real.rpow_le_one hκ.le (sub_le_self _ (norm_nonneg _)) ?_
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hc' : 0 ≤ (2 * c) ^ k := pow_nonneg (mul_nonneg zero_le_two hc) k
  have h2k : (0 : ℝ) ≤ 2 ^ (k - 1) := pow_nonneg zero_le_two _
  have hL' : minorNorm k (K.inverse ∘L B) ≤ (2 * c) ^ k * 2 ^ (k - 1) := by
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ hc')
    exact mul_le_of_le_one_right h2k hp
  rw [hKD]
  calc minorNorm k ((K.inverse ∘L B) ∘L G)
      ≤ minorNorm k (K.inverse ∘L B) * minorNorm k G := minorNorm_comp_le _ _ _
    _ ≤ (2 * c) ^ k * 2 ^ (k - 1) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * minorNorm j A :=
        mul_le_mul hL' hGk (minorNorm_nonneg _ _) (mul_nonneg hc' h2k)

end QuaternionicCayleyMERigidity.Lib.Taut
