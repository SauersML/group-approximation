/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Basic
public import DegreeOneSelfMap.Construction.LevelSet

/-!
# The double of a domain is a smooth closed manifold

The double of a `Domain` is a hypersurface `{Φ = 0}` with corners.  This file gives it a smooth
structure (`Domain.exists_smooth_double`).

The method works for every continuous `Φ : E → ℝ` on a finite-dimensional space with a Lipschitz
field of directions `v` such that `Φ (z + t v(x)) = Φ z + t` for `x` and `z` close to a point `x₀`
with `|Φ x₀| ≤ b` and small `t` (`exists_smooth_structure_of_shift`).

* Let `G` be the convolution of `Φ` with a smooth bump function of small radius.  The equation for
  `Φ` passes to `G` without any error: `G (x + t v(x)) = G x + t` (`exists_smoothing`).
* So `dG` is not zero on `N = {G = 0, |Φ| < η}`, and `N` is a smooth hypersurface.
* The map `x ↦ x - G x • v x` is a homeomorphism from `{Φ = 0}` onto `N`.  It is injective because
  `v` is Lipschitz, and surjective by the fixed point theorem of Banach.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open Topology Set Filter MeasureTheory Module
open scoped Manifold ContDiff Convolution NNReal

/-! ## Smoothing a function with a field of directions -/

section Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local equation holds with one `δ` for all points of a compact set. -/
theorem exists_uniform_shift {Φ : E → ℝ} {v : E → E} {A : Set E} (hA : IsCompact A)
    (hs : ∀ x ∈ A, ∀ᶠ q : E × E × ℝ in 𝓝 (x, x, 0),
      Φ (q.2.1 + q.2.2 • v q.1) = Φ q.2.1 + q.2.2) :
    ∃ δ > 0, ∀ x ∈ A, ∀ (w w' : E) (t : ℝ), ‖w‖ ≤ δ → ‖w'‖ ≤ δ → |t| ≤ δ →
      Φ (x + w + t • v (x + w')) = Φ (x + w) + t := by
  have h : ∀ᶠ p : E × E × ℝ in 𝓝 0, ∀ x ∈ A,
      Φ (x + p.2.1 + p.2.2 • v (x + p.1)) = Φ (x + p.2.1) + p.2.2 := by
    refine hA.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have hc : Continuous fun z : (E × E × ℝ) × E ↦
        (z.2 + z.1.1, z.2 + z.1.2.1, z.1.2.2) := by fun_prop
    exact (hc.tendsto' (0, x) (x, x, 0) (by simp)).eventually (hs x hx)
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨δ, hδ, fun x hx w w' t hw hw' ht ↦ @h (w', w, t) ?_ x hx⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
  exact max_le hw' (max_le hw ht)

variable [FiniteDimensional ℝ E]

/-- A smooth function `G` close to `Φ` that grows along `v` exactly as `Φ` does. -/
theorem exists_smoothing {Φ : E → ℝ} (hΦ : Continuous Φ) {v : E → E} {A : Set E} {δ : ℝ}
    (hδ : 0 < δ)
    (hA : ∀ x ∈ A, ∀ (w : E) (t : ℝ), ‖w‖ ≤ δ → |t| ≤ δ → Φ (x + w + t • v x) = Φ (x + w) + t)
    {M : Set E} (hM : IsCompact M) {η : ℝ} (hη : 0 < η) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ (∀ x ∈ A, ∀ t : ℝ, |t| ≤ δ → G (x + t • v x) = G x + t) ∧
      ∀ x ∈ M, |G x - Φ x| ≤ η := by
  have h : ∀ᶠ u : E in 𝓝 0, ∀ x ∈ M, |Φ (x + u) - Φ x| ≤ η := by
    refine hM.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have hc : Continuous fun z : E × E ↦ |Φ (z.2 + z.1) - Φ z.2| := by fun_prop
    exact (hc.tendsto' (0, x) 0 (by simp)) (Iic_mem_nhds hη)
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  borelize E
  let μ : Measure E := Measure.addHaar
  have hρ : 0 < min r δ := lt_min hr hδ
  let φ : ContDiffBump (0 : E) := ⟨min r δ / 2, min r δ, half_pos hρ, half_lt_self hρ⟩
  have hφ : ∀ u, φ.normed μ u ≠ 0 → ‖u‖ < min r δ := by
    intro u hu
    have h1 : u ∈ Function.support (φ.normed μ) := hu
    rw [φ.support_normed_eq] at h1
    exact mem_ball_zero_iff.1 h1
  have hi : ∀ x, Integrable (fun u ↦ φ.normed μ u • Φ (x - u)) μ := by
    intro x
    have h1 : Continuous fun u ↦ φ.normed μ u • Φ (x - u) :=
      φ.continuous_normed.smul (hΦ.comp (continuous_const.sub continuous_id))
    exact h1.integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.smul_right (f' := fun u ↦ Φ (x - u)))
  refine ⟨fun x ↦ ∫ u, φ.normed μ u • Φ (x - u) ∂μ, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hΦ.locallyIntegrable
  · intro x hx t ht
    have e : ∀ u, φ.normed μ u • Φ (x + t • v x - u) =
        φ.normed μ u • Φ (x - u) + φ.normed μ u • t := by
      intro u
      by_cases hu : φ.normed μ u = 0
      · simp [hu]
      · have h1 : ‖-u‖ ≤ δ := by
          rw [norm_neg]
          exact (hφ u hu).le.trans (min_le_right _ _)
        have h2 := hA x hx (-u) t h1 ht
        rw [show x + t • v x - u = x + -u + t • v x by abel, h2, sub_eq_add_neg x u, smul_add]
    have h3 : ∫ u, φ.normed μ u • Φ (x + t • v x - u) ∂μ =
        ∫ u, (φ.normed μ u • Φ (x - u) + φ.normed μ u • t) ∂μ :=
      integral_congr_ae (Eventually.of_forall e)
    change ∫ u, φ.normed μ u • Φ (x + t • v x - u) ∂μ = (∫ u, φ.normed μ u • Φ (x - u) ∂μ) + t
    rw [h3, integral_add (hi x) (φ.integrable_normed.smul_const t), φ.integral_normed_smul μ t]
  · intro x hx
    have h4 : ∀ y ∈ Metric.ball x φ.rOut, dist (Φ y) (Φ x) ≤ η := by
      intro y hy
      have h5 : y - x ∈ Metric.closedBall (0 : E) r := by
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        exact (Metric.mem_ball.1 hy).le.trans (min_le_left _ _)
      have h6 := h h5 x hx
      rw [add_sub_cancel, ← Real.dist_eq] at h6
      exact h6
    have h7 := ContDiffBump.dist_normed_convolution_le (φ := φ) (μ := μ)
      hΦ.aestronglyMeasurable h4
    rw [Real.dist_eq] at h7
    exact h7

/-- A level set `{Φ = 0}` with a Lipschitz field of directions along which `Φ` grows with speed one,
the direction at a point serving for all points near by, is a smooth manifold. -/
theorem exists_smooth_structure_of_shift {n : ℕ} (hE : finrank ℝ E = n + 1) {Φ : E → ℝ}
    (hΦ : Continuous Φ) {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {b : ℝ} (hb : 0 < b)
    (hA : IsCompact {x | |Φ x| ≤ b})
    (hs : ∀ x, |Φ x| ≤ b → ∀ᶠ q : E × E × ℝ in 𝓝 (x, x, 0),
      Φ (q.2.1 + q.2.2 • v q.1) = Φ q.2.1 + q.2.2) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) {x | Φ x = 0},
      IsManifold (𝓡 n) ∞ {x | Φ x = 0} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨δ, hδ, hshift⟩ := exists_uniform_shift hA hs
  have hδ0 : ‖(0 : E)‖ ≤ δ := by
    rw [norm_zero]
    exact hδ.le
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn hv.continuous.continuousOn
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hvn : ∀ x y, ‖v x - v y‖ ≤ K * ‖x - y‖ := fun x y ↦ by
    simpa only [dist_eq_norm] using hv.dist_le_mul x y
  -- `η` is small against `δ`, `b`, the Lipschitz constant and the length of `v`
  obtain ⟨η, hη, hηδ, hηb, hηK, hηB⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ b ∧ η * K ≤ 1 / 2 ∧
      2 * (η * |B|) ≤ δ := by
    have hB0 : 0 ≤ |B| := abs_nonneg B
    have p1 : (0 : ℝ) < 2 * (K + 1) := by linarith
    have p2 : 0 < 2 * (|B| + 1) := by linarith
    have hm : 0 < min (min δ b) (min (1 / (2 * (K + 1))) (δ / (2 * (|B| + 1)))) :=
      lt_min (lt_min hδ hb) (lt_min (one_div_pos.2 p1) (div_pos hδ p2))
    refine ⟨_, hm, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have h1 := (le_div_iff₀ p1).1 ((min_le_right (min δ b) _).trans
        (min_le_left (1 / (2 * ((K : ℝ) + 1))) (δ / (2 * (|B| + 1)))))
      nlinarith
    · have h1 := (le_div_iff₀ p2).1 ((min_le_right (min δ b) _).trans
        (min_le_right (1 / (2 * ((K : ℝ) + 1))) (δ / (2 * (|B| + 1)))))
      nlinarith
  have hMA : ∀ x, Φ x = 0 → |Φ x| ≤ b := by
    intro x hx
    rw [hx, abs_zero]
    exact hb.le
  have hM : IsCompact {x | Φ x = 0} :=
    hA.of_isClosed_subset (isClosed_eq hΦ continuous_const) hMA
  obtain ⟨G, hG, hGs, hGM⟩ := exists_smoothing (v := v) (A := {x | |Φ x| ≤ b}) hΦ hδ
    (fun x hx w t hw ht ↦ by
      have h := hshift x hx w 0 t hw hδ0 ht
      rwa [add_zero] at h) hM (half_pos hη)
  have hGlt : ∀ x, Φ x = 0 → |G x| < η := by
    intro x hx
    have h := hGM x hx
    rw [hx, sub_zero] at h
    linarith
  have hg1 : ∀ x, Φ x = 0 → G (x + (-G x) • v x) = 0 := by
    intro x hx
    rw [hGs x (hMA x hx) (-G x) (by rw [abs_neg]; exact (hGlt x hx).le.trans hηδ),
      add_neg_cancel]
  have hg2 : ∀ x, Φ x = 0 → Φ (x + (-G x) • v x) = -G x := by
    intro x hx
    have h := hshift x (hMA x hx) 0 0 (-G x) hδ0 hδ0
      (by rw [abs_neg]; exact (hGlt x hx).le.trans hηδ)
    rwa [add_zero, hx, zero_add] at h
  -- the homeomorphism
  let g : {x | Φ x = 0} → {y | G y = 0 ∧ |Φ y| < η} := fun x ↦
    ⟨x + (-G x) • v x, hg1 x x.2, by rw [hg2 x x.2, abs_neg]; exact hGlt x x.2⟩
  have hgc : Continuous g := by
    have h : Continuous fun x : {x | Φ x = 0} ↦ (x : E) + (-G x) • v x :=
      continuous_subtypeVal.add ((hG.continuous.comp continuous_subtypeVal).neg.smul
        (hv.continuous.comp continuous_subtypeVal))
    exact h.subtype_mk _
  have hginj : Function.Injective g := by
    intro x x' h
    have h0 : (x : E) + (-G x) • v x = x' + (-G x') • v x' := congrArg Subtype.val h
    have h1 : G x = G x' := by
      have h2 := congrArg Φ h0
      rw [hg2 x x.2, hg2 x' x'.2] at h2
      exact neg_inj.1 h2
    rw [h1] at h0
    have h2 : (x : E) - x' = (-G x') • (v x' - v x) := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add, h0, add_comm]
    have h3 : |G x'| * K ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (hGlt x' x'.2).le hK0).trans hηK
    have h4 : ‖(x : E) - x'‖ ≤ 1 / 2 * ‖(x : E) - x'‖ := by
      calc ‖(x : E) - x'‖ = |G x'| * ‖v x' - v x‖ := by
            rw [h2, norm_smul, norm_neg, Real.norm_eq_abs]
        _ ≤ |G x'| * (K * ‖(x' : E) - x‖) :=
            mul_le_mul_of_nonneg_left (hvn _ _) (abs_nonneg _)
        _ = |G x'| * K * ‖(x : E) - x'‖ := by rw [norm_sub_rev (x' : E) x, mul_assoc]
        _ ≤ 1 / 2 * ‖(x : E) - x'‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have h5 : ‖(x : E) - x'‖ = 0 := by linarith [norm_nonneg ((x : E) - x')]
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h5))
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, hy1, hy2⟩
    have hyA : |Φ y| ≤ b := hy2.le.trans hηb
    have hyK : |Φ y| * K ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hy2.le hK0).trans hηK
    have hc : ContractingWith (1 / 2) fun x ↦ y - Φ y • v x := by
      refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul fun a a' ↦ ?_⟩
      have e : (y - Φ y • v a) - (y - Φ y • v a') = Φ y • (v a' - v a) := by
        rw [smul_sub]
        abel
      have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      change dist (y - Φ y • v a) (y - Φ y • v a') ≤ _
      rw [dist_eq_norm, dist_eq_norm, e, e2]
      calc ‖Φ y • (v a' - v a)‖ = |Φ y| * ‖v a' - v a‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |Φ y| * (K * ‖a' - a‖) :=
            mul_le_mul_of_nonneg_left (hvn _ _) (abs_nonneg _)
        _ = |Φ y| * K * ‖a - a'‖ := by rw [norm_sub_rev a' a, mul_assoc]
        _ ≤ 1 / 2 * ‖a - a'‖ := mul_le_mul_of_nonneg_right hyK (norm_nonneg _)
    obtain ⟨x, hx⟩ : ∃ x, y - Φ y • v x = x := ⟨_, hc.fixedPoint_isFixedPt⟩
    have hxy : x + Φ y • v x = y := (sub_eq_iff_eq_add.1 hx).symm
    have hn : ‖x - y‖ ≤ δ := by
      have h1 : x - y = -(Φ y • v x) := by
        rw [sub_eq_iff_eq_add, neg_add_eq_sub]
        exact hx.symm
      have h2 : ‖x - y‖ = |Φ y| * ‖v x‖ := by
        rw [h1, norm_neg, norm_smul, Real.norm_eq_abs]
      have h3 : ‖v x‖ ≤ |B| + K * ‖x - y‖ := by
        calc ‖v x‖ = ‖v y + (v x - v y)‖ := by rw [add_sub_cancel]
          _ ≤ ‖v y‖ + ‖v x - v y‖ := norm_add_le _ _
          _ ≤ |B| + K * ‖x - y‖ :=
              add_le_add ((hB y hyA).trans (le_abs_self B)) (hvn x y)
      have h5 : |Φ y| * |B| ≤ η * |B| := mul_le_mul_of_nonneg_right hy2.le (abs_nonneg B)
      have h6 : |Φ y| * ‖v x‖ ≤ |Φ y| * (|B| + K * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      have h7 : |Φ y| * K * ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hyK (norm_nonneg _)
      rw [← h2, mul_add, ← mul_assoc] at h6
      linarith
    have hΦx : Φ x = 0 := by
      have h := hshift y hyA 0 (x - y) (-Φ y) hδ0 hn (by rw [abs_neg]; exact hy2.le.trans hηδ)
      rwa [add_zero, add_sub_cancel, neg_smul, ← sub_eq_add_neg y, hx, add_neg_cancel] at h
    have hGx : G x = -Φ y := by
      have h := hGs x (hMA x hΦx) (Φ y) (hy2.le.trans hηδ)
      rw [hxy, hy1] at h
      linarith
    refine ⟨⟨x, hΦx⟩, Subtype.ext ?_⟩
    change x + (-G x) • v x = y
    rw [hGx, neg_neg]
    exact hxy
  have : CompactSpace {x | Φ x = 0} := isCompact_iff_compactSpace.1 hM
  let e : {x | Φ x = 0} ≃ₜ {y | G y = 0 ∧ |Φ y| < η} :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩) hgc
  -- `N` is a regular level set of `G`
  refine exists_smooth_structure_of_homeomorph hE (N := {y | G y = 0 ∧ |Φ y| < η}) ?_ e
  rintro y ⟨hy1, hy2⟩
  have hyA : |Φ y| ≤ b := hy2.le.trans hηb
  refine ⟨G, hG, fun h0 ↦ ?_, ?_⟩
  · have hline : HasDerivAt (fun t : ℝ ↦ y + t • v y) (v y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v y)).const_add y
    have h1 : HasDerivAt (fun t : ℝ ↦ G (y + t • v y))
        (fderiv ℝ G (y + (0 : ℝ) • v y) (v y)) 0 :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (hG.differentiable (by simp) _).hasFDerivAt hline
    have h2 : HasDerivAt (fun t : ℝ ↦ G (y + t • v y)) 1 0 := by
      have h3 : HasDerivAt (fun t : ℝ ↦ G y + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (G y)
      refine h3.congr_of_eventuallyEq ?_
      have h4 : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const (by rw [abs_zero]; exact hδ)
      filter_upwards [h4] with t ht
      exact hGs y hyA t ht.le
    rw [zero_smul, add_zero, h0] at h1
    simpa using h1.unique h2
  · have h1 : ∀ᶠ z in 𝓝 y, |Φ z| < η :=
      hΦ.abs.continuousAt.eventually_lt continuousAt_const hy2
    filter_upwards [h1] with z hz
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz⟩⟩

end Smoothing

/-! ## The double -/

/-- The direction in the last coordinate of the double: `1` for `t ≥ 1/2` and `-1` for
`t ≤ -1/2`. -/
noncomputable def pushEdge (t : ℝ) : ℝ := max (-1) (min 1 (2 * t))

theorem lipschitzWith_pushEdge : LipschitzWith 2 pushEdge := by
  have h : LipschitzWith 2 fun t : ℝ ↦ 2 * t := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    change dist (2 * a) (2 * b) ≤ _
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    simp
  exact (h.const_min 1).const_max (-1)

theorem pushEdge_of_lt {t : ℝ} (ht : 1 / 2 < t) : pushEdge t = 1 := by
  rw [pushEdge, min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem pushEdge_of_lt_neg {t : ℝ} (ht : 1 / 2 < -t) : pushEdge t = -1 := by
  rw [pushEdge, min_eq_right (by linarith), max_eq_left (by linarith)]

namespace Domain

variable {ι : Type} [Fintype ι]

/-- The function whose zero set is the double. -/
noncomputable def doubleFun (D : Domain ι) (p : (ι → ℝ) × ℝ) : ℝ := max (D.H p.1) (|p.2| - 1)

/-- The field of directions for the double. -/
noncomputable def doubleDir (D : Domain ι) (p : (ι → ℝ) × ℝ) : (ι → ℝ) × ℝ :=
  (D.dir p.1, pushEdge p.2)

theorem continuous_doubleFun (D : Domain ι) : Continuous D.doubleFun :=
  (D.H.continuous.comp continuous_fst).max (continuous_snd.abs.sub continuous_const)

theorem exists_lipschitzWith_doubleDir (D : Domain ι) : ∃ K, LipschitzWith K D.doubleDir := by
  obtain ⟨K, hK⟩ := D.dir_lipschitz
  exact ⟨_, (hK.comp LipschitzWith.prod_fst).prodMk
    (lipschitzWith_pushEdge.comp LipschitzWith.prod_snd)⟩

theorem isCompact_doubleFun (D : Domain ι) : IsCompact {p | |D.doubleFun p| ≤ D.c / 2} := by
  have hc := D.c_pos
  have hc1 := D.c_lt_one
  refine (D.isCompact_le.prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset
    (isClosed_le D.continuous_doubleFun.abs continuous_const) fun p hp ↦ ?_
  have h1 : D.doubleFun p ≤ D.c / 2 := (le_abs_self _).trans hp
  have h2 : D.H p.1 ≤ D.doubleFun p := le_max_left _ _
  have h3 : |p.2| - 1 ≤ D.doubleFun p := le_max_right _ _
  have h4 : D.H p.1 ≤ D.c := by linarith
  have h5 : |p.2| ≤ 2 := by linarith
  exact ⟨h4, abs_le.1 h5⟩

/-- Near a point of `{|Φ| ≤ c / 2}` one direction serves for all points. -/
theorem doubleFun_shift (D : Domain ι) (p : (ι → ℝ) × ℝ) (hp : |D.doubleFun p| ≤ D.c / 2) :
    ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 (p, p, 0),
      D.doubleFun (q.2.1 + q.2.2 • D.doubleDir q.1) = D.doubleFun q.2.1 + q.2.2 := by
  obtain ⟨x, y⟩ := p
  have hc := D.c_pos
  have hc1 := D.c_lt_one
  have hpush : Continuous pushEdge := lipschitzWith_pushEdge.continuous
  have ev : ∀ {f g : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ → ℝ}, Continuous f → Continuous g →
      f ((x, y), (x, y), 0) < g ((x, y), (x, y), 0) → ∀ᶠ q in 𝓝 ((x, y), (x, y), 0), f q < g q :=
    fun hf hg h ↦ hf.continuousAt.eventually_lt hg.continuousAt h
  -- the two terms of the maximum, before and after the push
  have c1 : Continuous fun q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ ↦ D.H q.2.1.1 := by fun_prop
  have c2 : Continuous fun q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ ↦
      D.H (q.2.1.1 + q.2.2 • D.dir q.1.1) := by fun_prop
  have c3 : Continuous fun q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ ↦ |q.2.1.2| - 1 := by fun_prop
  have c4 : Continuous fun q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ ↦
      |q.2.1.2 + q.2.2 * pushEdge q.1.2| - 1 := by fun_prop
  have hX : |D.H x| < D.c → ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((x, y), (x, y), 0),
      D.H (q.2.1.1 + q.2.2 • D.dir q.1.1) = D.H q.2.1.1 + q.2.2 := by
    intro h
    have hq : Continuous fun q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ ↦
        (q.1.1, q.2.1.1, q.2.2) := by fun_prop
    exact (hq.tendsto' ((x, y), (x, y), 0) (x, x, 0) rfl).eventually (D.shift x h)
  have hY : 1 / 2 < |y| → ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((x, y), (x, y), 0),
      |q.2.1.2 + q.2.2 * pushEdge q.1.2| - 1 = |q.2.1.2| - 1 + q.2.2 := by
    intro h
    rcases lt_abs.1 h with h | h
    · have hy : 0 < y := by linarith
      have d1 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((x, y), (x, y), 0), 1 / 2 < q.1.2 :=
        ev continuous_const (by fun_prop) h
      have d2 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((x, y), (x, y), 0), 0 < q.2.1.2 :=
        ev continuous_const (by fun_prop) hy
      have d3 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((x, y), (x, y), 0),
          0 < q.2.1.2 + q.2.2 := ev continuous_const (by fun_prop) (by simpa using hy)
      filter_upwards [d1, d2, d3] with q e1 e2 e3
      rw [pushEdge_of_lt e1, mul_one, abs_of_pos e3, abs_of_pos e2]
      ring
    · have hy : y < 0 := by linarith
      have d1 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((x, y), (x, y), 0), 1 / 2 < -q.1.2 :=
        ev continuous_const (by fun_prop) h
      have d2 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((x, y), (x, y), 0), q.2.1.2 < 0 :=
        ev (by fun_prop) continuous_const hy
      have d3 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((x, y), (x, y), 0),
          q.2.1.2 - q.2.2 < 0 := ev (by fun_prop) continuous_const (by simpa using hy)
      filter_upwards [d1, d2, d3] with q e1 e2 e3
      rw [pushEdge_of_lt_neg e1, mul_neg_one, ← sub_eq_add_neg, abs_of_neg e3, abs_of_neg e2]
      ring
  change ∀ᶠ q : ((ι → ℝ) × ℝ) × ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((x, y), (x, y), 0),
    max (D.H (q.2.1.1 + q.2.2 • D.dir q.1.1)) (|q.2.1.2 + q.2.2 * pushEdge q.1.2| - 1) =
      max (D.H q.2.1.1) (|q.2.1.2| - 1) + q.2.2
  have hp' : |max (D.H x) (|y| - 1)| ≤ D.c / 2 := hp
  rcases lt_trichotomy (D.H x) (|y| - 1) with h | h | h
  · rw [max_eq_right h.le] at hp'
    have hy : 1 / 2 < |y| := by linarith [(abs_le.1 hp').1]
    filter_upwards [hY hy, ev c1 c3 h, ev c2 c4 (by simpa using h)] with q e1 e2 e3
    rw [max_eq_right e3.le, max_eq_right e2.le, e1]
  · rw [max_eq_right h.le] at hp'
    have hy : 1 / 2 < |y| := by linarith [(abs_le.1 hp').1]
    have hx : |D.H x| < D.c := by
      rw [h]
      linarith
    filter_upwards [hX hx, hY hy] with q e1 e2
    rw [e1, e2, max_add_add_right]
  · rw [max_eq_left h.le] at hp'
    have hx : |D.H x| < D.c := by linarith
    filter_upwards [hX hx, ev c3 c1 h, ev c4 c2 (by simpa using h)] with q e1 e2 e3
    rw [max_eq_left e3.le, max_eq_left e2.le, e1]

/-- **The double of a domain is a smooth manifold**, of dimension the number of coordinates of the
domain. -/
theorem exists_smooth_double (D : Domain ι) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card ι))) D.double,
      IsManifold (𝓡 (Fintype.card ι)) ∞ D.double := by
  obtain ⟨K, hK⟩ := D.exists_lipschitzWith_doubleDir
  have hE : finrank ℝ ((ι → ℝ) × ℝ) = Fintype.card ι + 1 := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, finrank_self]
  exact exists_smooth_structure_of_shift hE D.continuous_doubleFun hK (half_pos D.c_pos)
    D.isCompact_doubleFun D.doubleFun_shift

end Domain

end DegreeOneSelfMap.Construction
