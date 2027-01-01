/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Stokes.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Stokes' formula with a cut-off function for locally Lipschitz maps

`weakStokes`: for `Q` locally Lipschitz, a continuously differentiable field `ξ` and a cut-off
function `χ`, `∫ χ det(DQ) (div ξ)(Q) = - ∫ dχ (adj(DQ) ξ(Q))`.

*The reason.* Change `Q` to `Q + ψ w`, where `ψ` is a Lipschitz function with compact support and
`w` a vector. The determinant changes by `dψ (adj(DQ) w)`, and its integral does not change
(`jacobianIntegralEq`). So `∫ dψ (adj(DQ) w) = 0`: the columns of the adjugate have divergence `0`
in the weak sense. Take `ψ = χ ξ_j(Q)` and `w` the `j`-th basis vector, and add over `j`: the
product rule and `DQ ∘ adj(DQ) = det(DQ)` give the formula. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function
open scoped NNReal ENNReal MeasureTheory Topology ContDiff Manifold

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Stokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Preparations -/

/-- The product of two bounded Lipschitz functions is Lipschitz. -/
theorem exists_lipschitzWith_mul {X : Type*} [PseudoMetricSpace X] {a b : X → ℝ} {A B : ℝ≥0}
    {M N : ℝ} (ha : LipschitzWith A a) (hb : LipschitzWith B b) (hM : ∀ x, |a x| ≤ M)
    (hN : ∀ x, |b x| ≤ N) :
    ∃ C, LipschitzWith C fun x ↦ a x * b x := by
  refine ⟨Real.toNNReal (M * B + N * A), LipschitzWith.of_dist_le' fun x y ↦ ?_⟩
  have h1 : a x * b x - a y * b y = a x * (b x - b y) + b y * (a x - a y) := by ring
  have h2 : |b x - b y| ≤ B * dist x y := by
    rw [← Real.dist_eq]
    exact hb.dist_le_mul x y
  have h3 : |a x - a y| ≤ A * dist x y := by
    rw [← Real.dist_eq]
    exact ha.dist_le_mul x y
  rw [Real.dist_eq, h1]
  calc |a x * (b x - b y) + b y * (a x - a y)|
      ≤ |a x * (b x - b y)| + |b y * (a x - a y)| := abs_add_le _ _
    _ = |a x| * |b x - b y| + |b y| * |a x - a y| := by rw [abs_mul, abs_mul]
    _ ≤ M * (B * dist x y) + N * (A * dist x y) :=
        add_le_add
          (mul_le_mul (hM x) h2 (abs_nonneg _) ((abs_nonneg _).trans (hM x)))
          (mul_le_mul (hN y) h3 (abs_nonneg _) ((abs_nonneg _).trans (hN y)))
    _ = (M * B + N * A) * dist x y := by ring

/-- A smooth function with compact support in the open set `V` that is `1` near the compact set
`L ⊆ V`. -/
theorem exists_cutoff {L V : Set E} (hL : IsCompact L) (hV : IsOpen V) (hLV : L ⊆ V) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ V ∧
      ∀ x ∈ L, ∀ᶠ y in 𝓝 x, η y = 1 := by
  obtain ⟨ε, hε, hεV⟩ := hL.exists_cthickening_subset_open hV hLV
  have hint : L ⊆ interior (Metric.cthickening ε L) :=
    (Metric.self_subset_thickening hε L).trans
      (interior_maximal (Metric.thickening_subset_cthickening ε L) Metric.isOpen_thickening)
  obtain ⟨f, hf1, hf0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) (n := ⊤) hL.isClosed hint
  have hsupp : tsupport f ⊆ Metric.cthickening ε L := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_cthickening
    by_contra h
    exact hx (hf0 x h)
  exact ⟨f, f.contMDiff.contDiff, hL.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans hεV, eventually_nhdsSet_iff_forall.1 hf1⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A continuous function of the derivative and the point that vanishes outside a compact set of
points is integrable. -/
theorem integrable_comp_fderiv {C : ℝ≥0} {Q : E → E} (hQ : LipschitzWith C Q)
    {G : (E →L[ℝ] E) × E → ℝ} (hG : Continuous G) {K : Set E} (hK : IsCompact K)
    (h0 : ∀ A, ∀ x ∉ K, G (A, x) = 0) : Integrable (fun x ↦ G (fderiv ℝ Q x, x)) μ := by
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).1
    (integrableOn_comp_fderiv hQ hG hK)
  by_contra h
  exact hx (h0 _ x h)

/-! ### The columns of the adjugate have divergence zero -/

/-- **The columns of the adjugate of the derivative have divergence `0` in the weak sense**, for
every Lipschitz map `Q`, tested with Lipschitz functions `ψ` of compact support. -/
theorem integral_fderiv_adj_eq_zero {C D : ℝ≥0} {Q : E → E} (hQ : LipschitzWith C Q) {ψ : E → ℝ}
    (hψ : LipschitzWith D ψ) (hs : HasCompactSupport ψ) (w : E) :
    ∫ x, fderiv ℝ ψ x (adj (fderiv ℝ Q x) w) ∂μ = 0 := by
  have hK : IsCompact (tsupport ψ) := hs
  obtain ⟨C', hQ'⟩ : ∃ C', LipschitzWith C' fun x ↦ Q x + ψ x • w :=
    ⟨_, hQ.add ((ContinuousLinearMap.toSpanSingleton ℝ w).lipschitz.comp hψ)⟩
  have heq : EqOn Q (fun x ↦ Q x + ψ x • w) (tsupport ψ)ᶜ := by
    intro x hx
    have h : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [h, zero_smul, add_zero]
  have hJ := jacobianIntegralEq μ Q (fun x ↦ Q x + ψ x • w) (tsupport ψ) ⟨C, hQ⟩ ⟨C', hQ'⟩ hK heq
  have hae : ∀ᵐ x ∂μ, (fderiv ℝ (fun x ↦ Q x + ψ x • w) x).det =
      (fderiv ℝ Q x).det + fderiv ℝ ψ x (adj (fderiv ℝ Q x) w) := by
    filter_upwards [hQ.ae_differentiableAt (μ := μ), hψ.ae_differentiableAt (μ := μ)] with x h1 h2
    have h : HasFDerivAt (fun x ↦ Q x + ψ x • w)
        (fderiv ℝ Q x + (fderiv ℝ ψ x).smulRight w) x :=
      h1.hasFDerivAt.add (h2.hasFDerivAt.smul_const w)
    rw [h.fderiv, det_add_smulRight]
  have h1 : Integrable (fun x ↦ (fderiv ℝ Q x).det) (μ.restrict (tsupport ψ)) :=
    integrableOn_det hQ hK
  have h2 : Integrable (fun x ↦ (fderiv ℝ (fun x ↦ Q x + ψ x • w) x).det)
      (μ.restrict (tsupport ψ)) := integrableOn_det hQ' hK
  have h3 : ∫ x in tsupport ψ, fderiv ℝ ψ x (adj (fderiv ℝ Q x) w) ∂μ =
      ∫ x in tsupport ψ, ((fderiv ℝ (fun x ↦ Q x + ψ x • w) x).det - (fderiv ℝ Q x).det) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with x hx
    rw [hx, add_sub_cancel_left]
  rw [integral_sub h2 h1, hJ, sub_self] at h3
  have h4 : ∫ x in tsupport ψ, fderiv ℝ ψ x (adj (fderiv ℝ Q x) w) ∂μ =
      ∫ x, fderiv ℝ ψ x (adj (fderiv ℝ Q x) w) ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]
  rw [← h4, h3]

/-! ### The formula on the whole space -/

section Global

variable {C : ℝ≥0} {Q ξ : E → E} {χ : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_divergence (hξ : ContDiff ℝ 1 ξ) : Continuous (divergence ξ) :=
  continuous_trace.comp (hξ.continuous_fderiv one_ne_zero)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The function `x ↦ χ x * ξ_j (Q x)` is Lipschitz. -/
theorem exists_lipschitzWith_coord (hQ : LipschitzWith C Q) (hξ : ContDiff ℝ 1 ξ)
    (hξs : HasCompactSupport ξ) (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    (j : Fin (Module.finrank ℝ E)) :
    ∃ D, LipschitzWith D fun x ↦ χ x * coord j (ξ (Q x)) := by
  obtain ⟨A, hA⟩ := hχ.lipschitzWith_of_hasCompactSupport hχs one_ne_zero
  obtain ⟨B, hB⟩ := hξ.lipschitzWith_of_hasCompactSupport hξs one_ne_zero
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hχs
  obtain ⟨N, hN⟩ := hξ.continuous.bounded_above_of_compact_support hξs
  refine exists_lipschitzWith_mul (M := M) (N := ‖(coord j : E →L[ℝ] ℝ)‖ * N) hA
    (((coord j).lipschitz.comp hB).comp hQ) (fun x ↦ hM x) fun x ↦ ?_
  exact ((coord j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _))

/-- Stokes' formula for a Lipschitz map of the whole space and a field with compact support. -/
theorem stokes_global (hQ : LipschitzWith C Q) (hξ : ContDiff ℝ 1 ξ) (hξs : HasCompactSupport ξ)
    (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) :
    Integrable (fun x ↦ χ x * ((fderiv ℝ Q x).det * divergence ξ (Q x))) μ ∧
      Integrable (fun x ↦ fderiv ℝ χ x (pull Q ξ x)) μ ∧
      ∫ x, χ x * ((fderiv ℝ Q x).det * divergence ξ (Q x)) ∂μ =
        -∫ x, fderiv ℝ χ x (pull Q ξ x) ∂μ := by
  have hK : IsCompact (tsupport χ) := hχs
  have hQc : Continuous Q := hQ.continuous
  have hχ' : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv one_ne_zero
  have hξ' : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hχ'0 : ∀ x ∉ tsupport χ, fderiv ℝ χ x = 0 := fun x hx ↦ fderiv_of_notMem_tsupport ℝ hx
  have hf : Integrable (fun x ↦ χ x * ((fderiv ℝ Q x).det * divergence ξ (Q x))) μ := by
    refine integrable_comp_fderiv hQ (G := fun p ↦ χ p.2 * (p.1.det * divergence ξ (Q p.2)))
      ?_ hK fun A x hx ↦ ?_
    · exact (hχ.continuous.comp continuous_snd).mul
        ((ContinuousLinearMap.continuous_det.comp continuous_fst).mul
          ((continuous_divergence hξ).comp (hQc.comp continuous_snd)))
    · simp only [hχ0 x hx, zero_mul]
  have hg : Integrable (fun x ↦ fderiv ℝ χ x (pull Q ξ x)) μ := by
    refine integrable_comp_fderiv hQ (G := fun p ↦ fderiv ℝ χ p.2 (adj p.1 (ξ (Q p.2))))
      ?_ hK fun A x hx ↦ ?_
    · exact (hχ'.comp continuous_snd).clm_apply
        ((continuous_adj.comp continuous_fst).clm_apply
          (hξ.continuous.comp (hQc.comp continuous_snd)))
    · simp only [hχ'0 x hx, zero_apply]
  refine ⟨hf, hg, ?_⟩
  -- the derivative of `χ ξ_j(Q)`
  have hderiv : ∀ᵐ x ∂μ, ∀ j, fderiv ℝ (fun y ↦ χ y * coord j (ξ (Q y))) x =
      coord j (ξ (Q x)) • fderiv ℝ χ x +
        χ x • (coord j).comp ((fderiv ℝ ξ (Q x)).comp (fderiv ℝ Q x)) := by
    filter_upwards [hQ.ae_differentiableAt (μ := μ)] with x hx j
    have h1 : HasFDerivAt χ (fderiv ℝ χ x) x :=
      (hχ.differentiable one_ne_zero x).hasFDerivAt
    have h2 : HasFDerivAt ξ (fderiv ℝ ξ (Q x)) (Q x) :=
      (hξ.differentiable one_ne_zero (Q x)).hasFDerivAt
    have h3 : HasFDerivAt (fun y ↦ coord j (ξ (Q y)))
        ((coord j).comp ((fderiv ℝ ξ (Q x)).comp (fderiv ℝ Q x))) x :=
      (coord j).hasFDerivAt.comp x (h2.comp x hx.hasFDerivAt)
    have h4 : HasFDerivAt (fun y ↦ χ y * coord j (ξ (Q y)))
        (χ x • (coord j).comp ((fderiv ℝ ξ (Q x)).comp (fderiv ℝ Q x)) +
          coord j (ξ (Q x)) • fderiv ℝ χ x) x := h1.mul h3
    rw [h4.fderiv, add_comm]
  -- the `j`-th term
  have hterm : ∀ j, Integrable (fun x ↦ (coord j (ξ (Q x)) • fderiv ℝ χ x +
      χ x • (coord j).comp ((fderiv ℝ ξ (Q x)).comp (fderiv ℝ Q x)))
        (adj (fderiv ℝ Q x) (Module.finBasis ℝ E j))) μ := by
    intro j
    refine integrable_comp_fderiv hQ (G := fun p ↦ (coord j (ξ (Q p.2)) • fderiv ℝ χ p.2 +
      χ p.2 • (coord j).comp ((fderiv ℝ ξ (Q p.2)).comp p.1))
        (adj p.1 (Module.finBasis ℝ E j))) ?_ hK fun A x hx ↦ ?_
    · have k1 : Continuous fun p : (E →L[ℝ] E) × E ↦ coord j (ξ (Q p.2)) • fderiv ℝ χ p.2 :=
        ((coord j).continuous.comp (hξ.continuous.comp (hQc.comp continuous_snd))).smul
          (hχ'.comp continuous_snd)
      have k2 : Continuous fun p : (E →L[ℝ] E) × E ↦
          χ p.2 • (coord j).comp ((fderiv ℝ ξ (Q p.2)).comp p.1) :=
        (hχ.continuous.comp continuous_snd).smul
          (continuous_const.clm_comp
            ((hξ'.comp (hQc.comp continuous_snd)).clm_comp continuous_fst))
      exact (k1.add k2).clm_apply
        ((continuous_adj.comp continuous_fst).clm_apply continuous_const)
    · simp only [hχ0 x hx, hχ'0 x hx, smul_zero, zero_smul, add_zero, zero_apply]
  have hzero : ∀ j, ∫ x, (coord j (ξ (Q x)) • fderiv ℝ χ x +
      χ x • (coord j).comp ((fderiv ℝ ξ (Q x)).comp (fderiv ℝ Q x)))
        (adj (fderiv ℝ Q x) (Module.finBasis ℝ E j)) ∂μ = 0 := by
    intro j
    obtain ⟨D, hD⟩ := exists_lipschitzWith_coord hQ hξ hξs hχ hχs j
    have hs : HasCompactSupport fun x ↦ χ x * coord j (ξ (Q x)) :=
      HasCompactSupport.mul_right (f' := fun x ↦ coord j (ξ (Q x))) hχs
    rw [← integral_fderiv_adj_eq_zero (μ := μ) hQ hD hs (Module.finBasis ℝ E j)]
    refine integral_congr_ae ?_
    filter_upwards [hderiv] with x hx
    rw [hx j]
  have hsum : ∫ x, (fderiv ℝ χ x (pull Q ξ x) +
      χ x * ((fderiv ℝ Q x).det * divergence ξ (Q x))) ∂μ = 0 := by
    have h1 : ∀ x, fderiv ℝ χ x (pull Q ξ x) +
        χ x * ((fderiv ℝ Q x).det * divergence ξ (Q x)) =
        ∑ j, (coord j (ξ (Q x)) • fderiv ℝ χ x +
          χ x • (coord j).comp ((fderiv ℝ ξ (Q x)).comp (fderiv ℝ Q x)))
            (adj (fderiv ℝ Q x) (Module.finBasis ℝ E j)) := fun x ↦
      (sum_apply_adj (fderiv ℝ Q x) (fderiv ℝ ξ (Q x)) (fderiv ℝ χ x) (ξ (Q x)) (χ x)).symm
    rw [funext h1, integral_finsetSum _ fun j _ ↦ hterm j]
    exact Finset.sum_eq_zero fun j _ ↦ hzero j
  rw [integral_add hg hf] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

end Global

/-! ### The formula on open sets -/

variable (μ) in
/-- **Stokes' formula with a cut-off function for locally Lipschitz maps between open sets.** Near
the support of `χ` the map is equal to a Lipschitz map of the whole space, and near the image of
this support the field is equal to one with compact support. -/
theorem weakStokes : WeakStokes μ := by
  intro U V Q ξ χ hU hV hQ hQV hξ hχ hχs hχU
  have hK : IsCompact (tsupport χ) := hχs
  -- a Lipschitz map `R` that is equal to `Q` near the support of `χ`
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hχU
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK.cthickening
    (hQ.mono hδU)
  obtain ⟨R, hR, hRQ⟩ := hC.extend_finite_dimension
  have hnear : ∀ x ∈ tsupport χ, Q =ᶠ[𝓝 x] R := by
    intro x hx
    have h : Metric.thickening δ (tsupport χ) ∈ 𝓝 x :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ _ hx)
    filter_upwards [h] with y hy
    exact hRQ (Metric.thickening_subset_cthickening _ _ hy)
  -- a field `ζ` with compact support that is equal to `ξ` near the image
  have hL : IsCompact (Q '' tsupport χ) :=
    hK.image_of_continuousOn (hQ.continuousOn.mono hχU)
  have hLV : Q '' tsupport χ ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hQV (hχU hx)
  obtain ⟨η, hη, hηs, hηV, hη1⟩ := exists_cutoff hL hV hLV
  have hζ : ContDiff ℝ 1 fun y ↦ η y • ξ y := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ tsupport η
    · have h1 : ContDiffAt ℝ 1 η y := (hη.of_le (mod_cast le_top)).contDiffAt
      have h2 : ContDiffAt ℝ 1 ξ y := hξ.contDiffAt (hV.mem_nhds (hηV hy))
      exact h1.smul h2
    · have h : (fun y ↦ η y • ξ y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
        rw [hz, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h
  have hζs : HasCompactSupport fun y ↦ η y • ξ y :=
    HasCompactSupport.smul_right (f' := ξ) hηs
  have hζξ : ∀ x ∈ tsupport χ, (fun y ↦ η y • ξ y) =ᶠ[𝓝 (Q x)] ξ := by
    intro x hx
    filter_upwards [hη1 (Q x) (mem_image_of_mem Q hx)] with y hy
    rw [hy, one_smul]
  obtain ⟨h1, h2, h3⟩ := stokes_global (μ := μ) hR hζ hζs hχ hχs
  have hf : (fun x ↦ χ x * ((fderiv ℝ Q x).det * divergence ξ (Q x))) =
      fun x ↦ χ x * ((fderiv ℝ R x).det * divergence (fun y ↦ η y • ξ y) (R x)) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · have a : fderiv ℝ Q x = fderiv ℝ R x := (hnear x hx).fderiv_eq
      have b : Q x = R x := (hnear x hx).eq_of_nhds
      have c : fderiv ℝ (fun y ↦ η y • ξ y) (Q x) = fderiv ℝ ξ (Q x) := (hζξ x hx).fderiv_eq
      simp only [divergence]
      rw [← b, c, a]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hg : (fun x ↦ fderiv ℝ χ x (pull Q ξ x)) =
      fun x ↦ fderiv ℝ χ x (pull R (fun y ↦ η y • ξ y) x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · have a : fderiv ℝ Q x = fderiv ℝ R x := (hnear x hx).fderiv_eq
      have b : Q x = R x := (hnear x hx).eq_of_nhds
      have c : η (Q x) • ξ (Q x) = ξ (Q x) := (hζξ x hx).eq_of_nhds
      simp only [pull]
      rw [← b, c, a]
    · rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply, zero_apply]
  rw [hf, hg]
  exact ⟨h1, h2, h3⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Stokes
