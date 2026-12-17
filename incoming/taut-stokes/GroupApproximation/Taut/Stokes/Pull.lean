import GroupApproximation.Taut.Stokes.Weak
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pullbacks of fields: compositions and the divergence

* `pull_comp`: `pull (Q ∘ R) ξ = pull R (pull Q ξ)` where both maps are differentiable.
* `contDiffOn_pull`: the pullback of a `C^1` field under a `C^2` map is `C^1`.
* `divergence_pull`: for a `C^2` map `g`, `div (pull g ξ) = det (Dg) * (div ξ) ∘ g` at every point,
  that is, `d (g^* ξ) = g^* (dξ)`.

The last statement follows from the weak formula `weakStokes`, for `g` and for the identity: both
sides are continuous and have the same integral against every cut-off function. So no second
derivative has to be computed.
-/

set_option autoImplicit false

open MeasureTheory Set Function
open scoped Topology ContDiff

noncomputable section

namespace GroupApproximation.Taut.Stokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem adj_id : adj (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
  have h := comp_adj (ContinuousLinearMap.id ℝ E)
  have hdet : (ContinuousLinearMap.id ℝ E).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  rwa [ContinuousLinearMap.id_comp, hdet, one_smul] at h

/-- The pullback under a composition. -/
theorem pull_comp {Q R : E → E} (ξ : E → E) {x : E} (hQ : DifferentiableAt ℝ Q (R x))
    (hR : DifferentiableAt ℝ R x) : pull (Q ∘ R) ξ x = pull R (pull Q ξ) x := by
  simp only [pull]
  rw [fderiv_comp x hQ hR, adj_comp]
  rfl

theorem pull_id (ξ : E → E) : pull id ξ = ξ := by
  funext x
  rw [pull, fderiv_id, adj_id]
  rfl

/-! ### Smoothness -/

theorem contDiff_det : ContDiff ℝ ∞ fun A : E →L[ℝ] E ↦ A.det := by
  have h : (fun A : E →L[ℝ] E ↦ A.det) = fun A ↦ (mat A).det := funext fun A ↦ (det_mat A).symm
  rw [h]
  simp only [Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  have h1 : (fun A : E →L[ℝ] E ↦ mat A (σ i) i) =
      fun A ↦ coord (σ i) (A (Module.finBasis ℝ E i)) := by
    funext A
    rw [mat, LinearMap.toMatrix_apply]
    rfl
  rw [h1]
  exact (coord (σ i)).contDiff.comp (contDiff_id.clm_apply contDiff_const)

theorem contDiff_adj : ContDiff ℝ ∞ (adj : (E →L[ℝ] E) → (E →L[ℝ] E)) := by
  refine contDiff_clm_apply_iff.2 fun w ↦ ?_
  have h : (fun A : E →L[ℝ] E ↦ adj A w) =
      fun A ↦ ∑ j, ((A + (coord j).smulRight w).det - A.det) • Module.finBasis ℝ E j := by
    funext A
    refine (sum_coord_smul (adj A w)).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [det_add_smulRight, add_sub_cancel_left]
  rw [h]
  refine ContDiff.sum fun j _ ↦ ?_
  have h1 : ContDiff ℝ ∞ fun A : E →L[ℝ] E ↦ (A + (coord j).smulRight w).det :=
    contDiff_det.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ ∞ fun _ : E →L[ℝ] E ↦ Module.finBasis ℝ E j := contDiff_const
  exact (h1.sub contDiff_det).smul h2

variable {U V : Set E} {g ξ : E → E}

/-- The pullback of a `C^1` field under a `C^2` map is `C^1`. -/
theorem contDiffOn_pull (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) (hgV : MapsTo g U V)
    (hξ : ContDiffOn ℝ 1 ξ V) : ContDiffOn ℝ 1 (pull g ξ) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ g) U :=
    hg.fderiv_of_isOpen hU one_add_one_eq_two.le
  have h2 : ContDiff ℝ 1 (adj : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    contDiff_adj.of_le (mod_cast le_top)
  have h3 : ContDiffOn ℝ 1 (fun x ↦ adj (fderiv ℝ g x)) U := h2.comp_contDiffOn h1
  have h4 : ContDiffOn ℝ 1 (fun x ↦ ξ (g x)) U := hξ.comp (hg.of_le one_le_two) hgV
  exact h3.clm_apply h4

/-- The divergence of a `C^1` field is continuous. -/
theorem continuousOn_divergence (hU : IsOpen U) (hξ : ContDiffOn ℝ 1 ξ U) :
    ContinuousOn (divergence ξ) U :=
  continuous_trace.comp_continuousOn (hξ.continuousOn_fderiv_of_isOpen hU le_rfl)

/-- **The divergence of the pullback**: `d (g^* ξ) = g^* (dξ)` for a `C^2` map `g`. -/
theorem divergence_pull (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g U)
    (hgV : MapsTo g U V) (hξ : ContDiffOn ℝ 1 ξ V) {x : E} (hx : x ∈ U) :
    divergence (pull g ξ) x = (fderiv ℝ g x).det * divergence ξ (g x) := by
  borelize E
  have hg1 : ContDiffOn ℝ 1 g U := hg.of_le one_le_two
  have hglip : LocallyLipschitzOn U g := by
    intro x hx
    obtain ⟨K, t, ht, hK⟩ := (hg1.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  have hidlip : LocallyLipschitzOn U (id : E → E) :=
    LipschitzWith.id.locallyLipschitz.locallyLipschitzOn
  have hpull := contDiffOn_pull hU hg hgV hξ
  have hleft : ContinuousOn (divergence (pull g ξ)) U := continuousOn_divergence hU hpull
  have hright : ContinuousOn (fun x ↦ (fderiv ℝ g x).det * divergence ξ (g x)) U :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hg1.continuousOn_fderiv_of_isOpen hU le_rfl)).mul
      ((continuousOn_divergence hV hξ).comp hg1.continuousOn hgV)
  have hid : ∀ y, (fderiv ℝ (id : E → E) y).det * divergence (pull g ξ) (id y) =
      divergence (pull g ξ) y := by
    intro y
    rw [fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul,
      id]
  have hae : ∀ᵐ y ∂(Measure.addHaar : Measure E), y ∈ U →
      divergence (pull g ξ) y - (fderiv ℝ g y).det * divergence ξ (g y) = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hleft.sub hright).locallyIntegrableOn hU.measurableSet) fun χ hχ hχs hχU ↦ ?_
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (mod_cast le_top)
    obtain ⟨h1, -, h2⟩ := weakStokes Measure.addHaar U V g ξ χ hU hV hglip hgV hξ hχ1 hχs hχU
    obtain ⟨h3, -, h4⟩ := weakStokes Measure.addHaar U U id (pull g ξ) χ hU hU hidlip
      (mapsTo_id U) hpull hχ1 hχs hχU
    simp only [hid] at h3 h4
    rw [pull_id] at h4
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub h3 h1, h2, h4, sub_self]
  have heq : divergence (pull g ξ) =ᵐ[(Measure.addHaar : Measure E).restrict U]
      fun x ↦ (fderiv ℝ g x).det * divergence ξ (g x) := by
    refine (ae_restrict_iff' hU.measurableSet).2 ?_
    filter_upwards [hae] with y hy hyU
    exact sub_eq_zero.1 (hy hyU)
  exact Measure.eqOn_open_of_ae_eq heq hU hleft hright hx

end GroupApproximation.Taut.Stokes
