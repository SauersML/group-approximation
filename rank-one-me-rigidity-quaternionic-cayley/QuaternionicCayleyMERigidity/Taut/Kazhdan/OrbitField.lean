/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-!
# Differential operators along linear vector fields

Let `σ` be a linear function on a normed space `W`. The test functions are the smooth functions on
`W` that vanish where `σ` is large. A linear map `L` of `W` acts on them by
`φ ↦ (c ↦ - dφ c (L c))`, and this is a representation of the bracket of linear maps (`der_comm`).

A function `c ↦ b (σ c)` is killed by `L` if `σ (L c) = 0` for all `c` (`der_base_eq_zero`). Its
second derivatives are calculated in `der_der_base_apply`.
-/

@[expose] public section

open Topology
open scoped ContDiff

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan.Orbit

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (σ : W →L[ℝ] ℝ)

/-- The smooth functions that vanish where `σ` is large. -/
def Test : Submodule ℝ (W → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ ∃ R : ℝ, ∀ c, R < σ c → φ c = 0}
  add_mem' := by
    rintro φ ψ ⟨hφ, R, hR⟩ ⟨hψ, S, hS⟩
    refine ⟨hφ.add hψ, max R S, fun c hc => ?_⟩
    rw [Pi.add_apply, hR c ((le_max_left R S).trans_lt hc), hS c ((le_max_right R S).trans_lt hc),
      add_zero]
  zero_mem' := ⟨(contDiff_const : ContDiff ℝ ∞ fun _ : W => (0 : ℝ)), 0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro a φ ⟨hφ, R, hR⟩
    refine ⟨contDiff_const.smul hφ, R, fun c hc => ?_⟩
    rw [Pi.smul_apply, hR c hc, smul_zero]

variable {σ}

theorem mem_test {φ : W → ℝ} :
    φ ∈ Test σ ↔ ContDiff ℝ ∞ φ ∧ ∃ R : ℝ, ∀ c, R < σ c → φ c = 0 := Iff.rfl

theorem Test.contDiff (φ : Test σ) : ContDiff ℝ ∞ φ.1 := (mem_test.1 φ.2).1

theorem Test.differentiableAt (φ : Test σ) (c : W) : DifferentiableAt ℝ φ.1 c :=
  (contDiff_infty_iff_fderiv.1 (Test.contDiff φ)).1 c

theorem Test.differentiableAt_fderiv (φ : Test σ) (c : W) :
    DifferentiableAt ℝ (fderiv ℝ φ.1) c :=
  (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 (Test.contDiff φ)).2).1 c

theorem fderiv_vanish {φ : W → ℝ} {R : ℝ} (hR : ∀ c, R < σ c → φ c = 0) (c : W) (hc : R < σ c) :
    fderiv ℝ φ c = 0 := by
  have ho : IsOpen {d : W | R < σ d} := isOpen_lt continuous_const σ.continuous
  have h1 : φ =ᶠ[𝓝 c] fun _ => (0 : ℝ) := by
    filter_upwards [ho.mem_nhds hc] with d hd
    exact hR d hd
  rw [h1.fderiv_eq]
  simp

theorem der_mem (L : W →L[ℝ] W) (φ : Test σ) : (fun c => -fderiv ℝ φ.1 c (L c)) ∈ Test σ := by
  obtain ⟨R, hR⟩ := (mem_test.1 φ.2).2
  refine mem_test.2
    ⟨((contDiff_infty_iff_fderiv.1 (Test.contDiff φ)).2.clm_apply L.contDiff).neg, R,
      fun c hc => ?_⟩
  rw [fderiv_vanish hR c hc]
  simp

variable (σ) in
/-- The derivative of a test function along the linear vector field `-L`. -/
def der : (W →L[ℝ] W) →ₗ[ℝ] Test σ →ₗ[ℝ] Test σ :=
  LinearMap.mk₂ ℝ (fun L φ => ⟨fun c => -fderiv ℝ φ.1 c (L c), der_mem L φ⟩)
    (fun L M φ => Subtype.ext <| funext fun c => by
      change -fderiv ℝ φ.1 c (L c + M c) = -fderiv ℝ φ.1 c (L c) + -fderiv ℝ φ.1 c (M c)
      rw [map_add, neg_add])
    (fun a L φ => Subtype.ext <| funext fun c => by
      change -fderiv ℝ φ.1 c (a • L c) = a • -fderiv ℝ φ.1 c (L c)
      rw [map_smul, smul_neg])
    (fun L φ ψ => Subtype.ext <| funext fun c => by
      change -fderiv ℝ (φ.1 + ψ.1) c (L c) = -fderiv ℝ φ.1 c (L c) + -fderiv ℝ ψ.1 c (L c)
      rw [fderiv_add (Test.differentiableAt φ c) (Test.differentiableAt ψ c), add_apply, neg_add])
    (fun a L φ => Subtype.ext <| funext fun c => by
      change -fderiv ℝ (a • φ.1) c (L c) = a • -fderiv ℝ φ.1 c (L c)
      rw [fderiv_const_smul (Test.differentiableAt φ c), smul_apply, smul_neg])

theorem der_apply (L : W →L[ℝ] W) (φ : Test σ) (c : W) :
    (der σ L φ).1 c = -fderiv ℝ φ.1 c (L c) := rfl

theorem der_vanish {R : ℝ} {φ : Test σ} (h : ∀ c, R < σ c → φ.1 c = 0) (L : W →L[ℝ] W) (c : W)
    (hc : R < σ c) : (der σ L φ).1 c = 0 := by
  rw [der_apply, fderiv_vanish h c hc]
  simp

/-- The bracket of two linear maps. -/
def br (L M : W →L[ℝ] W) : W →L[ℝ] W := L.comp M - M.comp L

theorem br_apply (L M : W →L[ℝ] W) (c : W) : br L M c = L (M c) - M (L c) := rfl

theorem fderiv_der (M : W →L[ℝ] W) (φ : Test σ) (c v : W) :
    fderiv ℝ (der σ M φ).1 c v =
      -(fderiv ℝ (fderiv ℝ φ.1) c v (M c) + fderiv ℝ φ.1 c (M v)) := by
  have h1 : HasFDerivAt (der σ M φ).1 _ c :=
    ((Test.differentiableAt_fderiv φ c).hasFDerivAt.clm_apply (M.hasFDerivAt (x := c))).neg
  rw [h1.fderiv]
  simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [add_comm]

/-- The derivatives along linear vector fields are a representation of the bracket. -/
theorem der_comm (L M : W →L[ℝ] W) (φ : Test σ) :
    der σ L (der σ M φ) - der σ M (der σ L φ) = der σ (br L M) φ := by
  refine Subtype.ext (funext fun c => ?_)
  change (der σ L (der σ M φ)).1 c - (der σ M (der σ L φ)).1 c = _
  have h1 : ContDiffAt ℝ 2 φ.1 c := by
    exact_mod_cast (contDiff_infty.1 (Test.contDiff φ) 2).contDiffAt
  have h2 := (h1.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le).eq (L c) (M c)
  rw [der_apply, der_apply, der_apply, fderiv_der, fderiv_der, h2, br_apply, map_sub]
  ring

/-! ### The functions `b (σ c)` -/

/-- A smooth function on the line that vanishes far to the right. -/
structure IsProfile (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  bounded : ∃ R : ℝ, ∀ s, R < s → b s = 0

variable {b : ℝ → ℝ}

theorem IsProfile.hasDerivAt (hb : IsProfile b) (s : ℝ) : HasDerivAt b (deriv b s) s :=
  ((contDiff_infty_iff_deriv.1 hb.smooth).1 s).hasDerivAt

theorem IsProfile.hasDerivAt_deriv (hb : IsProfile b) (s : ℝ) :
    HasDerivAt (deriv b) (deriv (deriv b) s) s :=
  ((contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hb.smooth).2).1 s).hasDerivAt

variable (σ) in
/-- The test function `c ↦ b (σ c)`. -/
def base (hb : IsProfile b) : Test σ :=
  ⟨fun c => b (σ c), mem_test.2 ⟨hb.smooth.comp σ.contDiff, hb.bounded.imp fun _ h _ hc => h _ hc⟩⟩

theorem base_apply (hb : IsProfile b) (c : W) : (base σ hb).1 c = b (σ c) := rfl

theorem der_base_apply (hb : IsProfile b) (L : W →L[ℝ] W) (c : W) :
    (der σ L (base σ hb)).1 c = -(deriv b (σ c) * σ (L c)) := by
  have h1 : HasFDerivAt (base σ hb).1 (deriv b (σ c) • σ) c :=
    (hb.hasDerivAt (σ c)).comp_hasFDerivAt c σ.hasFDerivAt
  rw [der_apply, h1.fderiv]
  rfl

theorem der_base_eq_zero (hb : IsProfile b) {L : W →L[ℝ] W} (hL : ∀ c, σ (L c) = 0) :
    der σ L (base σ hb) = 0 :=
  Subtype.ext <| funext fun c => by
    rw [der_base_apply, hL, mul_zero, neg_zero]
    rfl

theorem der_der_base_apply (hb : IsProfile b) (L M : W →L[ℝ] W) (c : W) :
    (der σ M (der σ L (base σ hb))).1 c =
      deriv (deriv b) (σ c) * (σ (M c) * σ (L c)) + deriv b (σ c) * σ (L (M c)) := by
  have h1 : (der σ L (base σ hb)).1 = fun d => -(deriv b (σ d) * (σ.comp L) d) :=
    funext fun d => der_base_apply hb L d
  have h2 : HasFDerivAt (fun d => deriv b (σ d)) (deriv (deriv b) (σ c) • σ) c :=
    (hb.hasDerivAt_deriv (σ c)).comp_hasFDerivAt c σ.hasFDerivAt
  have h3 : HasFDerivAt (fun d => -(deriv b (σ d) * (σ.comp L) d)) _ c :=
    (h2.mul (σ.comp L).hasFDerivAt).neg
  rw [der_apply, h1, h3.fderiv]
  simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

/-! ### The Laplacian -/

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Laplacian: the sum of the second derivatives over an orthonormal basis. -/
def lap [Fintype α] (σ : W →L[ℝ] ℝ) (Y : E →ₗ[ℝ] W →L[ℝ] W) (e : OrthonormalBasis α ℝ E)
    (φ : Test σ) : Test σ := ∑ a, der σ (Y (e a)) (der σ (Y (e a)) φ)

theorem lap_apply [Fintype α] (Y : E →ₗ[ℝ] W →L[ℝ] W) (e : OrthonormalBasis α ℝ E) (φ : Test σ)
    (c : W) : (lap σ Y e φ).1 c = ∑ a, (der σ (Y (e a)) (der σ (Y (e a)) φ)).1 c := by
  simp only [lap, Submodule.coe_sum, Finset.sum_apply]

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan.Orbit
