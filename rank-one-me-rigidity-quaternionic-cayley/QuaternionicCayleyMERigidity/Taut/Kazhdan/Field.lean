/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Quaternion
public import Mathlib.Tactic.NoncommRing

/-!
# Differential operators on functions of one column

A function on `Sp(n,1)` that depends only on the first column of a matrix is a function on
`ℍ ^ (n+1)`. An element `L` of the Lie algebra acts on it by `φ ↦ (c ↦ - dφ c (L c))`. This is a
representation of the Lie algebra (`der_comm`), on smooth functions that vanish where the first
entry is large.

The function `β c = b (‖c 0‖ ^ 2)` is killed by the brackets `[X u, X v]` of the part `𝔭`, since
their first entry is an imaginary quaternion. So `β` and these operators satisfy the assumptions of
the file `Gap`, see `op_symm` and `op_third`.
-/

set_option autoImplicit false

@[expose] public section

open Topology
open scoped Quaternion ContDiff

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

variable {n : ℕ}

/-- Columns with `n + 1` entries. -/
abbrev Col (n : ℕ) : Type := Fin (n + 1) → ℍ[ℝ]

/-! ### Test functions and derivatives -/

/-- The smooth functions of a column that vanish where the first entry is large. -/
def Test (n : ℕ) : Submodule ℝ (Col n → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ ∃ R : ℝ, ∀ c, R < ‖c 0‖ → φ c = 0}
  add_mem' := by
    rintro φ ψ ⟨hφ, R, hR⟩ ⟨hψ, S, hS⟩
    refine ⟨hφ.add hψ, max R S, fun c hc => ?_⟩
    rw [Pi.add_apply, hR c ((le_max_left R S).trans_lt hc), hS c ((le_max_right R S).trans_lt hc),
      add_zero]
  zero_mem' := ⟨(contDiff_const : ContDiff ℝ ∞ fun _ : Col n => (0 : ℝ)), 0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro a φ ⟨hφ, R, hR⟩
    refine ⟨contDiff_const.smul hφ, R, fun c hc => ?_⟩
    rw [Pi.smul_apply, hR c hc, smul_zero]

theorem mem_test {φ : Col n → ℝ} :
    φ ∈ Test n ↔ ContDiff ℝ ∞ φ ∧ ∃ R : ℝ, ∀ c, R < ‖c 0‖ → φ c = 0 := Iff.rfl

theorem Test.contDiff (φ : Test n) : ContDiff ℝ ∞ φ.1 := (mem_test.1 φ.2).1

theorem Test.differentiableAt (φ : Test n) (c : Col n) : DifferentiableAt ℝ φ.1 c :=
  (contDiff_infty_iff_fderiv.1 (Test.contDiff φ)).1 c

theorem Test.differentiableAt_fderiv (φ : Test n) (c : Col n) :
    DifferentiableAt ℝ (fderiv ℝ φ.1) c :=
  (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 (Test.contDiff φ)).2).1 c

theorem der_mem (L : Col n →L[ℝ] Col n) (φ : Test n) :
    (fun c => -fderiv ℝ φ.1 c (L c)) ∈ Test n := by
  obtain ⟨R, hR⟩ := (mem_test.1 φ.2).2
  refine mem_test.2
    ⟨((contDiff_infty_iff_fderiv.1 (Test.contDiff φ)).2.clm_apply L.contDiff).neg, R,
      fun c hc => ?_⟩
  have ho : IsOpen {d : Col n | R < ‖d 0‖} := isOpen_lt continuous_const (continuous_apply 0).norm
  have h1 : φ.1 =ᶠ[𝓝 c] fun _ => (0 : ℝ) := by
    filter_upwards [ho.mem_nhds hc] with d hd
    exact hR d hd
  rw [h1.fderiv_eq]
  simp

/-- The derivative of a function of a column along the linear vector field `-L`. -/
def der : (Col n →L[ℝ] Col n) →ₗ[ℝ] Test n →ₗ[ℝ] Test n :=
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

theorem der_apply (L : Col n →L[ℝ] Col n) (φ : Test n) (c : Col n) :
    (der L φ).1 c = -fderiv ℝ φ.1 c (L c) := rfl

/-- The bracket of two linear maps. -/
def br (L M : Col n →L[ℝ] Col n) : Col n →L[ℝ] Col n := L.comp M - M.comp L

theorem br_apply (L M : Col n →L[ℝ] Col n) (c : Col n) : br L M c = L (M c) - M (L c) := rfl

theorem fderiv_der (M : Col n →L[ℝ] Col n) (φ : Test n) (c v : Col n) :
    fderiv ℝ (der M φ).1 c v =
      -(fderiv ℝ (fderiv ℝ φ.1) c v (M c) + fderiv ℝ φ.1 c (M v)) := by
  have h1 : HasFDerivAt (der M φ).1 _ c :=
    ((Test.differentiableAt_fderiv φ c).hasFDerivAt.clm_apply (M.hasFDerivAt (x := c))).neg
  rw [h1.fderiv]
  simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [add_comm]

/-- The derivatives along linear vector fields are a representation of the bracket. -/
theorem der_comm (L M : Col n →L[ℝ] Col n) (φ : Test n) :
    der L (der M φ) - der M (der L φ) = der (br L M) φ := by
  refine Subtype.ext (funext fun c => ?_)
  change (der L (der M φ)).1 c - (der M (der L φ)).1 c = _
  have h1 : ContDiffAt ℝ 2 φ.1 c := by
    exact_mod_cast (contDiff_infty.1 (Test.contDiff φ) 2).contDiffAt
  have h2 := (h1.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le).eq (L c) (M c)
  rw [der_apply, der_apply, der_apply, fderiv_der, fderiv_der, h2, br_apply, map_sub]
  ring

/-! ### The operators of the part `𝔭` of the Lie algebra -/

/-- The matrix of the Lie algebra of `Sp(n,1)` that belongs to the vector of `ℍ ^ n` with `y` at the
place `i`, as a map of columns. -/
def mvFun (i : Fin n) (y : ℍ[ℝ]) : Col n →ₗ[ℝ] Col n where
  toFun c := Fin.cons (star y * c i.succ) fun m => if m = i then y * c 0 else 0
  map_add' c d := by
    funext m
    refine Fin.cases ?_ (fun m => ?_) m
    · simp [mul_add]
    · by_cases h : m = i <;> simp [h, mul_add]
  map_smul' a c := by
    funext m
    refine Fin.cases ?_ (fun m => ?_) m
    · simp
    · by_cases h : m = i <;> simp [h]

/-- The same map, linear in the vector. -/
def mv (i : Fin n) : ℍ[ℝ] →ₗ[ℝ] Col n →L[ℝ] Col n where
  toFun y := LinearMap.toContinuousLinearMap (mvFun i y)
  map_add' y z := by
    refine ContinuousLinearMap.ext fun c => funext fun m => ?_
    refine Fin.cases ?_ (fun m => ?_) m
    · simp [mvFun, add_mul]
    · by_cases h : m = i <;> simp [mvFun, h, add_mul]
  map_smul' a y := by
    refine ContinuousLinearMap.ext fun c => funext fun m => ?_
    refine Fin.cases ?_ (fun m => ?_) m
    · simp [mvFun]
    · by_cases h : m = i <;> simp [mvFun, h]

theorem mv_zero (i : Fin n) (y : ℍ[ℝ]) (c : Col n) : mv i y c 0 = star y * c i.succ := rfl

theorem mv_succ (i : Fin n) (y : ℍ[ℝ]) (c : Col n) (m : Fin n) :
    mv i y c m.succ = if m = i then y * c 0 else 0 := rfl

theorem br_mv_zero (i j : Fin n) (y z : ℍ[ℝ]) (c : Col n) :
    br (mv i y) (mv j z) c 0 = if i = j then (star y * z - star z * y) * c 0 else 0 := by
  rw [br_apply, Pi.sub_apply, mv_zero, mv_zero, mv_succ, mv_succ]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    noncomm_ring
  · simp [h, Ne.symm h]

theorem br_mv_succ (i j : Fin n) (y z : ℍ[ℝ]) (c : Col n) (m : Fin n) :
    br (mv i y) (mv j z) c m.succ =
      (if m = i then y * star z * c j.succ else 0) -
        if m = j then z * star y * c i.succ else 0 := by
  rw [br_apply, Pi.sub_apply, mv_succ, mv_succ, mv_zero, mv_zero, mul_assoc, mul_assoc]

theorem ite_clm_apply (p : Prop) [Decidable p] (L : Col n →L[ℝ] Col n) (c : Col n)
    (m : Fin (n + 1)) :
    (if p then L else 0) c m = if p then L c m else 0 := by
  split_ifs <;> rfl

/-- The double brackets of the part `𝔭`: the curvature of quaternionic hyperbolic space. -/
theorem br_br (i j k : Fin n) (y z t : ℍ[ℝ]) :
    br (br (mv i y) (mv j z)) (mv k t) =
      (if j = k then mv i (y * star z * t) else 0) -
        (if i = k then mv j (z * star y * t) else 0) -
        (if i = j then mv k (t * (star y * z - star z * y)) else 0) := by
  refine ContinuousLinearMap.ext fun c => funext fun m => ?_
  rw [br_apply]
  simp only [sub_apply, Pi.sub_apply, ite_clm_apply]
  refine Fin.cases ?_ (fun m => ?_) m
  · simp only [mv_zero, br_mv_zero, br_mv_succ, star_mul, star_sub, star_star,
      eq_comm (a := k) (b := i), eq_comm (a := k) (b := j)]
    split_ifs <;> noncomm_ring
  · simp only [mv_succ, br_mv_zero, br_mv_succ]
    split_ifs <;> noncomm_ring

/-! ### The function `b (‖c 0‖ ^ 2)` -/

/-- A smooth function on the line that vanishes far to the right. -/
structure IsProfile (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  bounded : ∃ R : ℝ, ∀ s, R < s → b s = 0

theorem base_mem {b : ℝ → ℝ} (hb : IsProfile b) : (fun c : Col n => b (‖c 0‖ ^ 2)) ∈ Test n := by
  obtain ⟨R, hR⟩ := hb.bounded
  refine mem_test.2 ⟨hb.smooth.comp ((contDiff_apply ℝ (fun _ : Fin (n + 1) => ℍ[ℝ]) 0).norm_sq ℝ),
    max 1 R, fun c hc => hR _ ?_⟩
  have h1 : 1 < ‖c 0‖ := (le_max_left 1 R).trans_lt hc
  have h2 : R < ‖c 0‖ := (le_max_right 1 R).trans_lt hc
  nlinarith

/-- The test function `c ↦ b (‖c 0‖ ^ 2)`. -/
def base {b : ℝ → ℝ} (hb : IsProfile b) : Test n := ⟨fun c => b (‖c 0‖ ^ 2), base_mem hb⟩

theorem fderiv_eq_of_line {f : Col n → ℝ} {c v : Col n} {d : ℝ} (hf : DifferentiableAt ℝ f c)
    (h : HasDerivAt (fun t : ℝ => f (c + t • v)) d 0) : fderiv ℝ f c v = d := by
  have h1 : HasDerivAt (fun t : ℝ => c + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c
  have h2 : HasFDerivAt f (fderiv ℝ f c) (c + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => c + t • v) (0 : ℝ) h2 h1).unique h

theorem hasDerivAt_line (c v : Col n) : HasDerivAt (fun t : ℝ => (c + t • v) 0) (v 0) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => c 0 + t • v 0) (v 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add (c 0)
  exact h1

theorem hasDerivAt_norm_sq_line (c v : Col n) :
    HasDerivAt (fun t : ℝ => ‖(c + t • v) 0‖ ^ 2) (2 * inner ℝ (c 0) (v 0)) 0 := by
  simpa using (hasDerivAt_line c v).norm_sq

variable {b : ℝ → ℝ}

theorem hasDerivAt_profile_line {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c v : Col n) :
    HasDerivAt (fun t : ℝ => f (‖(c + t • v) 0‖ ^ 2))
      (deriv f (‖c 0‖ ^ 2) * (2 * inner ℝ (c 0) (v 0))) 0 := by
  have h1 : HasDerivAt f (deriv f (‖c 0‖ ^ 2)) (‖(c + (0 : ℝ) • v) 0‖ ^ 2) := by
    rw [zero_smul, add_zero]
    exact (hf _).hasDerivAt
  exact HasDerivAt.comp (h := fun t : ℝ => ‖(c + t • v) 0‖ ^ 2) (0 : ℝ) h1
    (hasDerivAt_norm_sq_line c v)

theorem isProfile_deriv (hb : IsProfile b) : IsProfile (deriv b) := by
  refine ⟨(contDiff_infty_iff_deriv.1 hb.smooth).2, ?_⟩
  obtain ⟨R, hR⟩ := hb.bounded
  refine ⟨R, fun s hs => ?_⟩
  have h1 : b =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hs] with r hr
    exact hR r hr
  rw [h1.deriv_eq, deriv_const]

theorem IsProfile.differentiable (hb : IsProfile b) : Differentiable ℝ b :=
  hb.smooth.differentiable (by simp)

theorem der_base_apply (hb : IsProfile b) (L : Col n →L[ℝ] Col n) (c : Col n) :
    (der L (base hb)).1 c = -(deriv b (‖c 0‖ ^ 2) * (2 * inner ℝ (c 0) (L c 0))) := by
  rw [der_apply, fderiv_eq_of_line (Test.differentiableAt (base hb) c)
    (hasDerivAt_profile_line hb.differentiable c (L c))]

theorem inner_im_mul (y z w : ℍ[ℝ]) : inner ℝ w ((star y * z - star z * y) * w) = 0 := by
  rw [Quaternion.inner_def]
  simp
  ring

/-- The brackets of the part `𝔭` kill the function `b (‖c 0‖ ^ 2)`. -/
theorem der_br_base (hb : IsProfile b) (i j : Fin n) (y z : ℍ[ℝ]) :
    der (br (mv i y) (mv j z)) (base hb) = 0 := by
  refine Subtype.ext (funext fun c => ?_)
  rw [der_base_apply, br_mv_zero]
  split_ifs
  · rw [inner_im_mul]
    simp
  · simp

/-- The operators of the part `𝔭` on test functions. -/
def op (i : Fin n) : ℍ[ℝ] →ₗ[ℝ] Test n →ₗ[ℝ] Test n := der ∘ₗ mv i

theorem der_ite (p : Prop) [Decidable p] (L : Col n →L[ℝ] Col n) (φ : Test n) :
    der (if p then L else 0) φ = if p then der L φ else 0 := by
  split_ifs
  · rfl
  · rw [map_zero, LinearMap.zero_apply]

theorem op_apply (i : Fin n) (y : ℍ[ℝ]) (φ : Test n) : op i y φ = der (mv i y) φ := rfl

theorem op_symm (hb : IsProfile b) (i j : Fin n) (y z : ℍ[ℝ]) :
    op i y (op j z (base hb)) = op j z (op i y (base hb)) := by
  rw [← sub_eq_zero]
  exact (der_comm _ _ _).trans (der_br_base hb i j y z)

theorem op_third (hb : IsProfile b) (i j k : Fin n) (y z t : ℍ[ℝ]) :
    op i y (op j z (op k t (base hb))) - op j z (op i y (op k t (base hb))) =
      (if j = k then op i (y * star z * t) (base hb) else 0) -
        (if i = k then op j (z * star y * t) (base hb) else 0) -
        (if i = j then op k (t * (star y * z - star z * y)) (base hb) else 0) := by
  have h1 := der_comm (br (mv i y) (mv j z)) (mv k t) (base hb)
  rw [der_br_base hb i j y z, map_zero, sub_zero] at h1
  refine (der_comm _ _ _).trans (h1.trans ?_)
  rw [br_br, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, der_ite, der_ite, der_ite]
  rfl

/-! ### Second derivatives of `b (‖c 0‖ ^ 2)` -/

theorem der_der_base_apply (hb : IsProfile b) (L : Col n →L[ℝ] Col n) (c : Col n) :
    (der L (der L (base hb))).1 c =
      deriv (deriv b) (‖c 0‖ ^ 2) * (2 * inner ℝ (c 0) (L c 0)) ^ 2 +
        deriv b (‖c 0‖ ^ 2) * (2 * (‖L c 0‖ ^ 2 + inner ℝ (c 0) (L (L c) 0))) := by
  have h1 : HasDerivAt (fun t : ℝ => (L (c + t • L c)) 0) (L (L c) 0) 0 := by
    have h2 := hasDerivAt_line (L c) (L (L c))
    simpa only [map_add, map_smul] using h2
  have h3 := (hasDerivAt_line c (L c)).inner ℝ h1
  have h5 : (der L (base hb)).1 =
      fun d => -(deriv b (‖d 0‖ ^ 2) * (2 * inner ℝ (d 0) (L d 0))) :=
    funext fun d => der_base_apply hb L d
  have h4 : HasDerivAt (fun t : ℝ => (der L (base hb)).1 (c + t • L c))
      (-(deriv (deriv b) (‖c 0‖ ^ 2) * (2 * inner ℝ (c 0) (L c 0)) *
          (2 * inner ℝ (c 0) (L c 0)) +
        deriv b (‖c 0‖ ^ 2) *
          (2 * (inner ℝ (c 0) (L (L c) 0) + inner ℝ (L c 0) (L c 0))))) 0 := by
    have h6 := ((hasDerivAt_profile_line (isProfile_deriv hb).differentiable c (L c)).mul
      (h3.const_mul 2)).neg
    simp only [zero_smul, add_zero] at h6
    rw [h5]
    exact h6
  rw [der_apply, fderiv_eq_of_line (Test.differentiableAt (der L (base hb)) c) h4,
    real_inner_self_eq_norm_sq]
  ring

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
