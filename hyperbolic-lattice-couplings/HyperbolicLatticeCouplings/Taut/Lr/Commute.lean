/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.Main
public import HyperbolicLatticeCouplings.Taut.Lr.Average

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Averages over functions of the norm of the first entry commute

If `p` and `q` are functions on `Sp(n,1)` that depend only on the norm of the first entry, that is,
on the distance from the centre to its image, then averages over `p` and over `q` commute
(`conv_comm`). This is the argument of I. Gelfand: for every point there is an element of the group
that exchanges it with the centre (`exists_swap`).
-/

@[expose] public section

open MeasureTheory
open scoped Quaternion Matrix

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

open Kazhdan

variable {n : ℕ}

/-! ### An element that exchanges the centre with a given point -/

variable (n) in
/-- The matrix that changes the sign of all entries of a column except the first. -/
def flipMat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] := Matrix.diagonal (Fin.cons 1 fun _ => -1)

theorem flipMat_mulVec (X : Fin (n + 1) → ℍ[ℝ]) :
    flipMat n *ᵥ X = Fin.cons (X 0) fun i => -X i.succ := by
  funext i
  rw [flipMat, Matrix.mulVec_diagonal]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.cons_zero, Fin.cons_zero, one_mul]
  · rw [Fin.cons_succ, Fin.cons_succ, neg_one_mul]

theorem flipMat_flipMat (X : Fin (n + 1) → ℍ[ℝ]) : flipMat n *ᵥ (flipMat n *ᵥ X) = X := by
  rw [flipMat_mulVec, flipMat_mulVec]
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ, Fin.cons_succ, neg_neg]

theorem flipMat_mul_self : flipMat n * flipMat n = 1 :=
  Matrix.ext_of_mulVec_single fun i => by
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, flipMat_flipMat]

variable (n) in
/-- The element of the group that acts on the ball as `x ↦ -x`. -/
def flip : hypGroup ℍ[ℝ] n :=
  ⟨⟨flipMat n, flipMat n, flipMat_mul_self, flipMat_mul_self⟩, fun X Y => by
    change form (flipMat n *ᵥ X) (flipMat n *ᵥ Y) = form X Y
    rw [flipMat_mulVec, flipMat_mulVec]
    simp only [form, Fin.cons_zero, Fin.cons_succ, star_neg, neg_mul_neg]⟩

theorem flip_smul (x : Hyp ℍ[ℝ] n) : ((flip n • x : Hyp ℍ[ℝ] n) : V ℍ[ℝ] n) = -(x : V ℍ[ℝ] n) := by
  rw [Hyp.val_smul, frac]
  ext1 i
  change proj (flipMat n *ᵥ lift (x : V ℍ[ℝ] n)) i = -(x : V ℍ[ℝ] n) i
  rw [flipMat_mulVec, proj_apply, Fin.cons_zero, Fin.cons_succ, lift_zero, lift_succ, inv_one,
    mul_one]

theorem exists_swap (x : Hyp ℍ[ℝ] n) :
    ∃ j : hypGroup ℍ[ℝ] n, j • (0 : Hyp ℍ[ℝ] n) = x ∧ j • x = 0 := by
  have hy : ‖-(x : V ℍ[ℝ] n)‖ < 1 := by
    rw [norm_neg]
    exact x.norm_lt
  have h : (boost x)⁻¹ = boost (Hyp.mk _ hy) := ext_mulVec fun c => by
    rw [boost_inv_mulVec, boost_mulVec, Hyp.val_mk]
  refine ⟨flip n * (boost x)⁻¹, ?_, ?_⟩
  · rw [mul_smul, h, boost_smul_zero]
    exact Hyp.ext (by rw [flip_smul, Hyp.val_mk, neg_neg])
  · rw [mul_smul, boost_inv_smul]
    exact Hyp.ext (by rw [flip_smul, Hyp.val_zero, neg_zero])

/-! ### Radial functions -/

/-- A function on the group that depends only on the norm of the first entry. -/
def IsRadial (f : hypGroup ℍ[ℝ] n → ℝ) : Prop :=
  ∀ g g' : hypGroup ℍ[ℝ] n, ‖g.1.1 0 0‖ = ‖g'.1.1 0 0‖ → f g = f g'

theorem IsRadial.eq_of_dist {f : hypGroup ℍ[ℝ] n → ℝ} (hf : IsRadial f) {g g' : hypGroup ℍ[ℝ] n}
    (h : dist (0 : Hyp ℍ[ℝ] n) (g • 0) = dist (0 : Hyp ℍ[ℝ] n) (g' • 0)) : f g = f g' :=
  hf g g' (by rw [norm_entry_zero_zero, norm_entry_zero_zero, h])

variable {b : ℝ → ℝ} (hb : IsProfile b)

theorem isRadial_base : IsRadial (fn (base (n := n) hb)) := fun _ _ h =>
  congrArg (fun x : ℝ => b (x ^ 2)) h

theorem isRadial_lap : IsRadial (fn (lap op (base (n := n) hb))) := fun g g' h => by
  have h1 : ‖col g 0‖ = ‖col g' 0‖ := h
  rw [fn, fn, lap_base, lap_base, sum_col_sq, sum_col_sq, h1]

theorem dist_inv_smul (a : hypGroup ℍ[ℝ] n) (x : Hyp ℍ[ℝ] n) :
    dist (0 : Hyp ℍ[ℝ] n) (a⁻¹ • x) = dist (a • (0 : Hyp ℍ[ℝ] n)) x := by
  rw [← dist_smul a, smul_inv_smul]

variable [MeasurableSpace (hypGroup ℍ[ℝ] n)] [BorelSpace (hypGroup ℍ[ℝ] n)]
  {μ : Measure (hypGroup ℍ[ℝ] n)} [μ.IsHaarMeasure] {p q : hypGroup ℍ[ℝ] n → ℝ}

/-- The convolution of two radial functions does not depend on their order. -/
theorem integral_mul_comm (hp : IsRadial p) (hq : IsRadial q) (l : hypGroup ℍ[ℝ] n) :
    ∫ k, p k * q (k⁻¹ * l) ∂μ = ∫ k, q k * p (k⁻¹ * l) ∂μ := by
  obtain ⟨j, hj, hj'⟩ := exists_swap (l • (0 : Hyp ℍ[ℝ] n))
  rw [← integral_mul_left_eq_self (fun k => p k * q (k⁻¹ * l)) j]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have h1 : p (j * k) = p (k⁻¹ * l) := hp.eq_of_dist (by
    rw [mul_smul, mul_smul, dist_inv_smul, dist_comm (k • (0 : Hyp ℍ[ℝ] n)),
      ← dist_smul j (l • (0 : Hyp ℍ[ℝ] n)), hj'])
  have h2 : q ((j * k)⁻¹ * l) = q k := hq.eq_of_dist (by
    rw [mul_smul, dist_inv_smul, mul_smul, ← hj, dist_smul, dist_comm])
  change p (j * k) * q ((j * k)⁻¹ * l) = q k * p (k⁻¹ * l)
  rw [h1, h2, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u : hypGroup ℍ[ℝ] n → E}

/-- Two averages one after the other are one average. -/
theorem conv_conv (hp : Continuous p) (hpc : HasCompactSupport p) (hq : Continuous q)
    (hqc : HasCompactSupport q) (hu : Continuous u) (g : hypGroup ℍ[ℝ] n) :
    conv μ q (conv μ p u) g = ∫ l, (∫ k, q k * p (k⁻¹ * l) ∂μ) • u (g * l) ∂μ := by
  have h1 : conv μ q (conv μ p u) g = ∫ k, ∫ l, (q k * p (k⁻¹ * l)) • u (g * l) ∂μ ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change q k • conv μ p u (g * k) = ∫ l, (q k * p (k⁻¹ * l)) • u (g * l) ∂μ
    rw [conv_mul, conv, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun l => (mul_smul _ _ _).symm)
  have hc : Continuous (Function.uncurry fun k l : hypGroup ℍ[ℝ] n =>
      (q k * p (k⁻¹ * l)) • u (g * l)) :=
    ((hq.comp continuous_fst).mul (hp.comp (continuous_fst.inv.mul continuous_snd))).smul
      (hu.comp (continuous_const.mul continuous_snd))
  have hs : HasCompactSupport (Function.uncurry fun k l : hypGroup ℍ[ℝ] n =>
      (q k * p (k⁻¹ * l)) • u (g * l)) := by
    refine HasCompactSupport.intro
      (hqc.isCompact.prod (hqc.isCompact.mul hpc.isCompact)) fun z hz => ?_
    change (q z.1 * p (z.1⁻¹ * z.2)) • u (g * z.2) = 0
    by_contra h
    have h2 := left_ne_zero_of_smul h
    have h3 := subset_tsupport q (left_ne_zero_of_mul h2)
    have h4 := subset_tsupport p (right_ne_zero_of_mul h2)
    refine hz ⟨h3, ?_⟩
    have h5 := Set.mul_mem_mul h3 h4
    rwa [mul_inv_cancel_left] at h5
  rw [h1, integral_integral_swap_of_hasCompactSupport hc hs]
  exact integral_congr_ae (ae_of_all _ fun l => integral_smul_const _ _)

/-- **Averages over radial functions commute.** -/
theorem conv_comm (hp : Continuous p) (hpc : HasCompactSupport p) (hpr : IsRadial p)
    (hq : Continuous q) (hqc : HasCompactSupport q) (hqr : IsRadial q) (hu : Continuous u)
    (g : hypGroup ℍ[ℝ] n) : conv μ q (conv μ p u) g = conv μ p (conv μ q u) g := by
  rw [conv_conv hp hpc hq hqc hu, conv_conv hq hqc hp hpc hu]
  exact integral_congr_ae (ae_of_all _ fun l => by
    change (∫ k, q k * p (k⁻¹ * l) ∂μ) • u (g * l) = (∫ k, p k * q (k⁻¹ * l) ∂μ) • u (g * l)
    rw [integral_mul_comm hqr hpr])

end HyperbolicLatticeCouplings.Lib.Taut.Lr
