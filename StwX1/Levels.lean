/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic

/-!
# Operators on one finite-dimensional Hilbert space

* `exists_cut`: a positive operator `S` for which `S ^ 2 - c S` is almost positive has an
  approximate projection onto its almost-kernel, with an explicit error.
* `norm_mul_le_of_sum`: a summand of `∑ y* y` is controlled by the sum.
* `norm_flip_le`: if `a b` is close to `1`, then so is `b a`. This is where finite dimension is used.
-/

@[expose] public section

set_option autoImplicit false

namespace StwX1

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The operator that is diagonal in an orthonormal basis `e`, with real entries `f`. -/
noncomputable def diagOp {k : ℕ} (e : OrthonormalBasis (Fin k) ℂ E) (f : Fin k → ℝ) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ i, ((f i : ℂ) * ⟪e i, v⟫_ℂ) • e i
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_right, smul_smul]
        congr 1
        ring }

theorem diagOp_apply {k : ℕ} (e : OrthonormalBasis (Fin k) ℂ E) (f : Fin k → ℝ) (v : E) :
    diagOp e f v = ∑ i, ((f i : ℂ) * ⟪e i, v⟫_ℂ) • e i := rfl

theorem inner_diagOp {k : ℕ} (e : OrthonormalBasis (Fin k) ℂ E) (f : Fin k → ℝ) (j : Fin k)
    (v : E) : ⟪e j, diagOp e f v⟫_ℂ = (f j : ℂ) * ⟪e j, v⟫_ℂ := by
  rw [diagOp_apply]
  exact e.orthonormal.inner_right_fintype (fun i => (f i : ℂ) * ⟪e i, v⟫_ℂ) j

theorem norm_diagOp_le {k : ℕ} (e : OrthonormalBasis (Fin k) ℂ E) (f : Fin k → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) : ‖diagOp e f‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [mul_pow, ← e.sum_sq_norm_inner_right (diagOp e f v), ← e.sum_sq_norm_inner_right v,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_diagOp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf i) 2) (sq_nonneg _)

theorem ext_basis {k : ℕ} (e : OrthonormalBasis (Fin k) ℂ E) {A B : E →L[ℂ] E}
    (h : ∀ i v, ⟪e i, A v⟫_ℂ = ⟪e i, B v⟫_ℂ) : A = B := by
  ext v
  calc A v = ∑ i, ⟪e i, A v⟫_ℂ • e i := (e.sum_repr' (A v)).symm
    _ = ∑ i, ⟪e i, B v⟫_ℂ • e i := Finset.sum_congr rfl fun i _ => by rw [h i v]
    _ = B v := e.sum_repr' (B v)

theorem re_inner_self (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

variable [CompleteSpace E]

theorem re_star_mul (y : E →L[ℂ] E) (w : E) : (⟪(star y * y) w, w⟫_ℂ).re = ‖y w‖ ^ 2 := by
  have h : ⟪(star y * y) w, w⟫_ℂ = ⟪y w, y w⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left y w (y w)
  rw [h, re_inner_self]

theorem re_sum_star_mul {m : ℕ} (y : Fin m → E →L[ℂ] E) (w : E) :
    (⟪(∑ j, star (y j) * y j) w, w⟫_ℂ).re = ∑ j, ‖y j w‖ ^ 2 := by
  rw [ContinuousLinearMap.sum_apply, sum_inner, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => re_star_mul (y j) w

/-- A summand of `∑ y* y` is controlled by the sum, after multiplication by any operator. -/
theorem norm_mul_le_of_sum {m : ℕ} (y : Fin m → E →L[ℂ] E) (P : E →L[ℂ] E) (i : Fin m) :
    ‖y i * P‖ ≤ √(‖(∑ j, star (y j) * y j) * P‖ * ‖P‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  have h1 : ‖y i (P v)‖ ^ 2 ≤ ∑ j, ‖y j (P v)‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖y j (P v)‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h3 : (⟪(∑ j, star (y j) * y j) (P v), P v⟫_ℂ).re ≤
      ‖(∑ j, star (y j) * y j) (P v)‖ * ‖P v‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h4 : ‖(∑ j, star (y j) * y j) (P v)‖ ≤ ‖(∑ j, star (y j) * y j) * P‖ * ‖v‖ :=
    ((∑ j, star (y j) * y j) * P).le_opNorm v
  have h5 : ‖P v‖ ≤ ‖P‖ * ‖v‖ := P.le_opNorm v
  have h6 : ‖y i (P v)‖ ^ 2 ≤ ‖(∑ j, star (y j) * y j) * P‖ * ‖P‖ * ‖v‖ ^ 2 := by
    calc ‖y i (P v)‖ ^ 2 ≤ ∑ j, ‖y j (P v)‖ ^ 2 := h1
      _ = (⟪(∑ j, star (y j) * y j) (P v), P v⟫_ℂ).re := (re_sum_star_mul y (P v)).symm
      _ ≤ ‖(∑ j, star (y j) * y j) (P v)‖ * ‖P v‖ := h3
      _ ≤ (‖(∑ j, star (y j) * y j) * P‖ * ‖v‖) * (‖P‖ * ‖v‖) :=
          mul_le_mul h4 h5 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖(∑ j, star (y j) * y j) * P‖ * ‖P‖ * ‖v‖ ^ 2 := by ring
  calc ‖(y i * P) v‖ ≤ √(‖(∑ j, star (y j) * y j) * P‖ * ‖P‖ * ‖v‖ ^ 2) :=
        Real.le_sqrt_of_sq_le h6
    _ = √(‖(∑ j, star (y j) * y j) * P‖ * ‖P‖) * ‖v‖ := by
        rw [Real.sqrt_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          Real.sqrt_sq (norm_nonneg v)]

/-- **Cutting the spectrum.** Let `S` be self-adjoint and positive, let `b` be positive and let
`c > 0`. There is a contraction `P`, the projection onto the eigenvectors of `S` with eigenvalue at
most `c / 2`, such that `1 - P` is a multiple of `S` with a factor of norm at most `2 / c`, and
`S P` is small when `S ^ 2 - c S` is close to `b`. -/
theorem exists_cut (S b : E →L[ℂ] E) (hS : star S = S) (hpos : ∀ w, 0 ≤ (⟪S w, w⟫_ℂ).re)
    (hb : ∀ w, 0 ≤ (⟪b w, w⟫_ℂ).re) {c : ℝ} (hc : 0 < c) :
    ∃ P F : E →L[ℂ] E, ‖P‖ ≤ 1 ∧ ‖F‖ ≤ 2 / c ∧ F * S = 1 - P ∧
      ‖S * P‖ ≤ 2 / c * ‖S * S - (c : ℂ) • S - b‖ := by
  have hsym : (S : E →ₗ[ℂ] E).IsSymmetric := by
    intro x y
    show ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ
    calc ⟪S x, y⟫_ℂ = ⟪(star S) x, y⟫_ℂ := by rw [hS]
      _ = ⟪x, S y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left S y x
  obtain ⟨k, e, l, hl⟩ : ∃ (k : ℕ) (e : OrthonormalBasis (Fin k) ℂ E) (l : Fin k → ℝ),
      ∀ i, S (e i) = (l i : ℂ) • e i :=
    ⟨_, hsym.eigenvectorBasis rfl, hsym.eigenvalues rfl,
      fun i => hsym.apply_eigenvectorBasis rfl i⟩
  have hco : ∀ i v, ⟪e i, S v⟫_ℂ = (l i : ℂ) * ⟪e i, v⟫_ℂ := by
    intro i v
    have h1 : ⟪S (e i), v⟫_ℂ = ⟪e i, S v⟫_ℂ := hsym (e i) v
    rw [← h1, hl, inner_smul_left, Complex.conj_ofReal]
  have hn : ∀ i, ‖e i‖ = 1 := fun i => e.orthonormal.1 i
  have hself : ∀ i, ⟪e i, e i⟫_ℂ = 1 := by
    intro i
    rw [inner_self_eq_norm_sq_to_K, hn]
    simp
  have hl0 : ∀ i, 0 ≤ l i := by
    intro i
    have h1 := hpos (e i)
    rwa [hl, inner_smul_left, Complex.conj_ofReal, hself, mul_one, Complex.ofReal_re] at h1
  obtain ⟨D, hD⟩ : ∃ D, D = S * S - (c : ℂ) • S - b := ⟨_, rfl⟩
  rw [← hD]
  have hquad : ∀ i, -‖D‖ ≤ l i ^ 2 - c * l i := by
    intro i
    have e1 : D (e i) = ((l i ^ 2 - c * l i : ℝ) : ℂ) • e i - b (e i) := by
      rw [hD]
      show S (S (e i)) - (c : ℂ) • S (e i) - b (e i) = _
      rw [hl, map_smul, hl]
      push_cast
      module
    have h1 : (⟪D (e i), e i⟫_ℂ).re = l i ^ 2 - c * l i - (⟪b (e i), e i⟫_ℂ).re := by
      rw [e1, inner_sub_left, inner_smul_left, Complex.conj_ofReal, hself, mul_one,
        Complex.sub_re, Complex.ofReal_re]
    have h2 : |(⟪D (e i), e i⟫_ℂ).re| ≤ ‖D‖ := by
      calc |(⟪D (e i), e i⟫_ℂ).re| ≤ ‖⟪D (e i), e i⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖D (e i)‖ * ‖e i‖ := norm_inner_le_norm _ _
        _ ≤ ‖D‖ * ‖e i‖ * ‖e i‖ :=
            mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _)
        _ = ‖D‖ := by rw [hn, mul_one, mul_one]
    have h3 := hb (e i)
    have h4 := (abs_le.mp h2).1
    linarith
  have hsmall : ∀ i, l i ≤ c / 2 → l i ≤ 2 / c * ‖D‖ := by
    intro i hi
    have h1 := hquad i
    have h2 := mul_nonneg (hl0 i) (sub_nonneg.mpr hi)
    have h3 : l i * c ≤ 2 * ‖D‖ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact h3
  have hc2 : 0 ≤ 2 / c := (div_pos two_pos hc).le
  refine ⟨diagOp e (fun i => if l i ≤ c / 2 then 1 else 0),
    diagOp e (fun i => if l i ≤ c / 2 then 0 else (l i)⁻¹), ?_, ?_, ?_, ?_⟩
  · refine norm_diagOp_le e _ zero_le_one fun i => ?_
    split_ifs <;> simp
  · refine norm_diagOp_le e _ hc2 fun i => ?_
    split_ifs with h
    · rw [abs_zero]
      exact hc2
    · rw [not_le] at h
      have h0 : 0 < l i := (half_pos hc).trans h
      rw [abs_of_pos (inv_pos.mpr h0)]
      calc (l i)⁻¹ ≤ (c / 2)⁻¹ := inv_anti₀ (half_pos hc) h.le
        _ = 2 / c := inv_div _ _
  · refine ext_basis e fun i v => ?_
    show ⟪e i, diagOp e _ (S v)⟫_ℂ = ⟪e i, v - diagOp e _ v⟫_ℂ
    rw [inner_diagOp, hco, inner_sub_right, inner_diagOp]
    split_ifs with h
    · simp
    · rw [not_le] at h
      have h0 : (l i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((half_pos hc).trans h).ne'
      rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ h0]
      simp
  · have e1 : S * diagOp e (fun i => if l i ≤ c / 2 then 1 else 0) =
        diagOp e (fun i => if l i ≤ c / 2 then l i else 0) := by
      refine ext_basis e fun i v => ?_
      show ⟪e i, S (diagOp e _ v)⟫_ℂ = _
      rw [hco, inner_diagOp, inner_diagOp]
      split_ifs <;> simp
    rw [e1]
    refine norm_diagOp_le e _ (mul_nonneg hc2 (norm_nonneg _)) fun i => ?_
    split_ifs with h
    · rw [abs_of_nonneg (hl0 i)]
      exact hsmall i h
    · rw [abs_zero]
      exact mul_nonneg hc2 (norm_nonneg _)

omit [CompleteSpace E] in
theorem mul_eq_one_flip {c b : E →L[ℂ] E} (h : c * b = 1) : b * c = 1 := by
  have h1 : (c : E →ₗ[ℂ] E) * (b : E →ₗ[ℂ] E) = 1 := by
    ext x
    exact DFunLike.congr_fun h x
  have h2 : (b : E →ₗ[ℂ] E) * (c : E →ₗ[ℂ] E) = 1 := mul_eq_one_comm.mp h1
  ext x
  exact DFunLike.congr_fun h2 x

theorem norm_one_le_one : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

/-- In finite dimension, if `a b` is close to `1` then `b a` is close to `1`. -/
theorem norm_flip_le (a b : E →L[ℂ] E) (h : ‖a * b - 1‖ ≤ 1 / 2) :
    ‖b * a - 1‖ ≤ ‖b‖ * (2 * ‖a‖) * ‖a * b - 1‖ := by
  have h1 : ‖1 - a * b‖ < 1 := by
    rw [norm_sub_rev]
    linarith
  obtain ⟨v, hv1, hv2⟩ : ∃ v : E →L[ℂ] E, v * (a * b) = 1 ∧ a * b * v = 1 := by
    have hu : ((Units.oneSub (1 - a * b) h1 : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = a * b := by
      rw [Units.val_oneSub, sub_sub_cancel]
    refine ⟨((Units.oneSub (1 - a * b) h1)⁻¹ : (E →L[ℂ] E)ˣ), ?_, ?_⟩
    · calc _ = (((Units.oneSub (1 - a * b) h1)⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) *
            ((Units.oneSub (1 - a * b) h1 : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by rw [hu]
        _ = 1 := Units.inv_mul _
    · calc _ = ((Units.oneSub (1 - a * b) h1 : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) *
            (((Units.oneSub (1 - a * b) h1)⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by rw [hu]
        _ = 1 := Units.mul_inv _
  have hv3 : ‖v‖ ≤ 2 := by
    have e1 : v = 1 - (a * b - 1) * v := by
      rw [sub_mul, hv2, one_mul, sub_sub_cancel]
    have h2 : ‖v‖ ≤ 1 + 1 / 2 * ‖v‖ := by
      calc ‖v‖ = ‖1 - (a * b - 1) * v‖ := congrArg norm e1
        _ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖(a * b - 1) * v‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 2 * ‖v‖ :=
            add_le_add norm_one_le_one
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    linarith
  have h3 : v * a * b = 1 := by rw [mul_assoc, hv1]
  have h4 : b * (v * a) = 1 := mul_eq_one_flip h3
  have h5 : b * a - 1 = b * (a * b - 1) * (v * a) := by
    calc b * a - 1 = b * a * (b * (v * a)) - b * (v * a) := by rw [h4, mul_one]
      _ = b * (a * b - 1) * (v * a) := by noncomm_ring
  calc ‖b * a - 1‖ = ‖b * (a * b - 1) * (v * a)‖ := by rw [h5]
    _ ≤ ‖b * (a * b - 1)‖ * ‖v * a‖ := norm_mul_le _ _
    _ ≤ (‖b‖ * ‖a * b - 1‖) * (2 * ‖a‖) := by
        refine mul_le_mul (norm_mul_le _ _) ?_ (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hv3 (norm_nonneg _))
    _ = ‖b‖ * (2 * ‖a‖) * ‖a * b - 1‖ := by ring

end StwX1
