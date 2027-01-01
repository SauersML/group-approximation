/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Fredholm determinants as Fredholm's series

`fredholmDet μ K = ∑' n, (-1)^n / n! * ∫ det (K (z i) (z j))`, the determinant `det (I - K)` on
`L²(μ)`. With Hadamard's inequality the series converges absolutely as soon as
`|K x y| ≤ f x * g y` with `f * g` integrable, and it is continuous under dominated pointwise
convergence of the kernels. No trace class theory is used.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology Nat

namespace FiniteRangeExclusion.Fredholm

/-! ## Hadamard's inequality -/

/-- Hadamard: a determinant is at most the product of the Euclidean norms of the rows. -/
theorem abs_det_le_prod_norm_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, (A i j) ^ 2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust' b] at h
  have hdet : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose A]
    congr 1
  have hnorm : ∀ i, ‖v i‖ = Real.sqrt (∑ j, (A i j) ^ 2) := by
    intro i
    rw [EuclideanSpace.norm_eq]
    simp [v]
  rw [hdet] at h
  simpa only [hnorm] using h

/-- Hadamard, with a bound for every row. -/
theorem abs_det_le_of_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (h : ∀ i j, |A i j| ≤ c i) : |A.det| ≤ Real.sqrt n ^ n * ∏ i, c i := by
  refine (abs_det_le_prod_norm_row A).trans ?_
  have hrow : ∀ i, Real.sqrt (∑ j, (A i j) ^ 2) ≤ Real.sqrt n * c i := by
    intro i
    have hc : 0 ≤ c i := (abs_nonneg _).trans (h i i)
    have hsum : ∑ j, (A i j) ^ 2 ≤ n * c i ^ 2 := by
      have : ∀ j ∈ Finset.univ, (A i j) ^ 2 ≤ c i ^ 2 := fun j _ => by
        have := abs_le.1 (h i j)
        exact sq_le_sq' this.1 this.2
      simpa using Finset.sum_le_card_nsmul _ _ _ this
    calc Real.sqrt (∑ j, (A i j) ^ 2) ≤ Real.sqrt (n * c i ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * c i := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hc]
  calc ∏ i, Real.sqrt (∑ j, (A i j) ^ 2) ≤ ∏ i, Real.sqrt n * c i :=
        Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) (fun i _ => hrow i)
    _ = Real.sqrt n ^ n * ∏ i, c i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The determinant of a matrix with entries `≤ f i * g j` in absolute value. -/
theorem abs_det_le_of_abs_le_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (f g : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (h : ∀ i j, |A i j| ≤ f i * g j) :
    |A.det| ≤ Real.sqrt n ^ n * ∏ i, f i * g i := by
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i j / (f i * g j)
  have hA : A = Matrix.diagonal f * H * Matrix.diagonal g := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : f i * g j = 0
    · have : A i j = 0 := by
        have := h i j
        rw [h0] at this
        exact abs_nonpos_iff.1 this
      simp [H, this]
    · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
      simp only [H, Matrix.of_apply]
      field_simp
  have hH : |H.det| ≤ Real.sqrt n ^ n := by
    have hH1 : ∀ i j, |H i j| ≤ 1 := by
      intro i j
      have h0 : 0 ≤ f i * g j := mul_nonneg (hf i) (hg j)
      simp only [H, Matrix.of_apply, abs_div, abs_of_nonneg h0]
      exact div_le_one_of_le₀ (h i j) h0
    simpa using abs_det_le_of_abs_le H (fun _ => 1) hH1
  have hF : 0 ≤ ∏ i, f i := Finset.prod_nonneg fun i _ => hf i
  have hG : 0 ≤ ∏ i, g i := Finset.prod_nonneg fun i _ => hg i
  have hdet : A.det = (∏ i, f i) * H.det * ∏ i, g i := by
    conv_lhs => rw [hA]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  rw [hdet, abs_mul, abs_mul, abs_of_nonneg hF, abs_of_nonneg hG, Finset.prod_mul_distrib]
  calc (∏ i, f i) * |H.det| * ∏ i, g i ≤ (∏ i, f i) * Real.sqrt n ^ n * ∏ i, g i := by
        gcongr
    _ = Real.sqrt n ^ n * ((∏ i, f i) * ∏ i, g i) := by ring

/-! ## The series of Hadamard bounds -/

theorem sqrt_succ_pow_le (n : ℕ) :
    Real.sqrt (n + 1 : ℕ) ^ n ≤ 2 * Real.sqrt n ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have key : ((n + 1 : ℕ) : ℝ) ^ n ≤ 4 * (n : ℝ) ^ n := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ n * Real.exp (1 / n) := by
      have := Real.add_one_le_exp (1 / (n : ℝ))
      have h2 := mul_le_mul_of_nonneg_left this hn'.le
      have h3 : (n : ℝ) * (1 / n + 1) = ((n + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      rwa [h3] at h2
    have h4 : Real.exp (1 / n) ^ n = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp
    calc ((n + 1 : ℕ) : ℝ) ^ n ≤ (n * Real.exp (1 / n)) ^ n := by gcongr
      _ = Real.exp 1 * (n : ℝ) ^ n := by rw [mul_pow, h4, mul_comm]
      _ ≤ 4 * (n : ℝ) ^ n := by
          gcongr
          exact Real.exp_one_lt_three.le.trans (by norm_num)
  have hsq : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x ^ n) ^ 2 = x ^ n := by
    intro x hx
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hsq _ (Nat.cast_nonneg _), hsq _ (Nat.cast_nonneg _)]
  norm_num only
  exact_mod_cast key

/-- The series `∑ √n^n W^n / n!` converges. -/
theorem summable_hadamard {W : ℝ} (hW : 0 ≤ W) :
    Summable fun n : ℕ => Real.sqrt n ^ n * W ^ n / n ! := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (64 * W ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpos : ∀ m : ℕ, 0 ≤ Real.sqrt m ^ m * W ^ m / m ! := fun m => by positivity
  rw [Real.norm_of_nonneg (hpos _), Real.norm_of_nonneg (hpos _)]
  set s : ℝ := Real.sqrt (n + 1 : ℕ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = (n : ℝ) + 1 := by
    rw [hs, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  have h8 : 8 * W ≤ s := by
    have : (8 * W) ^ 2 ≤ s ^ 2 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      rw [hs2]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hs0.le two_ne_zero).1 this
  have hfac : (((n + 1)! : ℕ) : ℝ) = s ^ 2 * n ! := by
    rw [Nat.factorial_succ, hs2]
    push_cast
    ring
  have hstep : s ^ (n + 1) * W ^ (n + 1) / ((n + 1)! : ℕ) = s ^ n * (W / s) * (W ^ n / n !) := by
    rw [hfac]
    field_simp
    ring
  have hWs : W / s ≤ 1 / 8 := by
    rw [div_le_iff₀ hs0]
    linarith
  rw [hstep]
  calc s ^ n * (W / s) * (W ^ n / n !)
      ≤ (2 * Real.sqrt n ^ n) * (1 / 8) * (W ^ n / n !) := by
        have := sqrt_succ_pow_le n
        rw [← hs] at this
        gcongr
    _ ≤ 1 / 2 * (Real.sqrt n ^ n * W ^ n / n !) := by
        have := hpos n
        have e : (2 * Real.sqrt n ^ n) * (1 / 8) * (W ^ n / n !)
            = 1 / 4 * (Real.sqrt n ^ n * W ^ n / n !) := by ring
        rw [e]
        linarith

/-! ## The Fredholm determinant -/

variable {α : Type*} [MeasurableSpace α]

/-- The matrix `K (z i) (z j)`. -/
def minor (K : α → α → ℝ) {n : ℕ} (z : Fin n → α) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => K (z i) (z j)

/-- The term number `n` of Fredholm's series. -/
noncomputable def fredholmTerm (μ : Measure α) (K : α → α → ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n / n ! * ∫ z : Fin n → α, (minor K z).det ∂Measure.pi fun _ => μ

/-- The Fredholm determinant `det (I - K)` on `L²(μ)`, as Fredholm's series. -/
noncomputable def fredholmDet (μ : Measure α) (K : α → α → ℝ) : ℝ :=
  ∑' n, fredholmTerm μ K n

/-- A kernel dominated by `f x * g y` with `f * g` integrable. -/
structure Dominated (μ : Measure α) (K : α → α → ℝ) (f g : α → ℝ) : Prop where
  measurable : Measurable (Function.uncurry K)
  left_nonneg : ∀ x, 0 ≤ f x
  right_nonneg : ∀ x, 0 ≤ g x
  integrable : Integrable (fun x => f x * g x) μ
  bound : ∀ x y, |K x y| ≤ f x * g y

theorem measurable_det_minor {K : α → α → ℝ} (hK : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable fun z : Fin n → α => (minor K z).det := by
  simp only [Matrix.det_apply', minor, Matrix.of_apply]
  refine Finset.measurable_sum _ fun σ _ => Measurable.const_mul ?_ _
  refine Finset.measurable_prod _ fun i _ => ?_
  have h2 : Measurable fun z : Fin n → α => (z (σ i), z i) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact hK.comp h2

namespace Dominated

variable {μ : Measure α} {K : α → α → ℝ} {f g : α → ℝ}

theorem abs_det_le (h : Dominated μ K f g) {n : ℕ} (z : Fin n → α) :
    |(minor K z).det| ≤ Real.sqrt n ^ n * ∏ i, f (z i) * g (z i) :=
  abs_det_le_of_abs_le_mul _ (fun i => f (z i)) (fun i => g (z i)) (fun _ => h.left_nonneg _)
    (fun _ => h.right_nonneg _) (fun _ _ => h.bound _ _)

variable [SigmaFinite μ]

theorem integrable_bound (h : Dominated μ K f g) (n : ℕ) :
    Integrable (fun z : Fin n → α => Real.sqrt n ^ n * ∏ i, f (z i) * g (z i))
      (Measure.pi fun _ => μ) :=
  (Integrable.fintype_prod (f := fun _ : Fin n => fun x => f x * g x)
    (μ := fun _ => μ) fun _ => h.integrable).const_mul _

theorem integrable_det (h : Dominated μ K f g) (n : ℕ) :
    Integrable (fun z : Fin n → α => (minor K z).det) (Measure.pi fun _ => μ) :=
  (h.integrable_bound n).mono' (measurable_det_minor h.measurable n).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using h.abs_det_le z)

theorem norm_term_le (h : Dominated μ K f g) (n : ℕ) :
    ‖fredholmTerm μ K n‖ ≤ Real.sqrt n ^ n * (∫ x, f x * g x ∂μ) ^ n / n ! := by
  have h1 : ‖∫ z : Fin n → α, (minor K z).det ∂Measure.pi fun _ => μ‖
      ≤ Real.sqrt n ^ n * (∫ x, f x * g x ∂μ) ^ n := by
    refine (norm_integral_le_of_norm_le (h.integrable_bound n)
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using h.abs_det_le z)).trans_eq ?_
    rw [integral_const_mul, integral_fintype_prod_eq_pow (ι := Fin n) (fun x => f x * g x),
      Fintype.card_fin]
  rw [fredholmTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_natCast, one_div_mul_eq_div]
  gcongr

theorem integral_nonneg_bound (h : Dominated μ K f g) : 0 ≤ ∫ x, f x * g x ∂μ :=
  integral_nonneg fun x => mul_nonneg (h.left_nonneg x) (h.right_nonneg x)

/-- Fredholm's series converges absolutely. -/
theorem summable (h : Dominated μ K f g) : Summable (fredholmTerm μ K) :=
  (summable_hadamard h.integral_nonneg_bound).of_norm_bounded h.norm_term_le

end Dominated

/-- Dominated pointwise convergence of kernels gives convergence of the determinants. -/
theorem tendsto_fredholmDet {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : Measure α} [SigmaFinite μ] {K : ι → α → α → ℝ} {L : α → α → ℝ} {f g : α → ℝ}
    (hK : ∀ᶠ N in l, Dominated μ (K N) f g) (hL : Dominated μ L f g)
    (hlim : ∀ x y, Tendsto (fun N => K N x y) l (𝓝 (L x y))) :
    Tendsto (fun N => fredholmDet μ (K N)) l (𝓝 (fredholmDet μ L)) := by
  refine tendsto_tsum_of_dominated_convergence
    (summable_hadamard hL.integral_nonneg_bound) (fun n => ?_) ?_
  · refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => Real.sqrt n ^ n * ∏ i, f (z i) * g (z i)) ?_ ?_ (hL.integrable_bound n) ?_
    · filter_upwards [hK] with N hN
      exact (measurable_det_minor hN.measurable n).aestronglyMeasurable
    · filter_upwards [hK] with N hN
      exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hN.abs_det_le z
    · refine ae_of_all _ fun z => ?_
      simp only [Matrix.det_apply', minor, Matrix.of_apply]
      refine tendsto_finsetSum _ fun σ _ => Tendsto.const_mul _ ?_
      exact tendsto_finsetProd _ fun i _ => hlim _ _
  · filter_upwards [hK] with N hN n
    exact hN.norm_term_le n

end FiniteRangeExclusion.Fredholm
