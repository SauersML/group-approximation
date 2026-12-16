import GroupApproximation.TwoTapes.Hotel.CountDouble
import GroupApproximation.TwoTapes.Cheap.Ramps

/-!
# Functions of the distance from `1`

For a unitary matrix `u` let `gap u = (u - 1)ᴴ * (u - 1)`.  This is a Hermitian matrix with eigenvalues in `[0, 4]`, the
squares of the distances of the eigenvalues of `u` from `1`.  For a function `f` on `[0, 4]` the matrix `loc u f` has the same
eigenvectors as `gap u` and the eigenvalues `f y`.

* `fn V y f`: the matrix with the eigenvectors `V` and the eigenvalues `f (y i)`; sums, products, lengths, norms;
* `fn_comm`: if `u` nearly carries one Hermitian matrix to another, then it nearly carries `f` of the one to `f` of the other,
  for every continuous `f`, with an error that depends only on the first error and on `f`;
* `late_loc_comm`: if `g` commutes with `c`, then in good models the matrix of `g` nearly commutes with `loc c f`;
* `late_loc_dbl`: if `c * τ = τ * c²`, then the matrix of `τ` nearly carries `loc c f` to `loc c (f ∘ dbl)`, where
  `dbl y = y * (4 - y)`; for if `y = |w - 1|²` with `|w| = 1`, then `|w² - 1|² = dbl y`.
-/

open Filter Matrix
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Cheap

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Norms of matrices -/

section Norms

variable {d : ℕ}

theorem nmul_le {X Y : Mat d} {a b : ℝ} (h1 : ‖X‖ ≤ a) (h2 : ‖Y‖ ≤ b) : ‖X * Y‖ ≤ a * b :=
  (norm_mul_le X Y).trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))

theorem nadd3_le (X Y Z : Mat d) : ‖X + Y + Z‖ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

theorem norm_coe_le (u : UMat d) : ‖(u : Mat d)‖ ≤ 1 :=
  Lamps.norm_le_of_fsq zero_le_one fun Y => by rw [Lamps.fsq_unit_mul, one_pow, one_mul]

theorem norm_star_le (u : UMat d) : ‖(u : Mat d)ᴴ‖ ≤ 1 := norm_coe_le u⁻¹

theorem star_mul_cancel (u : UMat d) (X : Mat d) : (u : Mat d)ᴴ * ((u : Mat d) * X) = X := by
  rw [← Matrix.mul_assoc, coe_conjTranspose_mul, Matrix.one_mul]

theorem mul_star_cancel (u : UMat d) (X : Mat d) : (u : Mat d) * ((u : Mat d)ᴴ * X) = X := by
  rw [← Matrix.mul_assoc, coe_mul_conjTranspose, Matrix.one_mul]

theorem mnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Mat d) : mnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mnorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mnorm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mnorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem mnorm_mul_star (v : Mat d) (g : UMat d) : mnorm (v * (g : Mat d)ᴴ) = mnorm v :=
  mnorm_mul_unitary v g⁻¹

/-- A factor `m` in front of a conjugation. -/
theorem mnorm_fac_conj_le (m m' : Mat d) (g : UMat d) (v : Mat d) :
    mnorm (m * conjLin g v - conjLin g (m' * v)) ≤ ‖m * (g : Mat d) - (g : Mat d) * m'‖ * mnorm v := by
  have e : m * conjLin g v - conjLin g (m' * v) = (m * (g : Mat d) - (g : Mat d) * m') * (v * (g : Mat d)ᴴ) := by
    show m * ((g : Mat d) * v * (g : Mat d)ᴴ) - (g : Mat d) * (m' * v) * (g : Mat d)ᴴ = _
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
  have h := mnorm_norm_mul_le (m * (g : Mat d) - (g : Mat d) * m') (v * (g : Mat d)ᴴ)
  rw [mnorm_mul_star] at h
  rw [e]
  exact h

/-- A factor `m` in front of another factor. -/
theorem mnorm_fac_mul_le (m m' g v : Mat d) :
    mnorm (m * (g * v) - g * (m' * v)) ≤ ‖m * g - g * m'‖ * mnorm v := by
  have e : m * (g * v) - g * (m' * v) = (m * g - g * m') * v := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
  rw [e]
  exact mnorm_norm_mul_le _ _

/-- A factor `m` in front of a combination of conjugations. -/
theorem mnorm_fac_avg_le {G : Type} [Group G] (φ : G → UMat d) (a : MonoidAlgebra ℝ G) (m : Mat d) {ε : ℝ}
    (h : ∀ g ∈ a.coeff.support, ‖m * (φ g : Mat d) - (φ g : Mat d) * m‖ ≤ ε) (v : Mat d) :
    mnorm (m * avgLin φ a v - avgLin φ a (m * v)) ≤ wt a * (ε * mnorm v) := by
  have e : m * avgLin φ a v - avgLin φ a (m * v)
      = ∑ g ∈ a.coeff.support, ((a.coeff g : ℝ) : ℂ) • (m * conjLin (φ g) v - conjLin (φ g) (m * v)) := by
    rw [avgLin, LinearMap.sum_apply, LinearMap.sum_apply, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Matrix.mul_smul, smul_sub]
  rw [e, wt, Finset.sum_mul]
  refine (mnorm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
  rw [mnorm_csmul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((mnorm_fac_conj_le m m (φ g) v).trans
    (mul_le_mul_of_nonneg_right (h g hg) (mnorm_nonneg _))) (abs_nonneg _)

end Norms

/-! ### Matrices with given eigenvectors -/

section Fn

variable {d : ℕ}

/-- The matrix with the eigenvectors `V` and the eigenvalues `f (y i)`. -/
def fn (V : UMat d) (y : Fin d → ℝ) (f : ℝ → ℝ) : Mat d :=
  (V : Mat d) * diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ

variable (V : UMat d) (y : Fin d → ℝ)

theorem fn_congr {f g : ℝ → ℝ} (h : ∀ i, f (y i) = g (y i)) : fn V y f = fn V y g := by
  have h1 : (fun i => ((f (y i) : ℝ) : ℂ)) = fun i => ((g (y i) : ℝ) : ℂ) := funext fun i => by rw [h i]
  show (V : Mat d) * diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
    = (V : Mat d) * diagonal (fun i => ((g (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
  rw [h1]

theorem fn_const (a : ℝ) : fn V y (fun _ => a) = ((a : ℝ) : ℂ) • (1 : Mat d) := by
  show (V : Mat d) * diagonal (fun _ => ((a : ℝ) : ℂ)) * (V : Mat d)ᴴ = _
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, coe_mul_conjTranspose]

theorem fn_one : fn V y (fun _ => 1) = 1 := by rw [fn_const, Complex.ofReal_one, one_smul]

theorem fn_zero {f : ℝ → ℝ} (h : ∀ i, f (y i) = 0) : fn V y f = 0 := by
  rw [fn_congr V y (g := fun _ => 0) h, fn_const, Complex.ofReal_zero, zero_smul]

theorem fn_mul (f g : ℝ → ℝ) : fn V y f * fn V y g = fn V y fun t => f t * g t := by
  show (V : Mat d) * diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
      * ((V : Mat d) * diagonal (fun i => ((g (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ)
    = (V : Mat d) * diagonal (fun i => ((f (y i) * g (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
  have h1 : diagonal (fun i => ((f (y i) * g (y i) : ℝ) : ℂ))
      = diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * diagonal (fun i => ((g (y i) : ℝ) : ℂ)) := by
    rw [diagonal_mul_diagonal]
    simp only [Complex.ofReal_mul]
  rw [h1]
  simp only [Matrix.mul_assoc, star_mul_cancel]

theorem fn_add (f g : ℝ → ℝ) : fn V y f + fn V y g = fn V y fun t => f t + g t := by
  show (V : Mat d) * diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
      + (V : Mat d) * diagonal (fun i => ((g (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
    = (V : Mat d) * diagonal (fun i => ((f (y i) + g (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
  have h1 : diagonal (fun i => ((f (y i) + g (y i) : ℝ) : ℂ))
      = diagonal (fun i => ((f (y i) : ℝ) : ℂ)) + diagonal (fun i => ((g (y i) : ℝ) : ℂ)) := by
    rw [diagonal_add]
    simp only [Complex.ofReal_add]
  rw [h1, Matrix.mul_add, Matrix.add_mul]

theorem fn_sub (f g : ℝ → ℝ) : fn V y f - fn V y g = fn V y fun t => f t - g t := by
  show (V : Mat d) * diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
      - (V : Mat d) * diagonal (fun i => ((g (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
    = (V : Mat d) * diagonal (fun i => ((f (y i) - g (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
  have h1 : diagonal (fun i => ((f (y i) - g (y i) : ℝ) : ℂ))
      = diagonal (fun i => ((f (y i) : ℝ) : ℂ)) - diagonal (fun i => ((g (y i) : ℝ) : ℂ)) := by
    rw [diagonal_sub]
    simp only [Complex.ofReal_sub]
  rw [h1, Matrix.mul_sub, Matrix.sub_mul]

theorem fn_star (f : ℝ → ℝ) : (fn V y f)ᴴ = fn V y f := by
  show ((V : Mat d) * diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ)ᴴ
    = (V : Mat d) * diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ
  have h1 : (diagonal (fun i => ((f (y i) : ℝ) : ℂ)))ᴴ = diagonal (fun i => ((f (y i) : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h1, Matrix.mul_assoc]

/-! ### Lengths and norms -/

theorem fsq_fn_mul {m : Type} [Fintype m] (f : ℝ → ℝ) (Y : Matrix (Fin d) m ℂ) :
    fsq (fn V y f * Y) = ∑ i, f (y i) ^ 2 * ∑ j, ‖((V : Mat d)ᴴ * Y) i j‖ ^ 2 := by
  have e : fn V y f * Y
      = (V : Mat d) * (diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * ((V : Mat d)ᴴ * Y)) := by
    show (V : Mat d) * diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ * Y = _
    simp only [Matrix.mul_assoc]
  rw [e, Lamps.fsq_unit_mul, fsq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem fsq_eq_sum {m : Type} [Fintype m] (Y : Matrix (Fin d) m ℂ) :
    fsq Y = ∑ i, ∑ j, ‖((V : Mat d)ᴴ * Y) i j‖ ^ 2 := by
  rw [← Lamps.fsq_star_mul V Y, fsq]

theorem norm_fn_le {f : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ i, |f (y i)| ≤ κ) : ‖fn V y f‖ ≤ κ := by
  refine Lamps.norm_le_of_fsq hκ fun Y => ?_
  rw [fsq_fn_mul, fsq_eq_sum V Y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- The eigenvalues are at most the norm. -/
theorem abs_le_norm_fn (f : ℝ → ℝ) (i₀ : Fin d) : |f (y i₀)| ≤ ‖fn V y f‖ := by
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin d) Unit ℂ, ∀ i j, E i j = if i = i₀ then 1 else 0 :=
    ⟨Matrix.of fun i _ => if i = i₀ then 1 else 0, fun _ _ => rfl⟩
  have h := Lamps.fsq_mul_le_norm (fn V y f) ((V : Mat d) * E)
  have e0 : (V : Mat d)ᴴ * ((V : Mat d) * E) = E := by
    rw [← Matrix.mul_assoc, coe_conjTranspose_mul, Matrix.one_mul]
  have e1 : ∀ i, ∑ j : Unit, ‖E i j‖ ^ 2 = if i = i₀ then 1 else 0 := fun i => by
    rw [Finset.univ_unique, Finset.sum_singleton, hE]
    split_ifs
    · rw [norm_one, one_pow]
    · rw [norm_zero, zero_pow two_ne_zero]
  rw [fsq_fn_mul, e0, Lamps.fsq_unit_mul, fsq] at h
  simp only [e1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact abs_le_of_sq_le_sq h (norm_nonneg _)

/-- The part of `v` in the direction of the `i`-th eigenvector. -/
def wgt (v : Mat d) (i : Fin d) : ℝ := (∑ j, ‖((V : Mat d)ᴴ * v) i j‖ ^ 2) / d

theorem wgt_nonneg (v : Mat d) (i : Fin d) : 0 ≤ wgt V v i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem msq_fn_mul (f : ℝ → ℝ) (v : Mat d) : msq (fn V y f * v) = ∑ i, f (y i) ^ 2 * wgt V v i := by
  have h := fsq_fn_mul V y f v
  show fsq (fn V y f * v) / (d : ℝ) = _
  rw [h, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [wgt, mul_div_assoc]

theorem msq_eq_sum (v : Mat d) : msq v = ∑ i, wgt V v i := by
  have h := fsq_eq_sum V v
  show fsq v / (d : ℝ) = _
  rw [h, Finset.sum_div]
  rfl

theorem mnorm_fn_mul_le {f : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ i, |f (y i)| ≤ κ) (v : Mat d) :
    mnorm (fn V y f * v) ≤ κ * mnorm v :=
  (mnorm_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_fn_le V y hκ h) (mnorm_nonneg _))

theorem msq_fn (f : ℝ → ℝ) : msq (fn V y f) = ∑ i, f (y i) ^ 2 * wgt V 1 i := by
  rw [← msq_fn_mul, Matrix.mul_one]

/-- What is a square has eigenvalues at least `0`. -/
theorem nonneg_of_gram {X : Mat d} {f : ℝ → ℝ} (h : Xᴴ * X = fn V y f) (i : Fin d) : 0 ≤ f (y i) := by
  have h1 : (X * (V : Mat d))ᴴ * (X * (V : Mat d)) = diagonal (fun i => ((f (y i) : ℝ) : ℂ)) := by
    have e : (X * (V : Mat d))ᴴ * (X * (V : Mat d)) = (V : Mat d)ᴴ * (Xᴴ * X) * (V : Mat d) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [e, h]
    show (V : Mat d)ᴴ * ((V : Mat d) * diagonal (fun i => ((f (y i) : ℝ) : ℂ)) * (V : Mat d)ᴴ) * (V : Mat d) = _
    simp only [Matrix.mul_assoc, star_mul_cancel, coe_conjTranspose_mul, Matrix.mul_one]
  have h2 := congrArg Complex.re (congrFun (congrFun h1 i) i)
  rw [diagonal_apply_eq, Complex.ofReal_re, Matrix.mul_apply, Complex.re_sum] at h2
  rw [← h2]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

end Fn

/-! ### Continuous functions of nearly equal matrices -/

section Comm

/-- `u` carries `fn V y f` to `fn W z f` up to `C δ`, if it carries `fn V y id` to `fn W z id` up to `δ`. -/
def Carries (f : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ (d : ℕ) (V W : UMat d) (y z : Fin d → ℝ), (∀ i, y i ∈ Set.Icc (0 : ℝ) 4) → (∀ i, z i ∈ Set.Icc (0 : ℝ) 4) →
    ∀ (u : Mat d) (δ : ℝ), 0 ≤ δ → ‖u‖ ≤ 1 → ‖fn V y (fun t => t) * u - u * fn W z (fun t => t)‖ ≤ δ →
      ‖fn V y f * u - u * fn W z f‖ ≤ C * δ

theorem carries_pow (n : ℕ) : ∃ C, 0 ≤ C ∧ Carries (fun t => t ^ n) C := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun d V W y z _ _ u δ _ _ _ => ?_⟩
    simp only [pow_zero, fn_one, Matrix.one_mul, Matrix.mul_one, sub_self, norm_zero, zero_mul, le_refl]
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨4 ^ n + C * 4, by positivity, fun d V W y z hy hz u δ hδ hu h1 => ?_⟩
    have e1 : fn V y (fun t => t ^ (n + 1)) = fn V y (fun t => t ^ n) * fn V y (fun t => t) := by
      rw [fn_mul]
      exact fn_congr V y fun i => pow_succ _ _
    have e2 : fn W z (fun t => t ^ (n + 1)) = fn W z (fun t => t ^ n) * fn W z (fun t => t) := by
      rw [fn_mul]
      exact fn_congr W z fun i => pow_succ _ _
    have e : fn V y (fun t => t ^ (n + 1)) * u - u * fn W z (fun t => t ^ (n + 1))
        = fn V y (fun t => t ^ n) * (fn V y (fun t => t) * u - u * fn W z (fun t => t))
          + (fn V y (fun t => t ^ n) * u - u * fn W z (fun t => t ^ n)) * fn W z (fun t => t) := by
      rw [e1, e2]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    have n1 : ‖fn V y (fun t => t ^ n)‖ ≤ 4 ^ n := norm_fn_le V y (by positivity) fun i => by
      rw [abs_of_nonneg (pow_nonneg (hy i).1 n)]
      exact pow_le_pow_left₀ (hy i).1 (hy i).2 n
    have n2 : ‖fn W z (fun t => t)‖ ≤ 4 := norm_fn_le W z (by norm_num) fun i => by
      rw [abs_of_nonneg (hz i).1]
      exact (hz i).2
    have h2 := h d V W y z hy hz u δ hδ hu h1
    rw [e]
    calc _ ≤ 4 ^ n * δ + C * δ * 4 := (norm_add_le _ _).trans (add_le_add (nmul_le n1 h1) (nmul_le h2 n2))
      _ = (4 ^ n + C * 4) * δ := by ring

theorem carries_poly (p : Polynomial ℝ) : ∃ C, 0 ≤ C ∧ Carries (fun t => p.eval t) C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C₁, hC₁, h₁⟩ := hp
    obtain ⟨C₂, hC₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, by positivity, fun d V W y z hy hz u δ hδ hu h => ?_⟩
    have e : fn V y (fun t => (p + q).eval t) * u - u * fn W z (fun t => (p + q).eval t)
        = (fn V y (fun t => p.eval t) * u - u * fn W z (fun t => p.eval t))
          + (fn V y (fun t => q.eval t) * u - u * fn W z (fun t => q.eval t)) := by
      simp only [Polynomial.eval_add, ← fn_add, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ d V W y z hy hz u δ hδ hu h) (h₂ d V W y z hy hz u δ hδ hu h))
  | monomial n a =>
    obtain ⟨C, hC, h⟩ := carries_pow n
    refine ⟨|a| * C, by positivity, fun d V W y z hy hz u δ hδ hu h1 => ?_⟩
    have e1 : fn V y (fun t => (Polynomial.monomial n a).eval t) = ((a : ℝ) : ℂ) • fn V y (fun t => t ^ n) := by
      simp only [Polynomial.eval_monomial]
      rw [← fn_mul V y (fun _ => a) (fun t => t ^ n), fn_const, Matrix.smul_mul, Matrix.one_mul]
    have e2 : fn W z (fun t => (Polynomial.monomial n a).eval t) = ((a : ℝ) : ℂ) • fn W z (fun t => t ^ n) := by
      simp only [Polynomial.eval_monomial]
      rw [← fn_mul W z (fun _ => a) (fun t => t ^ n), fn_const, Matrix.smul_mul, Matrix.one_mul]
    rw [e1, e2, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h d V W y z hy hz u δ hδ hu h1) (abs_nonneg a)

/-- **Continuous functions of nearly equal matrices are nearly equal**, uniformly in the size. -/
theorem fn_comm {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 4)) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (d : ℕ) (V W : UMat d) (y z : Fin d → ℝ), (∀ i, y i ∈ Set.Icc (0 : ℝ) 4) → (∀ i, z i ∈ Set.Icc (0 : ℝ) 4) →
      ∀ u : Mat d, ‖u‖ ≤ 1 → ‖fn V y (fun t => t) * u - u * fn W z (fun t => t)‖ ≤ δ →
        ‖fn V y f * u - u * fn W z f‖ ≤ ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 4 f hf (ε / 4) (by positivity)
  obtain ⟨C, hC, h⟩ := carries_poly p
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (2 * (C + 1)) = ε :=
    ⟨ε / (2 * (C + 1)), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  refine ⟨δ, hδ, fun d V W y z hy hz u hu h1 => ?_⟩
  have near : ∀ (V : UMat d) (y : Fin d → ℝ), (∀ i, y i ∈ Set.Icc (0 : ℝ) 4) →
      ‖fn V y f - fn V y (fun t => p.eval t)‖ ≤ ε / 4 := fun V y hy => by
    rw [fn_sub]
    refine norm_fn_le V y (by positivity) fun i => ?_
    rw [abs_sub_comm]
    exact (hp _ (hy i)).le
  have e : fn V y f * u - u * fn W z f
      = (fn V y f - fn V y (fun t => p.eval t)) * u
        + (fn V y (fun t => p.eval t) * u - u * fn W z (fun t => p.eval t))
        + -(u * (fn W z f - fn W z (fun t => p.eval t))) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have h2 := h d V W y z hy hz u _ hδ.le hu h1
  have h3 : C * δ ≤ ε / 2 := by linarith
  have h5 := nmul_le (near V y hy) hu
  have h6 := nmul_le hu (near W z hz)
  rw [e]
  refine (nadd3_le _ _ _).trans ?_
  rw [norm_neg]
  linarith

end Comm

/-! ### The distance of a unitary matrix from `1` -/

section Gap

variable {d : ℕ}

/-- The square of the distance from `1`, as a matrix. -/
def gap (u : UMat d) : Mat d := ((u : Mat d) - 1)ᴴ * ((u : Mat d) - 1)

theorem gap_eq (u : UMat d) : gap u = 1 + 1 - (u : Mat d) - (u : Mat d)ᴴ := by
  simp only [gap, conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, coe_conjTranspose_mul,
    Matrix.mul_one, Matrix.one_mul]
  abel

/-- What is left of `4`. -/
theorem fn_four_sub {u V : UMat d} {y : Fin d → ℝ} (h : gap u = fn V y fun t => t) :
    fn V y (fun t => 4 - t) = 1 + 1 + (u : Mat d) + (u : Mat d)ᴴ := by
  have h4 : ((4 : ℝ) : ℂ) • (1 : Mat d) = 1 + 1 + 1 + 1 := by
    rw [show ((4 : ℝ) : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  rw [← fn_sub V y (fun _ => 4) (fun t => t), fn_const, ← h, gap_eq, h4]
  abel

theorem exists_axes (u : UMat d) : ∃ (V : UMat d) (y : Fin d → ℝ), gap u = fn V y (fun t => t) ∧
    ∀ i, y i ∈ Set.Icc (0 : ℝ) 4 := by
  have hH := isHermitian_conjTranspose_mul_self ((u : Mat d) - 1)
  obtain ⟨V, hV⟩ : ∃ V : UMat d, V = hH.eigenvectorUnitary := ⟨_, rfl⟩
  have h : gap u = (V : Mat d) * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (V : Mat d)ᴴ := by
    rw [hV]
    exact hH.spectral_theorem
  have h1 : gap u = fn V hH.eigenvalues fun t => t := h
  refine ⟨V, hH.eigenvalues, h1, fun i => ⟨nonneg_of_gram V hH.eigenvalues (f := fun t => t) h1 i, ?_⟩⟩
  have h2 : ((u : Mat d) + 1)ᴴ * ((u : Mat d) + 1) = fn V hH.eigenvalues fun t => 4 - t := by
    rw [fn_four_sub h1]
    simp only [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, coe_conjTranspose_mul,
      Matrix.mul_one, Matrix.one_mul]
    abel
  have h3 := nonneg_of_gram V hH.eigenvalues (f := fun t => 4 - t) h2 i
  linarith

/-- Eigenvectors of `gap u`. -/
def axes (u : UMat d) : UMat d := (exists_axes u).choose

/-- The eigenvalues of `gap u`. -/
def pos (u : UMat d) : Fin d → ℝ := (exists_axes u).choose_spec.choose

theorem gap_eq_fn (u : UMat d) : gap u = fn (axes u) (pos u) fun t => t := (exists_axes u).choose_spec.choose_spec.1

theorem pos_mem (u : UMat d) (i : Fin d) : pos u i ∈ Set.Icc (0 : ℝ) 4 := (exists_axes u).choose_spec.choose_spec.2 i

/-- The function `f` of the matrix `gap u`. -/
def loc (u : UMat d) (f : ℝ → ℝ) : Mat d := fn (axes u) (pos u) f

/-- `|(u - 1) Y|²`, in terms of the eigenvalues. -/
theorem fsq_sub_one_mul {m : Type} [Fintype m] (u : UMat d) (Y : Matrix (Fin d) m ℂ) :
    fsq (((u : Mat d) - 1) * Y) = ∑ i, pos u i * ∑ j, ‖((axes u : Mat d)ᴴ * Y) i j‖ ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = fn (axes u) (pos u) fun t => √t := ⟨_, rfl⟩
  have e1 : ((u : Mat d) - 1)ᴴ * ((u : Mat d) - 1) = r * r := by
    have h1 : gap u = r * r := by
      rw [gap_eq_fn, hr, fn_mul]
      exact fn_congr _ _ fun i => (Real.mul_self_sqrt (pos_mem u i).1).symm
    exact h1
  have e2 : rᴴ = r := by rw [hr, fn_star]
  have e3 : fsq (((u : Mat d) - 1) * Y) = fsq (r * Y) := by
    rw [fsq_eq_ip, ip_mul_left, ← Matrix.mul_assoc, e1, fsq_eq_ip, ip_mul_left, e2, Matrix.mul_assoc]
  rw [e3, hr, fsq_fn_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.sq_sqrt (pos_mem u i).1]

theorem msq_sub_one_mul (u : UMat d) (v : Mat d) :
    msq (((u : Mat d) - 1) * v) = ∑ i, pos u i * wgt (axes u) v i := by
  have h := fsq_sub_one_mul u v
  show fsq (((u : Mat d) - 1) * v) / (d : ℝ) = _
  rw [h, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [wgt, mul_div_assoc]

/-- If all eigenvalues of `gap u` are at most `κ`, then `u` is close to `1`. -/
theorem norm_sub_one_le {u : UMat d} {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ i, pos u i ≤ κ) : ‖(u : Mat d) - 1‖ ≤ √κ := by
  refine Lamps.norm_le_of_fsq (Real.sqrt_nonneg _) fun Y => ?_
  rw [fsq_sub_one_mul, Real.sq_sqrt hκ, fsq_eq_sum (axes u) Y, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem norm_gap_comm_le (u w : UMat d) : ‖gap u * (w : Mat d) - (w : Mat d) * gap u‖
    ≤ 2 * ‖(w : Mat d) * (u : Mat d) - (u : Mat d) * (w : Mat d)‖ := by
  obtain ⟨E, hE⟩ : ∃ E : Mat d, E = (w : Mat d) * (u : Mat d) - (u : Mat d) * (w : Mat d) := ⟨_, rfl⟩
  have e : gap u * (w : Mat d) - (w : Mat d) * gap u = E - (u : Mat d)ᴴ * E * (u : Mat d)ᴴ := by
    rw [gap_eq, hE]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, star_mul_cancel, coe_mul_conjTranspose]
    abel
  have h := nmul_le (nmul_le (norm_star_le u) le_rfl) (norm_star_le u) (X := (u : Mat d)ᴴ * E)
  rw [← hE, e]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- The square of the distance of `u * u` from `1`. -/
theorem fn_dbl {u V : UMat d} {y : Fin d → ℝ} (h : gap u = fn V y fun t => t) :
    fn V y dbl = 1 + 1 - (u : Mat d) * (u : Mat d) - (u : Mat d)ᴴ * (u : Mat d)ᴴ := by
  have e : fn V y dbl = fn V y (fun t => t) * fn V y (fun t => 4 - t) := (fn_mul V y (fun t => t) fun t => 4 - t).symm
  rw [e, ← h, fn_four_sub h, gap_eq]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, coe_mul_conjTranspose,
    coe_conjTranspose_mul]
  abel

theorem norm_gap_dbl_le (u w : UMat d) : ‖gap u * (w : Mat d) - (w : Mat d) * loc u dbl‖
    ≤ 2 * ‖(u : Mat d) * (w : Mat d) - (w : Mat d) * ((u : Mat d) * (u : Mat d))‖ := by
  obtain ⟨E, hE⟩ : ∃ E : Mat d, E = (u : Mat d) * (w : Mat d) - (w : Mat d) * ((u : Mat d) * (u : Mat d)) := ⟨_, rfl⟩
  have e : gap u * (w : Mat d) - (w : Mat d) * loc u dbl = (u : Mat d)ᴴ * E * ((u : Mat d)ᴴ * (u : Mat d)ᴴ) - E := by
    rw [loc, fn_dbl (gap_eq_fn u), gap_eq, hE]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, star_mul_cancel, mul_star_cancel, coe_mul_conjTranspose]
    abel
  have h := nmul_le (nmul_le (norm_star_le u) le_rfl) (nmul_le (norm_star_le u) (norm_star_le u))
    (X := (u : Mat d)ᴴ * E)
  rw [← hE, e]
  refine (norm_sub_le _ _).trans ?_
  linarith

end Gap

/-! ### Good models -/

section Late

variable {G : Type} [Group G]

/-- What commutes with `c` nearly commutes with every continuous function of the distance of `c` from `1`. -/
theorem late_loc_comm {c g : G} (hc : Commute g c) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 4)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in lateOp G, ‖loc (M.2 c) f * (M.2 g : Mat M.1) - (M.2 g : Mat M.1) * loc (M.2 c) f‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := fn_comm hf hε
  filter_upwards [lateOp_commute hc (half_pos hδ)] with M hM
  refine h M.1 (axes (M.2 c)) (axes (M.2 c)) (pos (M.2 c)) (pos (M.2 c)) (pos_mem _) (pos_mem _) (M.2 g : Mat M.1)
    (norm_coe_le _) ?_
  rw [← gap_eq_fn]
  refine (norm_gap_comm_le (M.2 c) (M.2 g)).trans ?_
  linarith

/-- An equation between products passes to the matrices, nearly. -/
theorem late_mul_eq {a b e f g : G} (h : a * b = e * (f * g)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G,
    ‖(M.2 a : Mat M.1) * (M.2 b : Mat M.1) - (M.2 e : Mat M.1) * ((M.2 f : Mat M.1) * (M.2 g : Mat M.1))‖ ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  filter_upwards [lateOp_mul a b h3, lateOp_mul e (f * g) h3, lateOp_mul f g h3] with M h1 h2 h4
  rw [h, norm_sub_rev] at h1
  have h5 := nmul_le (norm_coe_le (M.2 e)) h4
  have key : (M.2 a : Mat M.1) * (M.2 b : Mat M.1) - (M.2 e : Mat M.1) * ((M.2 f : Mat M.1) * (M.2 g : Mat M.1))
      = ((M.2 a : Mat M.1) * (M.2 b : Mat M.1) - (M.2 (e * (f * g)) : Mat M.1))
        + ((M.2 (e * (f * g)) : Mat M.1) - (M.2 e : Mat M.1) * (M.2 (f * g) : Mat M.1))
        + (M.2 e : Mat M.1) * ((M.2 (f * g) : Mat M.1) - (M.2 f : Mat M.1) * (M.2 g : Mat M.1)) := by
    rw [Matrix.mul_sub]
    abel
  rw [key]
  refine (nadd3_le _ _ _).trans ?_
  linarith

theorem late_gap_dbl {c τ : G} (h : c * τ = τ * (c * c)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G,
    ‖gap (M.2 c) * (M.2 τ : Mat M.1) - (M.2 τ : Mat M.1) * loc (M.2 c) dbl‖ ≤ ε := by
  filter_upwards [late_mul_eq h (half_pos hε)] with M hM
  refine (norm_gap_dbl_le (M.2 c) (M.2 τ)).trans ?_
  linarith

/-- **The doubling.**  If `c * τ = τ * c²`, then `τ` nearly carries `f` of the distance of `c` from `1` to `f` of the distance
of `c²` from `1`. -/
theorem late_loc_dbl {c τ : G} (h : c * τ = τ * (c * c)) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 4)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M in lateOp G,
      ‖loc (M.2 c) f * (M.2 τ : Mat M.1) - (M.2 τ : Mat M.1) * loc (M.2 c) (fun t => f (dbl t))‖ ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := fn_comm hf hε
  filter_upwards [late_gap_dbl h hδ] with M hM
  refine h1 M.1 (axes (M.2 c)) (axes (M.2 c)) (pos (M.2 c)) (fun i => dbl (pos (M.2 c) i)) (pos_mem _)
    (fun i => dbl_mem (pos_mem _ i)) (M.2 τ : Mat M.1) (norm_coe_le _) ?_
  rw [← gap_eq_fn]
  exact hM

end Late

end

end GroupApproximation.TwoTapes.Cheap
