import GroupApproximation.TwoTapes.Frob
import GroupApproximation.TwoTapes.Null
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Diagonal

/-!
# Where to cut the spectrum

The approximate representation lives on the part of the space where the eigenvalues `μ i` of `u* u` are above a level
`θ`.  A cut makes an error only if many eigenvalues are just below the level.

* `exists_level`: between `θ₀` and `2 θ₀` there is a level `θ` with few eigenvalues in the interval of length `θ₀ / L`
  below it;
* `gap_bound`: if `X` nearly commutes with the diagonal matrix of the `μ i`, seen through `u`, then the part of
  `diag μ * X` that leads from above the level to below the level is small.
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix TwoTapes
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ν : Type*} [Fintype ν]

/-- Between `θ₀` and `2 θ₀` there is a level with few of the numbers `μ j` just below it. -/
theorem exists_level (μ : ν → ℝ) (h0 : ∀ j, 0 ≤ μ j) {D θ₀ : ℝ} (hθ : 0 < θ₀) (hsum : ∑ j, μ j ≤ D) {L : ℕ}
    (hL : 0 < L) :
    ∃ θ, θ₀ ≤ θ ∧ θ ≤ 2 * θ₀ ∧
      ((Finset.univ.filter fun j => θ - θ₀ / L < μ j ∧ μ j ≤ θ).card : ℝ) * (θ₀ * L) ≤ D := by
  classical
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  obtain ⟨e, he⟩ : ∃ e, e = θ₀ / L := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ div_pos hθ hL'
  have heL : L * e = θ₀ := by rw [he]; exact mul_div_cancel₀ _ hL'.ne'
  -- every number is in at most one of the intervals
  have h1 : ∀ j, ∑ l ∈ Finset.range L, (if θ₀ + l * e < μ j ∧ μ j ≤ θ₀ + (l + 1) * e then θ₀ else 0) ≤ μ j := by
    intro j
    by_cases h : ∃ l ∈ Finset.range L, θ₀ + (l : ℝ) * e < μ j ∧ μ j ≤ θ₀ + ((l : ℝ) + 1) * e
    · obtain ⟨l, hl, hl1, hl2⟩ := h
      rw [Finset.sum_eq_single_of_mem l hl, if_pos ⟨hl1, hl2⟩]
      · have : 0 ≤ (l : ℝ) * e := by positivity
        linarith
      · intro k _ hk
        refine if_neg fun h2 => ?_
        rcases lt_or_gt_of_ne hk with h3 | h3
        · have h4 : (k : ℝ) + 1 ≤ l := by exact_mod_cast h3
          have h5 := mul_le_mul_of_nonneg_right h4 he0.le
          linarith [h2.2]
        · have h4 : (l : ℝ) + 1 ≤ k := by exact_mod_cast h3
          have h5 := mul_le_mul_of_nonneg_right h4 he0.le
          linarith [h2.1]
    · refine Eq.trans_le (Finset.sum_eq_zero fun l hl => ?_) (h0 j)
      exact if_neg fun h2 => h ⟨l, hl, h2⟩
  -- so one of the intervals has few of them
  by_contra hcon
  have h2 : ∀ l ∈ Finset.range L, D < (∑ j, if θ₀ + l * e < μ j ∧ μ j ≤ θ₀ + (l + 1) * e then θ₀ else 0) * L := by
    intro l hl
    by_contra h3
    refine hcon ⟨θ₀ + (l + 1) * e, ?_, ?_, ?_⟩
    · have : 0 ≤ ((l : ℝ) + 1) * e := by positivity
      linarith
    · have h4 : (l : ℝ) + 1 ≤ L := by exact_mod_cast Finset.mem_range.1 hl
      have h5 := mul_le_mul_of_nonneg_right h4 he0.le
      linarith
    · rw [← he, show θ₀ + ((l : ℝ) + 1) * e - e = θ₀ + l * e by ring]
      rw [not_lt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc] at h3
      exact h3
  have h3 : ∑ _l ∈ Finset.range L, D < ∑ l ∈ Finset.range L,
      (∑ j, if θ₀ + l * e < μ j ∧ μ j ≤ θ₀ + (l + 1) * e then θ₀ else 0) * L :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hL.ne') h2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_comm] at h3
  have h4 : ∑ j, ∑ l ∈ Finset.range L, (if θ₀ + l * e < μ j ∧ μ j ≤ θ₀ + (l + 1) * e then θ₀ else 0) ≤ D :=
    (Finset.sum_le_sum fun j _ => h1 j).trans hsum
  have h5 := mul_le_mul_of_nonneg_right h4 hL'.le
  linarith [mul_comm (L : ℝ) D]

variable [DecidableEq ν]

/-- The projection onto the part above the level. -/
def above (μ : ν → ℝ) (θ : ℝ) : Matrix ν ν ℂ := diagonal fun j => if θ < μ j then 1 else 0

/-- The inverse of `diag μ` on the part above the level. -/
def aboveInv (μ : ν → ℝ) (θ : ℝ) : Matrix ν ν ℂ := diagonal fun j => if θ < μ j then ((μ j)⁻¹ : ℝ) else 0

theorem above_mul_self (μ : ν → ℝ) (θ : ℝ) : above μ θ * above μ θ = above μ θ := by
  rw [above, diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : θ < μ j <;> simp [h]

omit [Fintype ν] in
theorem above_star (μ : ν → ℝ) (θ : ℝ) : star (above μ θ) = above μ θ := by
  rw [star_eq_conjTranspose, above, diagonal_conjTranspose]
  congr 1
  funext j
  by_cases h : θ < μ j <;> simp [h]

theorem above_mul_inv (μ : ν → ℝ) (θ : ℝ) : above μ θ * aboveInv μ θ = aboveInv μ θ := by
  rw [above, aboveInv, diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : θ < μ j <;> simp [h]

theorem diag_mul_aboveInv (μ : ν → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (diagonal fun j => (μ j : ℂ)) * aboveInv μ θ = above μ θ := by
  rw [above, aboveInv, diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : θ < μ j
  · have h1 : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hθ.trans_lt h).ne'
    simp [h, h1]
  · simp [h]

theorem aboveInv_mul_diag (μ : ν → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    aboveInv μ θ * (diagonal fun j => (μ j : ℂ)) = above μ θ := by
  rw [← diag_mul_aboveInv μ hθ, aboveInv, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext j
  exact mul_comm _ _

theorem norm_above_le (μ : ν → ℝ) (θ : ℝ) : ‖above μ θ‖ ≤ 1 := by
  rw [above, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : θ < μ j <;> simp [h]

theorem norm_aboveInv_le (μ : ν → ℝ) {θ₀ θ : ℝ} (h0 : 0 < θ₀) (hθ : θ₀ ≤ θ) : ‖aboveInv μ θ‖ ≤ θ₀⁻¹ := by
  rw [aboveInv, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 h0.le)).2 fun j => ?_
  show ‖if θ < μ j then (((μ j)⁻¹ : ℝ) : ℂ) else 0‖ ≤ θ₀⁻¹
  by_cases h : θ < μ j
  · have h1 : θ₀ ≤ μ j := hθ.trans h.le
    rw [if_pos h, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (h0.le.trans h1))]
    exact inv_anti₀ h0 h1
  · rw [if_neg h, norm_zero]
    exact inv_nonneg.2 h0.le

/-- If `u* u = diag μ`, then `u` weighs the rows with `μ`. -/
theorem fsq_mul_of_gram {ι : Type*} [Fintype ι] {u : Matrix ι ν ℂ} {μ : ν → ℝ}
    (hu : uᴴ * u = diagonal fun j => (μ j : ℂ)) {κ : Type*} [Fintype κ] (M : Matrix ν κ ℂ) :
    fsq (u * M) = ∑ i, ∑ j, μ i * ‖M i j‖ ^ 2 := by
  rw [fsq_eq_ip, ip_mul_left, ← Matrix.mul_assoc, hu, ip_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, mul_left_comm, Complex.re_ofReal_mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **The cut.**  The part of `diag μ * X` that leads from above the level `θ` to below it is small if `X` nearly
commutes with `diag μ` (seen through `u`) and if few of the `μ i` are in the interval of length `e` below `θ`. -/
theorem gap_bound {ι : Type*} [Fintype ι] {u : Matrix ι ν ℂ} {μ : ν → ℝ}
    (hu : uᴴ * u = diagonal fun j => (μ j : ℂ)) (h0 : ∀ j, 0 ≤ μ j) (h1 : ∀ j, μ j ≤ 1) {θ e : ℝ} (he : 0 < e)
    (X : Matrix ν ν ℂ) :
    fsq ((1 - above μ θ) * (diagonal fun j => (μ j : ℂ)) * X * above μ θ)
      ≤ (e ^ 2)⁻¹ * fsq (u * (((diagonal fun j => (μ j : ℂ)) * X - X * diagonal fun j => (μ j : ℂ)) * above μ θ))
        + θ ^ 2 * (‖X‖ ^ 2 * ((Finset.univ.filter fun j => θ - e < μ j ∧ μ j ≤ θ).card : ℝ)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ν → ℂ, ∀ i, m i = if θ - e < μ i ∧ μ i ≤ θ then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hmid : fsq (diagonal m) = ((Finset.univ.filter fun j => θ - e < μ j ∧ μ j ≤ θ).card : ℝ) := by
    have h2 : ∀ i, ∑ j, ‖diagonal m i j‖ ^ 2 = if θ - e < μ i ∧ μ i ≤ θ then (1 : ℝ) else 0 := by
      intro i
      have h3 : ∀ j ∈ Finset.univ, j ≠ i → ‖diagonal m i j‖ ^ 2 = 0 := fun j _ hj => by
        rw [diagonal_apply_ne' _ hj, norm_zero, zero_pow two_ne_zero]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) h3, diagonal_apply_eq, hm]
      by_cases h : θ - e < μ i ∧ μ i ≤ θ
      · simp only [if_pos h, norm_one, one_pow]
      · simp only [if_neg h, norm_zero, zero_pow two_ne_zero]
    rw [fsq, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_boole]
  have hrow : fsq (diagonal m * X) ≤ ‖X‖ ^ 2 * ((Finset.univ.filter fun j => θ - e < μ j ∧ μ j ≤ θ).card : ℝ) := by
    rw [← hmid]
    exact frobSq_mul_le_right (diagonal m) X
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrow (sq_nonneg θ)))
  rw [fsq_mul_of_gram hu, Finset.mul_sum, fsq, fsq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have e1 : ((1 - above μ θ) * (diagonal fun j => (μ j : ℂ)) * X * above μ θ) i j
      = (1 - if θ < μ i then 1 else 0) * μ i * X i j * if θ < μ j then 1 else 0 := by
    rw [above, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal, mul_diagonal, diagonal_mul]
  have e2 : (((diagonal fun j => (μ j : ℂ)) * X - X * diagonal fun j => (μ j : ℂ)) * above μ θ) i j
      = (μ i - μ j : ℝ) * X i j * if θ < μ j then 1 else 0 := by
    rw [above, mul_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Complex.ofReal_sub]
    ring
  rw [e1, e2, diagonal_mul, hm]
  have hx : 0 ≤ ‖X i j‖ ^ 2 := sq_nonneg _
  have hpos : 0 ≤ (e ^ 2)⁻¹ * (μ i * ‖((μ i - μ j : ℝ) : ℂ) * X i j * if θ < μ j then 1 else 0‖ ^ 2)
      + θ ^ 2 * ‖(if θ - e < μ i ∧ μ i ≤ θ then (1 : ℂ) else 0) * X i j‖ ^ 2 := by
    have := h0 i
    positivity
  by_cases hi : θ < μ i
  · rw [if_pos hi, sub_self, zero_mul, zero_mul, zero_mul, norm_zero, zero_pow two_ne_zero]
    exact hpos
  by_cases hj : θ < μ j
  · rw [if_neg hi, if_pos hj, sub_zero, one_mul, mul_one, mul_one, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow,
      mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hi' : μ i ≤ θ := not_lt.1 hi
    by_cases hmi : θ - e < μ i
    · rw [if_pos ⟨hmi, hi'⟩, norm_one, one_pow, one_mul]
      have h3 : μ i ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (h0 i) hi' 2
      have h4 : 0 ≤ (e ^ 2)⁻¹ * (μ i * ((μ i - μ j) ^ 2 * ‖X i j‖ ^ 2)) := by
        have := h0 i
        positivity
      linarith [mul_le_mul_of_nonneg_right h3 hx]
    · have hno : ¬(θ - e < μ i ∧ μ i ≤ θ) := fun h => hmi h.1
      rw [if_neg hno, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero, add_zero]
      have h3 : e ≤ μ j - μ i := by linarith [not_lt.1 hmi]
      have h4 : e ^ 2 ≤ (μ i - μ j) ^ 2 := by
        rw [← neg_sq (μ i - μ j), neg_sub]
        exact pow_le_pow_left₀ he.le h3 2
      have h5 : 1 ≤ (e ^ 2)⁻¹ * (μ i - μ j) ^ 2 := by
        rw [← inv_mul_cancel₀ (pow_pos he 2).ne']
        exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 (sq_nonneg e))
      have h6 : μ i ^ 2 ≤ μ i := by
        rw [sq]
        exact mul_le_of_le_one_left (h0 i) (h1 i)
      calc μ i ^ 2 * ‖X i j‖ ^ 2 ≤ μ i * ‖X i j‖ ^ 2 := mul_le_mul_of_nonneg_right h6 hx
        _ ≤ (e ^ 2)⁻¹ * (μ i - μ j) ^ 2 * (μ i * ‖X i j‖ ^ 2) :=
          le_mul_of_one_le_left (mul_nonneg (h0 i) hx) h5
        _ = (e ^ 2)⁻¹ * (μ i * ((μ i - μ j) ^ 2 * ‖X i j‖ ^ 2)) := by ring
  · rw [if_neg hj, mul_zero, norm_zero, zero_pow two_ne_zero]
    rw [if_neg hj] at hpos
    exact hpos

end

end GroupApproximation.PerfectOrGuessing
