import GroupApproximation.TwoTapes.Active
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Module

/-!
# Counting singular values

`svCount t A` is the number of singular values of `A` strictly above `t`, with multiplicity.  For
`t ≥ 0` it is the least rank one can subtract from `A` to leave operator norm at most `t`
(`isSmall_of_svCount_le`, `svCount_le_of_isSmall`).  In that form, `IsSmall q t A`, the bounds add up
under sums and are kept by bounded factors, so singular values never have to be sorted.
-/

namespace GroupApproximation
namespace TwoTapes

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The number of singular values of `A` strictly above `t`: the singular values are the square roots
of the eigenvalues of `A* A`. -/
def svCount (t : ℝ) (A : Matrix n n ℂ) : ℕ :=
  (Finset.univ.filter fun i ↦ t < √((isHermitian_conjTranspose_mul_self A).eigenvalues i)).card

/-- `A` is a matrix of rank at most `q` plus a matrix of norm at most `t`. -/
def IsSmall (q : ℕ) (t : ℝ) (A : Matrix n n ℂ) : Prop :=
  ∃ P E : Matrix n n ℂ, A = P + E ∧ P.rank ≤ q ∧ ‖E‖ ≤ t

theorem exists_svd_data (t : ℝ) (A : Matrix n n ℂ) :
    ∃ W ∈ Matrix.unitaryGroup n ℂ, ∃ e : n → ℝ, (∀ i, 0 ≤ e i) ∧
      Aᴴ * A = dg W (fun i ↦ (e i : ℂ)) W ∧
      svCount t A = (Finset.univ.filter fun i ↦ t < √(e i)).card :=
  ⟨_, (isHermitian_conjTranspose_mul_self A).eigenvectorUnitary.2, _,
    (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg,
    eq_dg (isHermitian_conjTranspose_mul_self A), rfl⟩

/-- Cutting off the large singular values. -/
theorem isSmall_of_svCount_le {t : ℝ} (ht : 0 ≤ t) {A : Matrix n n ℂ} {q : ℕ}
    (h : svCount t A ≤ q) : IsSmall q t A := by
  obtain ⟨W, hW, e, he0, hA, hcount⟩ := exists_svd_data t A
  let c : n → ℂ := fun i ↦ if t < √(e i) then 1 else 0
  refine ⟨A * dg W c W, A * dg W (1 - c) W, ?_, ?_, ?_⟩
  · rw [← dg_sub, dg_one hW, Matrix.mul_sub, Matrix.mul_one]
    abel
  · refine (rank_mul_le_right _ _).trans (le_trans ?_ (hcount.ge.trans h))
    unfold dg
    refine ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans ?_
    rw [rank_diagonal, Fintype.card_subtype]
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hno
    exact hi.2 (if_neg hno)
  · have h1 : star (A * dg W (1 - c) W) * (A * dg W (1 - c) W) =
        dg W (star (1 - c) * (fun i ↦ (e i : ℂ)) * (1 - c)) W := by
      calc star (A * dg W (1 - c) W) * (A * dg W (1 - c) W)
          = star (dg W (1 - c) W) * (Aᴴ * A) * dg W (1 - c) W := by
            rw [star_mul, star_eq_conjTranspose A]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hA, star_dg, dg_mul _ _ _ _ hW, dg_mul _ _ _ _ hW]
    have h2 : ‖A * dg W (1 - c) W‖ * ‖A * dg W (1 - c) W‖ ≤ t * t := by
      rw [← CStarRing.norm_star_mul_self, h1]
      refine norm_dg_le hW hW (mul_self_nonneg t) fun i ↦ ?_
      simp only [Pi.mul_apply, Pi.star_apply, Pi.sub_apply, Pi.one_apply, c]
      split_ifs with hi
      · rw [sub_self, mul_zero, norm_zero]
        exact mul_self_nonneg t
      · rw [sub_zero, star_one, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (he0 i), ← Real.mul_self_sqrt (he0 i)]
        exact mul_self_le_mul_self (Real.sqrt_nonneg _) (not_lt.mp hi)
    exact (mul_self_le_mul_self_iff (norm_nonneg _) ht).mpr h2

/-- Conversely, a matrix of rank at most `q` plus one of norm at most `t` has at most `q` singular
values above `t`. -/
theorem svCount_le_of_isSmall {t : ℝ} (ht : 0 ≤ t) {A : Matrix n n ℂ} {q : ℕ}
    (h : IsSmall q t A) : svCount t A ≤ q := by
  obtain ⟨P, E, hPE, hP, hE⟩ := h
  obtain ⟨W, hW, e, he0, hA, hcount⟩ := exists_svd_data t A
  by_contra hlt
  rw [not_le, hcount] at hlt
  let T : Finset n := Finset.univ.filter fun i ↦ t < √(e i)
  have hTmem : ∀ i, i ∈ T → t < √(e i) := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hT : q < Fintype.card T := by rw [Fintype.card_coe]; exact hlt
  -- a combination of the top singular vectors which `P` kills
  let X : Matrix n T ℂ := P * W.submatrix id (Subtype.val : T → n)
  have hX : X.rank ≤ q := (rank_mul_le_left _ _).trans hP
  obtain ⟨c, hc0, hc⟩ : ∃ c : T → ℂ, c ≠ 0 ∧ X *ᵥ c = 0 := by
    by_contra hno
    have hinj : Function.Injective X.mulVecLin := by
      refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun c hc ↦ ?_)
      by_contra hc0
      exact hno ⟨c, hc0, hc⟩
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 : X.rank = Fintype.card T := h1
    omega
  obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc0
  let C : Matrix n n ℂ := of fun i _ ↦ if h : i ∈ T then c ⟨i, h⟩ else 0
  have hCT : ∀ i j, i ∉ T → C i j = 0 := fun i j hi ↦ dif_neg hi
  have hCc : ∀ (i : T) (j : n), C i j = c i := fun i j ↦ dif_pos i.2
  have hPC : P * (W * C) = 0 := by
    rw [← Matrix.mul_assoc]
    ext a j
    have h1 := congrFun hc a
    have h2 : ∑ i ∈ T, (P * W) a i * C i j = ∑ i, (P * W) a i * C i j :=
      Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ by rw [hCT i j hi, mul_zero]
    rw [Matrix.mul_apply, Matrix.zero_apply, ← h2,
      ← Finset.sum_coe_sort T fun i ↦ (P * W) a i * C i j]
    simp only [hCc]
    exact h1
  have hupper : frobSq (A * (W * C)) ≤ t ^ 2 * frobSq C := by
    rw [hPE, Matrix.add_mul, hPC, zero_add]
    refine (frobSq_mul_le_left E (W * C)).trans ?_
    rw [frobSq_mul_left_of_isometry (mem_unitaryGroup_iff'.mp hW)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hE 2) (frobSq_nonneg C)
  -- on that combination `A` is large
  let r : n → ℂ := fun i ↦ ((√(e i) : ℝ) : ℂ)
  have hdiag : star W * (Aᴴ * A) * W = diagonal (star r) * diagonal r := by
    have hWW : star W * W = 1 := mem_unitaryGroup_iff'.mp hW
    rw [hA]
    unfold dg
    calc star W * (W * diagonal (fun i ↦ (e i : ℂ)) * star W) * W
        = star W * W * diagonal (fun i ↦ (e i : ℂ)) * (star W * W) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun i ↦ (e i : ℂ)) := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
      _ = diagonal (star r) * diagonal r := by
          rw [diagonal_mul_diagonal]
          congr 1
          ext i
          simp only [r, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (he0 i)]
  have hvalue : frobSq (A * (W * C)) = frobSq (diagonal r * C) := by
    have h1 : (A * (W * C))ᴴ * (A * (W * C)) = (diagonal r * C)ᴴ * (diagonal r * C) := by
      calc (A * (W * C))ᴴ * (A * (W * C)) = Cᴴ * (star W * (Aᴴ * A) * W) * C := by
            simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
        _ = (diagonal r * C)ᴴ * (diagonal r * C) := by
            rw [hdiag, conjTranspose_mul, diagonal_conjTranspose]
            simp only [Matrix.mul_assoc]
    have h2 : ((frobSq (A * (W * C)) : ℝ) : ℂ) = (frobSq (diagonal r * C) : ℝ) := by
      rw [frobSq_eq_trace, frobSq_eq_trace, h1]
    exact_mod_cast h2
  have hentry : ∀ i j, ‖(diagonal r * C) i j‖ ^ 2 = √(e i) ^ 2 * ‖C i j‖ ^ 2 := by
    intro i j
    rw [diagonal_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i j, t ^ 2 * ‖C i j‖ ^ 2 ≤ ‖(diagonal r * C) i j‖ ^ 2 := by
    intro i j
    rw [hentry]
    by_cases hi : i ∈ T
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (hTmem i hi).le 2) (sq_nonneg _)
    · rw [hCT i j hi, norm_zero]
      simp
  have hstrict : t ^ 2 * ‖C i₀ i₀‖ ^ 2 < ‖(diagonal r * C) i₀ i₀‖ ^ 2 := by
    rw [hentry, hCc]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hTmem i₀ i₀.2) ht two_ne_zero)
      (pow_pos (norm_pos_iff.mpr hi₀) 2)
  have hlower : t ^ 2 * frobSq C < frobSq (diagonal r * C) := by
    unfold frobSq
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hterm i j
    · rw [Finset.mul_sum]
      exact Finset.sum_lt_sum (fun j _ ↦ hterm i₀ j) ⟨i₀, Finset.mem_univ _, hstrict⟩
  rw [hvalue] at hupper
  exact absurd hupper (not_le.mpr hlower)

/-! ### The calculus -/

namespace IsSmall

variable {q q' : ℕ} {t t' c : ℝ} {A B : Matrix n n ℂ}

theorem mono (h : IsSmall q t A) (hq : q ≤ q') (ht : t ≤ t') : IsSmall q' t' A := by
  obtain ⟨P, E, e, hP, hE⟩ := h
  exact ⟨P, E, e, hP.trans hq, hE.trans ht⟩

theorem add (hA : IsSmall q t A) (hB : IsSmall q' t' B) : IsSmall (q + q') (t + t') (A + B) := by
  obtain ⟨P, E, rfl, hP, hE⟩ := hA
  obtain ⟨P', E', rfl, hP', hE'⟩ := hB
  exact ⟨P + P', E + E', by abel, (rank_add_le _ _).trans (Nat.add_le_add hP hP'),
    (norm_add_le _ _).trans (add_le_add hE hE')⟩

theorem mul_left (hA : IsSmall q t A) (hB : ‖B‖ ≤ c) : IsSmall q (c * t) (B * A) := by
  obtain ⟨P, E, rfl, hP, hE⟩ := hA
  exact ⟨B * P, B * E, Matrix.mul_add _ _ _, (rank_mul_le_right _ _).trans hP,
    (norm_mul_le _ _).trans (mul_le_mul hB hE (norm_nonneg _) ((norm_nonneg _).trans hB))⟩

theorem mul_right (hA : IsSmall q t A) (hB : ‖B‖ ≤ c) : IsSmall q (c * t) (A * B) := by
  obtain ⟨P, E, rfl, hP, hE⟩ := hA
  refine ⟨P * B, E * B, Matrix.add_mul _ _ _, (rank_mul_le_left _ _).trans hP, ?_⟩
  rw [mul_comm c t]
  exact (norm_mul_le _ _).trans (mul_le_mul hE hB (norm_nonneg _) ((norm_nonneg _).trans hE))

theorem neg (hA : IsSmall q t A) : IsSmall q t (-A) := by
  have h1 : ‖(-1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [norm_neg]
    exact norm_unitary_le (one_mem _)
  have h := hA.mul_left h1
  rwa [neg_one_mul, one_mul] at h

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Matrix n n ℂ} (h : ∀ i ∈ s, IsSmall q t (A i)) :
    IsSmall (s.card * q) (s.card * t) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      refine ((h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))).mono (le_of_eq ?_) (le_of_eq ?_)
      · ring
      · push_cast
        ring

end IsSmall

/-! ### Rounding a unitary to a symmetry -/

section Rounding

variable {R : Type*} [Ring R] [Algebra ℂ R] {a b : R}

theorem rounding_identity_one (hab : a * b = 1) :
    a - (1 / 2 : ℂ) • (a + b) = (a * a - 1) * ((1 / 2 : ℂ) • b) := by
  have h : a * a * b = a := by rw [mul_assoc, hab, mul_one]
  rw [mul_smul_comm, sub_mul, h, one_mul]
  module

theorem rounding_identity_two (hab : a * b = 1) (hba : b * a = 1) :
    1 - (1 / 2 : ℂ) • (a + b) * ((1 / 2 : ℂ) • (a + b)) =
      -((1 / 4 : ℂ) • (1 - b * b) * (a * a - 1)) := by
  have h : b * b * (a * a) = 1 := by
    calc b * b * (a * a) = b * (b * a) * a := by simp only [mul_assoc]
      _ = 1 := by rw [hba, mul_one, hba]
  have h1 : (a + b) * (a + b) = a * a + 1 + (1 + b * b) := by
    rw [add_mul, mul_add, mul_add, hab, hba]
  have h2 : (1 - b * b) * (a * a - 1) = a * a - 1 - (1 - b * b) := by
    rw [mul_sub, sub_mul, one_mul, h, mul_one]
  rw [smul_mul_smul_comm, smul_mul_assoc, h1, h2]
  module

end Rounding

/-- A unitary `U` is as close to a symmetry as `U²` is to the identity, up to a factor two in the
rank. -/
theorem exists_symmetry_of_unitary {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ∃ V : Matrix n n ℂ, star V = V ∧ V * V = 1 ∧
      ∀ (q : ℕ) (t : ℝ), IsSmall q t (U * U - 1) → IsSmall (2 * q) t (U - V) := by
  have hab : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hba : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hh : ((1 / 2 : ℂ) • (U + star U)).IsHermitian := by
    show ((1 / 2 : ℂ) • (U + star U))ᴴ = (1 / 2 : ℂ) • (U + star U)
    rw [conjTranspose_smul, conjTranspose_add, star_eq_conjTranspose, conjTranspose_conjTranspose,
      add_comm]
    congr 1
    simp
  obtain ⟨V, K, hsa, hsq, hK, hVK⟩ := exists_symmetry hh
  refine ⟨V, hsa, hsq, fun q t h ↦ ?_⟩
  have e : U - V = (U * U - 1) * ((1 / 2 : ℂ) • star U) +
      (1 / 4 : ℂ) • (1 - star U * star U) * (U * U - 1) * K := by
    calc U - V = (U - (1 / 2 : ℂ) • (U + star U)) - (V - (1 / 2 : ℂ) • (U + star U)) := by abel
      _ = _ := by
        rw [hVK, rounding_identity_one hab, rounding_identity_two hab hba, neg_mul, sub_neg_eq_add]
  have hsU : ‖star U‖ ≤ 1 := norm_unitary_le (Unitary.star_mem hU)
  have hone : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := norm_unitary_le (one_mem _)
  have h1 : ‖(1 / 2 : ℂ) • star U‖ ≤ 1 / 2 := by
    have h0 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_smul, h0]
    linarith
  have h2 : ‖(1 / 4 : ℂ) • (1 - star U * star U)‖ ≤ 1 / 2 := by
    have h0 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have h3 : ‖star U * star U‖ ≤ 1 :=
      norm_unitary_le (mul_mem (Unitary.star_mem hU) (Unitary.star_mem hU))
    rw [norm_smul, h0]
    linarith [norm_sub_le (1 : Matrix n n ℂ) (star U * star U)]
  rw [e]
  exact ((h.mul_right h1).add ((h.mul_left h2).mul_right hK)).mono (by omega) (by linarith)

end

end TwoTapes
end GroupApproximation
