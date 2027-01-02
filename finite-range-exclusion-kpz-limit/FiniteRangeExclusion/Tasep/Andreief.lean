/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Rapid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Andreief's identity on `ℕ`
-/

@[expose] public section

set_option autoImplicit false

open Finset Equiv

namespace FiniteRangeExclusion.Tasep

variable {n : ℕ}

theorem det_rows (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = ∑ σ : Perm (Fin n), (Perm.sign σ : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem summable_det_mul {u : Fin n → ℕ → ℝ} (M : (Fin n → ℕ) → ℝ)
    (C : Fin n → ℕ → ℝ) (hC : ∀ i z, 0 ≤ C i z)
    (hu : ∀ i l, Summable fun z => C i z * |u l z|) (hM : ∀ x, |M x| ≤ ∏ i, C i (x i)) :
    Summable fun x : Fin n → ℕ => M x * (Matrix.of fun i l => u l (x i)).det := by
  have key : Summable fun x : Fin n → ℕ =>
      ∑ σ : Perm (Fin n), ∏ i, C i (x i) * |u (σ i) (x i)| :=
    summable_sum fun σ _ => summable_pi_prod (fun i z => C i z * |u (σ i) z|)
      (fun i z => mul_nonneg (hC i z) (abs_nonneg _)) fun i => hu i (σ i)
  refine Summable.of_norm_bounded key fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, det_rows]
  refine (mul_le_mul (hM x) (abs_sum_le_sum_abs _ _) (abs_nonneg _)
    (prod_nonneg fun i _ => hC _ _)).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h1 : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  rw [abs_mul, h1, one_mul, abs_prod, ← prod_mul_distrib]
  rfl

/-- A symmetric function that vanishes off the injective maps is summed over the increasing ones. -/
theorem tsum_symm_eq (H : (Fin n → ℕ) → ℝ) (hsum : Summable H)
    (hsymm : ∀ (x : Fin n → ℕ) (σ : Perm (Fin n)), H (x ∘ σ) = H x)
    (hinj : ∀ x, H x ≠ 0 → Function.Injective x) :
    ∑' x, H x = n.factorial * ∑' w : {w : Fin n → ℕ // StrictMono w}, H w := by
  set e : {w : Fin n → ℕ // StrictMono w} × Perm (Fin n) → (Fin n → ℕ) :=
    fun p => p.1.1 ∘ p.2 with he
  have heinj : Function.Injective e := by
    rintro ⟨⟨w, hw⟩, σ⟩ ⟨⟨w', hw'⟩, σ'⟩ h
    have h' : w ∘ σ = w' ∘ σ' := h
    have hr : Set.range w = Set.range w' := by
      rw [← σ.surjective.range_comp w, ← σ'.surjective.range_comp w', h']
    have hww : w = w' := (StrictMono.range_inj_of_wellFoundedLT hw hw').1 hr
    subst hww
    have hσ : σ = σ' := Equiv.ext fun i => hw.injective (congrFun h' i)
    simp [hσ]
  have hrange : Function.support H ⊆ Set.range e := by
    intro x hx
    have hxi := hinj x hx
    have hs : StrictMono (x ∘ Tuple.sort x) :=
      (Tuple.monotone_sort x).strictMono_of_injective (hxi.comp (Tuple.sort x).injective)
    refine ⟨(⟨_, hs⟩, (Tuple.sort x).symm), funext fun i => ?_⟩
    simp [he]
  have hse : Summable fun p => H (e p) := hsum.comp_injective heinj
  rw [← heinj.tsum_eq hrange, hse.tsum_prod, ← tsum_mul_left]
  refine tsum_congr fun w => ?_
  simp only [he, hsymm, tsum_fintype, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **Andreief's identity.** -/
theorem andreief (g f : Fin n → ℕ → ℝ) (C : ℕ → ℝ) (hC : ∀ z, 0 ≤ C z)
    (hg : ∀ k z, |g k z| ≤ C z) (hf : ∀ l, Summable fun z => C z * |f l z|) :
    (∑' z : Fin n → ℕ, if StrictMono z then
      (Matrix.of fun i k => g k (z i)).det * (Matrix.of fun i l => f l (z i)).det else 0)
      = (Matrix.of fun k l => ∑' z, g k z * f l z).det := by
  set H : (Fin n → ℕ) → ℝ := fun z =>
    (Matrix.of fun i k => g k (z i)).det * (Matrix.of fun i l => f l (z i)).det with hH
  have hbound : ∀ z : Fin n → ℕ,
      |(Matrix.of fun i k => g k (z i)).det| ≤ ∏ i, (n.factorial : ℝ) * C (z i) + 0 := by
    intro z
    rw [add_zero, det_rows]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ σ : Perm (Fin n),
        |((Perm.sign σ : ℤ) : ℝ) * ∏ i, g (σ i) (z i)| ≤ ∏ i, C (z i) := by
      intro σ
      have h1 : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, h1, one_mul, abs_prod]
      exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hg _ _
    refine (sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hC _)
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · exact le_self_pow₀ (by exact_mod_cast n.factorial_pos) h.ne'
  have hsum : Summable H := by
    refine summable_det_mul _ (fun _ z => (n.factorial : ℝ) * C z)
      (fun _ z => mul_nonneg (Nat.cast_nonneg _) (hC z)) (fun _ l => ?_)
      (fun z => (hbound z).trans_eq (add_zero _))
    exact ((hf l).mul_left (n.factorial : ℝ)).congr fun z => (mul_assoc _ _ _).symm
  have hsymm : ∀ (x : Fin n → ℕ) (σ : Perm (Fin n)), H (x ∘ σ) = H x := by
    intro x σ
    have h1 : (Matrix.of fun i k => g k ((x ∘ σ) i))
        = (Matrix.of fun i k => g k (x i)).submatrix σ id := rfl
    have h2 : (Matrix.of fun i l => f l ((x ∘ σ) i))
        = (Matrix.of fun i l => f l (x i)).submatrix σ id := rfl
    have h3 : ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    simp only [hH, h1, h2, Matrix.det_permute]
    rw [mul_mul_mul_comm, h3, one_mul]
  have hinj : ∀ x, H x ≠ 0 → Function.Injective x := by
    intro x hx a b hab
    by_contra hne
    refine hx ?_
    have : (Matrix.of fun i k => g k (x i)).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun k => by simp [hab])
    simp only [hH, this, zero_mul]
  have hfg : ∀ k l, Summable fun z => |g k z * f l z| := by
    intro k l
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) (hf l)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg k z) (abs_nonneg _)
  have hfull : ∑' x, H x = n.factorial * (Matrix.of fun k l => ∑' z, g k z * f l z).det := by
    set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => ∑' z, g k z * f l z with hM
    have hterm : ∀ σ τ : Perm (Fin n), Summable fun x : Fin n → ℕ =>
        ∏ i, g (σ i) (x i) * f (τ i) (x i) := by
      intro σ τ
      refine Summable.of_norm ?_
      simp only [Real.norm_eq_abs, Finset.abs_prod]
      exact summable_pi_prod (fun i z => |g (σ i) z * f (τ i) z|) (fun _ _ => abs_nonneg _)
        fun i => hfg _ _
    have hexp : ∀ x, H x = ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
        ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign τ : ℤ) : ℝ)
          * ∏ i, g (σ i) (x i) * f (τ i) (x i) := by
      intro x
      have h1 : (Matrix.of fun i k => g k (x i)).det
          = ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ) * ∏ i, g (σ i) (x i) := by
        rw [det_rows]
        rfl
      have h2 : (Matrix.of fun i l => f l (x i)).det
          = ∑ τ : Perm (Fin n), ((Perm.sign τ : ℤ) : ℝ) * ∏ i, f (τ i) (x i) := by
        rw [det_rows]
        rfl
      simp only [hH, h1, h2, sum_mul_sum]
      refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
      rw [prod_mul_distrib]
      ring
    have hσ : ∀ σ : Perm (Fin n), ∑ τ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ)
        * ((Perm.sign τ : ℤ) : ℝ) * ∏ i, M (σ i) (τ i) = M.det := by
      intro σ
      have h1 : ∑ τ : Perm (Fin n), ((Perm.sign τ : ℤ) : ℝ) * ∏ i, M (σ i) (τ i)
          = ((Perm.sign σ : ℤ) : ℝ) * M.det := by
        rw [← Matrix.det_permute σ M, det_rows]
        rfl
      have h3 : ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      simp only [mul_assoc]
      rw [← mul_sum, h1, ← mul_assoc, h3, one_mul]
    simp only [hexp]
    rw [Summable.tsum_finsetSum fun σ _ => summable_sum fun τ _ => (hterm σ τ).mul_left _]
    have h4 : ∀ σ : Perm (Fin n), ∑' x : Fin n → ℕ, ∑ τ : Perm (Fin n),
        ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign τ : ℤ) : ℝ) * ∏ i, g (σ i) (x i) * f (τ i) (x i)
        = M.det := by
      intro σ
      rw [Summable.tsum_finsetSum fun τ _ => (hterm σ τ).mul_left _, ← hσ σ]
      refine sum_congr rfl fun τ _ => ?_
      rw [tsum_mul_left, tsum_pi_prod (fun i z => g (σ i) z * f (τ i) z) fun i => hfg _ _]
      rfl
    rw [sum_congr rfl fun σ _ => h4 σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hsub : ∑' w : {w : Fin n → ℕ // StrictMono w}, H w
      = ∑' z : Fin n → ℕ, if StrictMono z then H z else 0 := by
    refine (tsum_subtype {w : Fin n → ℕ | StrictMono w} H).trans (tsum_congr fun z => ?_)
    rw [Set.indicator_apply]
    exact if_congr Iff.rfl rfl rfl
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have := tsum_symm_eq H hsum hsymm hinj
  rw [hfull, hsub] at this
  exact (mul_left_cancel₀ hn this).symm

end FiniteRangeExclusion.Tasep
