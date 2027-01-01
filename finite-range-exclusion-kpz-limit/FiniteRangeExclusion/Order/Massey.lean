/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Monoid

/-!
# Massey's criterion

A generator on a finite partially ordered set keeps increasing functions increasing if, for every up
set `Γ` and all `h ≤ g` on the same side of `Γ`, the rate into `Γ` (or out of it) is ordered
(W. A. Massey, Math. Oper. Res. 12 (1987)).
-/

@[expose] public section

namespace FiniteRangeExclusion

open Matrix Finset

variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]

/-- A matrix with equal row sums that keeps the indicators of up sets increasing keeps all
increasing functions increasing. -/
theorem monotone_mulVec_of_upperSets (M : Matrix P P ℝ) (c : ℝ) (hrow : ∀ h, ∑ y, M h y = c)
    (hΓ : ∀ Γ : Finset P, IsUpperSet (Γ : Set P) → ∀ h g, h ≤ g →
      ∑ y ∈ Γ, M h y ≤ ∑ y ∈ Γ, M g y)
    (F : P → ℝ) (hF : Monotone F) : Monotone (M *ᵥ F) := by
  suffices H : ∀ n, ∀ F : P → ℝ, Monotone F → (univ.image F).card = n → Monotone (M *ᵥ F) from
    H _ F hF rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hF hn h g hhg
    have : Nonempty P := ⟨h⟩
    have hne : (univ.image F).Nonempty := univ_nonempty.image F
    set b := (univ.image F).max' hne with hb
    have hleb : ∀ x, F x ≤ b := fun x => le_max' _ _ (mem_image_of_mem F (mem_univ x))
    by_cases hrest : ((univ.image F).erase b).Nonempty
    · set b' := ((univ.image F).erase b).max' hrest with hb'
      have hb'b : b' < b := by
        have hm := max'_mem _ hrest
        rw [← hb'] at hm
        obtain ⟨hne', hm'⟩ := mem_erase.1 hm
        exact lt_of_le_of_ne (le_max' _ _ hm') hne'
      have hsplit : ∀ x, F x ≠ b → F x ≤ b' := fun x hx =>
        le_max' _ _ (mem_erase.2 ⟨hx, mem_image_of_mem F (mem_univ x)⟩)
      set F' : P → ℝ := fun x => min (F x) b' with hF'
      set Γ : Finset P := univ.filter fun x => F x = b with hΓdef
      have hdecomp : F = F' + fun x => (b - b') * (if x ∈ Γ then 1 else 0) := by
        funext x
        by_cases hx : F x = b
        · simp [hF', hΓdef, hx, min_eq_right hb'b.le]
        · simp [hF', hΓdef, hx, min_eq_left (hsplit x hx)]
      have hF'mono : Monotone F' := fun x y hxy => min_le_min (hF hxy) le_rfl
      have hΓup : IsUpperSet (Γ : Set P) := by
        intro x y hxy hx
        simp only [hΓdef, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        exact le_antisymm (hleb y) (hx ▸ hF hxy)
      have hcard : (univ.image F').card < n := by
        rw [← hn]
        refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem (max'_mem _ hne))
        intro v hv
        obtain ⟨x, -, rfl⟩ := mem_image.1 hv
        by_cases hx : F x = b
        · have : F' x = b' := by simp [hF', hx, min_eq_right hb'b.le]
          rw [this]; exact max'_mem _ hrest
        · have : F' x = F x := min_eq_left (hsplit x hx)
          rw [this]; exact mem_erase.2 ⟨hx, mem_image_of_mem F (mem_univ x)⟩
      have h1 := ih _ hcard F' hF'mono rfl hhg
      have h2 : ∀ x, (M *ᵥ fun y => (b - b') * (if y ∈ Γ then 1 else 0)) x =
          (b - b') * ∑ y ∈ Γ, M x y := by
        intro x
        simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, mul_sum]
        exact sum_congr rfl fun y _ => mul_comm _ _
      rw [hdecomp, mulVec_add, Pi.add_apply, Pi.add_apply, h2, h2]
      exact add_le_add h1 (mul_le_mul_of_nonneg_left (hΓ Γ hΓup h g hhg) (by linarith))
    · have hconst : ∀ x, F x = b := by
        intro x
        by_contra hx
        exact hrest ⟨F x, mem_erase.2 ⟨hx, mem_image_of_mem F (mem_univ x)⟩⟩
      have : ∀ x, (M *ᵥ F) x = c * b := by
        intro x
        simp only [mulVec, dotProduct, hconst, ← sum_mul, hrow]
      rw [this h, this g]

/-- The exponential of a matrix whose nonnegative multiples of powers keep increasing functions
increasing keeps them increasing. -/
theorem monotone_exp_mulVec (M : Matrix P P ℝ)
    (hM : ∀ F : P → ℝ, Monotone F → Monotone (M *ᵥ F))
    (t : ℝ) (ht : 0 ≤ t) (F : P → ℝ) (hF : Monotone F) :
    Monotone (NormedSpace.exp (t • M) *ᵥ F) := by
  letI : SeminormedRing (Matrix P P ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix P P ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix P P ℝ) := Matrix.linftyOpNormedAlgebra
  have hpow : ∀ n : ℕ, Monotone ((M ^ n) *ᵥ F) := by
    intro n
    induction n with
    | zero => simpa using hF
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact hM _ ih
  have hs : Summable fun n : ℕ => (n.factorial⁻¹ : ℝ) • (t • M) ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • M)
  intro h g hhg
  have key : ∀ x, HasSum (fun n : ℕ => (n.factorial⁻¹ : ℝ) * t ^ n * ((M ^ n) *ᵥ F) x)
      ((NormedSpace.exp (t • M) *ᵥ F) x) := by
    intro x
    let φ : Matrix P P ℝ →+ ℝ :=
      { toFun := fun A => (A *ᵥ F) x
        map_zero' := by simp
        map_add' := fun A B => by simp [add_mulVec] }
    have hφ : Continuous φ := by
      change Continuous fun A : Matrix P P ℝ => ∑ y, A x y * F y
      exact continuous_finsetSum _ fun y _ =>
        (Continuous.matrix_elem continuous_id x y).mul continuous_const
    have := hs.hasSum.map φ hφ
    rw [NormedSpace.exp_eq_tsum ℝ]
    refine this.congr_fun fun n => ?_
    simp only [φ, Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_pow,
      smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine hasSum_le (fun n => ?_) (key h) (key g)
  exact mul_le_mul_of_nonneg_left (hpow n hhg) (by positivity)

/-- **Massey's criterion.** -/
theorem massey_keepsOrder (Q : Matrix P P ℝ) (hoff : ∀ h g, h ≠ g → 0 ≤ Q h g)
    (hrow : ∀ h, ∑ y, Q h y = 0)
    (hi : ∀ Γ : Finset P, IsUpperSet (Γ : Set P) → ∀ h g, h ≤ g → h ∉ Γ → g ∉ Γ →
      ∑ y ∈ Γ, Q h y ≤ ∑ y ∈ Γ, Q g y)
    (hii : ∀ Γ : Finset P, IsUpperSet (Γ : Set P) → ∀ h g, h ≤ g → h ∈ Γ → g ∈ Γ →
      ∑ y ∈ Γᶜ, Q g y ≤ ∑ y ∈ Γᶜ, Q h y)
    (t : ℝ) (ht : 0 ≤ t) (F : P → ℝ) (hF : Monotone F) :
    Monotone (NormedSpace.exp (t • Q) *ᵥ F) := by
  set c : ℝ := 2 * ∑ x, ∑ y, |Q x y| with hc
  set M : Matrix P P ℝ := Q + c • 1 with hMdef
  have habs : ∀ (x : P) (Γ : Finset P), |∑ y ∈ Γ, Q x y| ≤ ∑ x, ∑ y, |Q x y| := by
    intro x Γ
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ Γ) fun _ _ _ => abs_nonneg _).trans ?_
    exact single_le_sum (f := fun x => ∑ y, |Q x y|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ x)
  have hMsum : ∀ (x : P) (Γ : Finset P),
      ∑ y ∈ Γ, M x y = ∑ y ∈ Γ, Q x y + if x ∈ Γ then c else 0 := by
    intro x Γ
    simp [hMdef, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, sum_add_distrib]
  have hMmono : ∀ F : P → ℝ, Monotone F → Monotone (M *ᵥ F) := by
    refine monotone_mulVec_of_upperSets M c (fun h => ?_) (fun Γ hΓ h g hhg => ?_)
    · rw [hMsum, hrow]; simp
    · rw [hMsum, hMsum]
      by_cases hh : h ∈ Γ
      · have hg : g ∈ Γ := hΓ hhg hh
        have h1 := hii Γ hΓ h g hhg hh hg
        have e : ∀ x, ∑ y ∈ Γᶜ, Q x y = - ∑ y ∈ Γ, Q x y := by
          intro x
          have := sum_add_sum_compl Γ (Q x)
          rw [hrow] at this
          linarith
        rw [e, e] at h1
        rw [if_pos hh, if_pos hg]; linarith
      · by_cases hg : g ∈ Γ
        · have h1 := (abs_le.1 (habs h Γ)).2
          have h2 := (abs_le.1 (habs g Γ)).1
          rw [if_neg hh, if_pos hg]; linarith
        · rw [if_neg hh, if_neg hg]
          exact add_le_add (hi Γ hΓ h g hhg hh hg) le_rfl
  have hexp : NormedSpace.exp (t • Q) = Real.exp (-(c * t)) • NormedSpace.exp (t • M) := by
    have h1 : t • Q = (-(c * t)) • (1 : Matrix P P ℝ) + t • M := by
      rw [hMdef, smul_add, smul_smul, mul_comm t c, neg_smul]
      abel
    have hcomm : Commute ((-(c * t)) • (1 : Matrix P P ℝ)) (t • M) :=
      ((Commute.one_left _).smul_left _).smul_right _
    rw [h1, Matrix.exp_add_of_commute _ _ hcomm]
    have h2 : NormedSpace.exp ((-(c * t)) • (1 : Matrix P P ℝ)) =
        Real.exp (-(c * t)) • (1 : Matrix P P ℝ) := by
      rw [smul_one_eq_diagonal, smul_one_eq_diagonal, Matrix.exp_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [h2, smul_mul_assoc, one_mul]
  intro h g hhg
  rw [hexp, smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (monotone_exp_mulVec M hMmono t ht F hF hhg)
    (Real.exp_nonneg _)

end FiniteRangeExclusion
