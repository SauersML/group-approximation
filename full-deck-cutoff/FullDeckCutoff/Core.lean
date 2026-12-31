/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.Defs
public import FullDeckCutoff.Spectral
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The deck as a Markov chain: first facts

* `deckLap w`, the generator with a minus sign, and its energy.
* `returnTrace w T = trace (exp (-(2 T) L))`, which is `N!` times the probability that the deck is back in its first
  order at time `2 T`; and `returnTrace w T - 1` is the squared chi-squared distance at time `T`.
* `deckDistance_le`: the total variation distance is at most `√(returnTrace w T - 1) / 2`.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix
open Equiv (Perm swap)

namespace FullDeckCutoff

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Small facts about permutations and sums -/

lemma perm_apply_inv {α : Type*} (π : Perm α) (a : α) : π (π⁻¹ a) = a := Equiv.apply_symm_apply π a

lemma perm_inv_apply {α : Type*} (π : Perm α) (a : α) : π⁻¹ (π a) = a := Equiv.symm_apply_apply π a

lemma mul_swap_self (σ : Perm V) (x : V) : σ * swap x x = σ := Equiv.ext fun a => by simp

lemma swap_self_mul (σ : Perm V) (x : V) : swap x x * σ = σ := Equiv.ext fun a => by simp

/-- The third sum of three goes to the front. -/
lemma sum_rotate {A B C : Type*} (s : Finset A) (t : Finset B) (u : Finset C) (F : A → B → C → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, F a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, F a b c := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, F a b c = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-! ### The operator `L` and its energy -/

/-- `L`, the generator with a minus sign. -/
def deckLap (w : V → V → ℝ) : Matrix (Perm V) (Perm V) ℝ := -deckGenerator w

lemma deckLap_mulVec (w : V → V → ℝ) (f : Perm V → ℝ) (σ : Perm V) :
    (deckLap w *ᵥ f) σ = (1 / 2) * ∑ x, ∑ y, w x y * (f σ - f (σ * swap x y)) := by
  have h : ∀ τ : Perm V, deckLap w σ τ * f τ = ∑ x, ∑ y, (1 / 2) * (w x y *
      ((if τ = σ then f τ else 0) - (if τ = σ * swap x y then f τ else 0))) := by
    intro τ
    simp only [deckLap, deckGenerator, Matrix.neg_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  simp only [mulVec, dotProduct, h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

lemma eq_mul_swap_comm (σ τ : Perm V) (x y : V) : τ = σ * swap x y ↔ σ = τ * swap x y := by
  constructor <;> rintro rfl <;> simp [mul_assoc]

lemma deckLap_isSymm (w : V → V → ℝ) : (deckLap w).IsSymm := by
  ext σ τ
  simp only [deckLap, deckGenerator, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  congr 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [if_congr (eq_mul_swap_comm τ σ x y) rfl rfl, if_congr (eq_comm (a := σ) (b := τ)) rfl rfl]

lemma sum_mul_sub_swap (f : Perm V → ℝ) (x y : V) :
    ∑ σ, f σ * (f σ - f (σ * swap x y)) = (1 / 2) * ∑ σ, (f σ - f (σ * swap x y)) ^ 2 := by
  have h : ∑ σ : Perm V, f (σ * swap x y) ^ 2 = ∑ σ : Perm V, f σ ^ 2 :=
    Fintype.sum_equiv (Equiv.mulRight (swap x y)) _ _ fun σ => rfl
  have h2 : ∑ σ, (f σ - f (σ * swap x y)) ^ 2 =
      ∑ σ, f σ ^ 2 - 2 * ∑ σ, f σ * f (σ * swap x y) + ∑ σ, f (σ * swap x y) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have h3 : ∑ σ, f σ * (f σ - f (σ * swap x y)) =
      ∑ σ, f σ ^ 2 - ∑ σ, f σ * f (σ * swap x y) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [h2, h3, h]; ring

/-- The energy of a function of the deck. -/
lemma deckLap_energy (w : V → V → ℝ) (f : Perm V → ℝ) :
    f ⬝ᵥ (deckLap w *ᵥ f) =
      (1 / 4) * ∑ x, ∑ y, w x y * ∑ σ, (f σ - f (σ * swap x y)) ^ 2 := by
  have h : ∀ σ, f σ * (deckLap w *ᵥ f) σ =
      ∑ x, ∑ y, (1 / 2) * (w x y * (f σ * (f σ - f (σ * swap x y)))) := by
    intro σ
    rw [deckLap_mulVec]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [dotProduct, h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_mul_sub_swap]
  ring

lemma deckLap_energy_nonneg {w : V → V → ℝ} (hw : ∀ x y, 0 ≤ w x y) (f : Perm V → ℝ) :
    0 ≤ f ⬝ᵥ (deckLap w *ᵥ f) := by
  rw [deckLap_energy]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hw x y) (Finset.sum_nonneg fun σ _ => sq_nonneg _))

/-- The energy grows with the rates; only pairs of different places matter. -/
lemma deckLap_energy_mono {w w' : V → V → ℝ} (h : ∀ x y, x ≠ y → w x y ≤ w' x y)
    (f : Perm V → ℝ) : f ⬝ᵥ (deckLap w *ᵥ f) ≤ f ⬝ᵥ (deckLap w' *ᵥ f) := by
  rw [deckLap_energy, deckLap_energy]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
    (by norm_num)
  rcases eq_or_ne x y with rfl | hxy
  · have h0 : ∑ σ : Perm V, (f σ - f (σ * swap x x)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [mul_swap_self, sub_self, sq, mul_zero]
    rw [h0, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (h x y hxy) (Finset.sum_nonneg fun σ _ => sq_nonneg _)

lemma deckLap_smul (c : ℝ) (w : V → V → ℝ) : deckLap (fun x y => c * w x y) = c • deckLap w := by
  ext σ τ
  simp only [deckLap, deckGenerator, Matrix.neg_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-! ### Two algebras of matrices on the deck -/

/-- Matrices that do not change when the cards are renamed. -/
def renamingInvariant (V : Type*) [Fintype V] [DecidableEq V] :
    Subalgebra ℝ (Matrix (Perm V) (Perm V) ℝ) where
  carrier := {M | ∀ π σ τ, M (π * σ) (π * τ) = M σ τ}
  mul_mem' := by
    intro M N hM hN π σ τ
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun ρ => ?_).symm
    rw [Equiv.coe_mulLeft, hM, hN]
  add_mem' := by
    intro M N hM hN π σ τ
    rw [Matrix.add_apply, Matrix.add_apply, hM, hN]
  algebraMap_mem' := by
    intro r π σ τ
    simp [Matrix.algebraMap_matrix_apply]

/-- Matrices that only connect decks in the same left coset of a subgroup `H`. -/
def supportedOn (H : Subgroup (Perm V)) : Subalgebra ℝ (Matrix (Perm V) (Perm V) ℝ) where
  carrier := {M | ∀ σ τ, σ⁻¹ * τ ∉ H → M σ τ = 0}
  mul_mem' := by
    intro M N hM hN σ τ h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : σ⁻¹ * ρ ∈ H
    · by_cases h2 : ρ⁻¹ * τ ∈ H
      · exact absurd (by simpa [mul_assoc] using H.mul_mem h1 h2) h
      · rw [hN _ _ h2, mul_zero]
    · rw [hM _ _ h1, zero_mul]
  add_mem' := by
    intro M N hM hN σ τ h
    rw [Matrix.add_apply, hM σ τ h, hN σ τ h, add_zero]
  algebraMap_mem' := by
    intro r σ τ h
    rw [Matrix.algebraMap_matrix_apply, if_neg]
    rintro rfl
    exact h (by simp)

lemma mem_renamingInvariant {M : Matrix (Perm V) (Perm V) ℝ} :
    M ∈ renamingInvariant V ↔ ∀ π σ τ, M (π * σ) (π * τ) = M σ τ := Iff.rfl

lemma mem_supportedOn {H : Subgroup (Perm V)} {M : Matrix (Perm V) (Perm V) ℝ} :
    M ∈ supportedOn H ↔ ∀ σ τ, σ⁻¹ * τ ∉ H → M σ τ = 0 := Iff.rfl

lemma isClosed_renamingInvariant :
    IsClosed (renamingInvariant V : Set (Matrix (Perm V) (Perm V) ℝ)) := by
  have h : (renamingInvariant V : Set (Matrix (Perm V) (Perm V) ℝ)) =
      ⋂ π, ⋂ σ, ⋂ τ, {M | M (π * σ) (π * τ) = M σ τ} := by
    ext M; simp only [SetLike.mem_coe, mem_renamingInvariant, Set.mem_iInter, Set.mem_setOf_eq]
  rw [h]
  exact isClosed_iInter fun π => isClosed_iInter fun σ => isClosed_iInter fun τ =>
    isClosed_eq (continuous_id.matrix_elem _ _) (continuous_id.matrix_elem _ _)

lemma isClosed_supportedOn (H : Subgroup (Perm V)) :
    IsClosed (supportedOn H : Set (Matrix (Perm V) (Perm V) ℝ)) := by
  have h : (supportedOn H : Set (Matrix (Perm V) (Perm V) ℝ)) =
      ⋂ σ, ⋂ τ, ⋂ (_ : σ⁻¹ * τ ∉ H), {M | M σ τ = 0} := by
    ext M; simp only [SetLike.mem_coe, mem_supportedOn, Set.mem_iInter, Set.mem_setOf_eq]
  rw [h]
  exact isClosed_iInter fun σ => isClosed_iInter fun τ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_id.matrix_elem _ _) continuous_const

lemma deckLap_mem_renamingInvariant (w : V → V → ℝ) : deckLap w ∈ renamingInvariant V := by
  rw [mem_renamingInvariant]
  intro π σ τ
  simp only [deckLap, deckGenerator, Matrix.neg_apply, Matrix.of_apply, mul_assoc,
    mul_right_inj]

/-- `exp (c L)`. -/
def deckHeat (w : V → V → ℝ) (c : ℝ) : Matrix (Perm V) (Perm V) ℝ :=
  NormedSpace.exp (c • deckLap w)

lemma deckHeat_mem_renamingInvariant (w : V → V → ℝ) (c : ℝ) :
    deckHeat w c ∈ renamingInvariant V :=
  NormedSpace.exp_mem (R := ℝ) isClosed_renamingInvariant
    ((renamingInvariant V).smul_mem (deckLap_mem_renamingInvariant w) c)

lemma deckHeat_diag (w : V → V → ℝ) (c : ℝ) (σ : Perm V) : deckHeat w c σ σ = deckHeat w c 1 1 := by
  have h := mem_renamingInvariant.1 (deckHeat_mem_renamingInvariant w c) σ 1 1
  simpa using h

lemma deckHeat_isSymm (w : V → V → ℝ) (c : ℝ) : (deckHeat w c).IsSymm :=
  ((deckLap_isSymm w).smul c).exp

lemma deckHeat_mul (w : V → V → ℝ) (a b : ℝ) : deckHeat w a * deckHeat w b = deckHeat w (a + b) := by
  rw [deckHeat, deckHeat, deckHeat, add_smul]
  exact (Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left a).smul_right b)).symm

lemma deckLaw_eq (w : V → V → ℝ) (t : ℝ) (σ τ : Perm V) : deckLaw w t σ τ = deckHeat w (-t) σ τ := by
  simp [deckLaw, deckHeat, deckLap]

lemma sum_deckHeat (w : V → V → ℝ) (c : ℝ) (σ : Perm V) : ∑ τ, deckHeat w c σ τ = 1 := by
  have h1 : (c • deckLap w) *ᵥ (fun _ => (1 : ℝ)) = (0 : ℝ) • fun _ => (1 : ℝ) := by
    ext τ
    rw [Matrix.smul_mulVec, Pi.smul_apply, deckLap_mulVec]
    simp
  have h2 := congrFun (exp_mulVec_of_eig h1) σ
  simpa [deckHeat, mulVec, dotProduct] using h2

/-! ### The chance to be back, and the distance from uniform -/

/-- `N!` times the probability that the deck is back in its first order at time `2 T`. -/
def returnTrace (w : V → V → ℝ) (T : ℝ) : ℝ := trace (deckHeat w (-(2 * T)))

lemma returnTrace_eq (w : V → V → ℝ) (T : ℝ) :
    returnTrace w T = (Fintype.card V).factorial * deckHeat w (-(2 * T)) 1 1 := by
  rw [returnTrace, Matrix.trace]
  simp only [Matrix.diag_apply, deckHeat_diag w _ _]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- The squared chi-squared distance from uniform. -/
lemma sum_sq_deckLaw_sub (w : V → V → ℝ) (T : ℝ) (σ : Perm V) :
    (Fintype.card V).factorial * ∑ τ, (deckLaw w T σ τ - 1 / (Fintype.card V).factorial) ^ 2 =
      returnTrace w T - 1 := by
  set M : ℝ := ((Fintype.card V).factorial : ℝ) with hM
  have hM0 : M ≠ 0 := by rw [hM]; exact_mod_cast (Nat.factorial_pos _).ne'
  have hcard : (∑ _τ : Perm V, (1 : ℝ)) = M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one]
  have h1 : ∑ τ, deckLaw w T σ τ = 1 := by
    simp only [deckLaw_eq]; exact sum_deckHeat w _ σ
  have h2 : ∑ τ, deckLaw w T σ τ ^ 2 = deckHeat w (-(2 * T)) 1 1 := by
    have h3 := congrFun (congrFun (deckHeat_mul w (-T) (-T)) σ) σ
    rw [Matrix.mul_apply, show -T + -T = -(2 * T) by ring, deckHeat_diag] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [deckLaw_eq, sq, (deckHeat_isSymm w (-T)).apply σ τ]
  have h4 : ∑ τ, (deckLaw w T σ τ - 1 / M) ^ 2 =
      ∑ τ, deckLaw w T σ τ ^ 2 - 2 / M * ∑ τ, deckLaw w T σ τ + 1 / M ^ 2 * ∑ _τ : Perm V, (1 : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by field_simp; ring
  rw [h4, h1, h2, hcard, returnTrace_eq, ← hM]
  field_simp
  ring

lemma one_le_returnTrace (w : V → V → ℝ) (T : ℝ) : 1 ≤ returnTrace w T := by
  have h := sum_sq_deckLaw_sub w T 1
  have h0 : 0 ≤ ((Fintype.card V).factorial : ℝ) *
      ∑ τ, (deckLaw w T 1 τ - 1 / (Fintype.card V).factorial) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun τ _ => sq_nonneg _)
  linarith

/-- Total variation is bounded by the chi-squared distance. -/
theorem deckDistance_le (w : V → V → ℝ) (T : ℝ) (σ : Perm V) :
    deckDistance w T σ ≤ (1 / 2) * √(returnTrace w T - 1) := by
  rw [deckDistance]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num)
  rw [← sum_sq_deckLaw_sub w T σ]
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun τ => |deckLaw w T σ τ - 1 / (Fintype.card V).factorial|)
  simpa [Finset.card_univ, Fintype.card_perm] using h

lemma deckDistance_nonneg (w : V → V → ℝ) (T : ℝ) (σ : Perm V) : 0 ≤ deckDistance w T σ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

end

end FullDeckCutoff
