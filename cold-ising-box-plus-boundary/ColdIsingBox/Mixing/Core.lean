/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Mixing.Resets

/-!
# What is left of the paper's inputs

* `CoreInputs n`: the relaxation of the stages of the descent (Proposition 2 of the paper), and the
  resets at which a coordinate of the level other than the last one changes.
* `DescentRelaxes n`: the relaxation alone.

`paperInputs_of_core` gets all of `PaperInputs n` from `CoreInputs n`.  In dimension three there is
no reset of the second kind, so `DescentRelaxes 1` is enough.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov Filter
open Contours (Site)
open ColdIsing.Stages ColdIsing.Spins
open ColdIsing.PlusStart (frozen)
open ColdIsing.Frame (cube)
open scoped Topology

namespace ColdIsing.Mixing

noncomputable section

variable {n : ℕ}

/-- The reset from the level `p` to the next visited level `p'` is *wrapped* if there are levels of
`ℤ ^ n` between them. -/
def Wraps (p' p : Lex (Fin n → ℤ)) : Prop :=
  ∃ t, p' < t ∧ t < p

/-- The relaxation of the stages and the wrapped resets. -/
def CoreInputs (n : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ b₀ c₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    (∀ p ∈ levels n L (C * Nat.log 2 L), ∀ i, 1 ≤ i → i ≤ 4 * L →
      Relaxes b ((L : ℝ) ^ (c₀ * b)) (err n L) (desc L (C * Nat.log 2 L) p i)) ∧
    (∀ p' ∈ levels n L (C * Nat.log 2 L), ∀ p ∈ levels n L (C * Nat.log 2 L), p' < p →
      (∀ r ∈ levels n L (C * Nat.log 2 L), p' < r → p ≤ r) → Wraps p' p →
        Near b (err n L) (frozen (cube (n + 2) L)) (desc L (C * Nat.log 2 L) p (4 * L))
          (desc L (C * Nat.log 2 L) p' 0))

/-- The relaxation of the stages alone: Proposition 2 of the paper. -/
def DescentRelaxes (n : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ b₀ c₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ p ∈ levels n L (C * Nat.log 2 L), ∀ i, 1 ≤ i → i ≤ 4 * L →
      Relaxes b ((L : ℝ) ^ (c₀ * b)) (err n L) (desc L (C * Nat.log 2 L) p i)

/-- **There is no wrapped reset in dimension three.** -/
theorem not_wraps {L K : ℕ} {p p' : Lex (Fin 1 → ℤ)} (hp : p ∈ levels 1 L K)
    (hp' : p' ∈ levels 1 L K) (hmin : ∀ r ∈ levels 1 L K, p' < r → p ≤ r) : ¬Wraps p' p := by
  have key : ∀ s t : Lex (Fin 1 → ℤ), s < t ↔ ofLex s 0 < ofLex t 0 := by
    intro s t
    constructor
    · rintro ⟨i, _, h⟩
      rwa [Subsingleton.elim i 0] at h
    · intro h
      exact ⟨0, fun j hj ↦ absurd hj (by rw [Subsingleton.elim j 0]; exact lt_irrefl _), h⟩
  rintro ⟨t, h1, h2⟩
  have ht : t ∈ levels 1 L K := by
    refine mem_levels.2 fun j ↦ ?_
    rw [Subsingleton.elim j 0]
    have a := (mem_levels.1 hp 0).2
    have b := (mem_levels.1 hp' 0).1
    have c := (key _ _).1 h1
    have d := (key _ _).1 h2
    omega
  exact not_le.2 h2 (hmin t ht h1)

theorem coreInputs_one (h : DescentRelaxes 1) : CoreInputs 1 := by
  obtain ⟨C, hC, b₀, c₀, h⟩ := h
  refine ⟨C, hC, b₀, c₀, fun b hb ↦ ?_⟩
  obtain ⟨L₀, h⟩ := h b hb
  exact ⟨L₀, fun L hL ↦ ⟨h L hL, fun p' hp' p hp _ hmin hw ↦
    absurd hw (not_wraps hp hp' hmin)⟩⟩

/-- `log₂` rounded down is at least the natural logarithm. -/
theorem log_le_natLog {L : ℕ} (hL : 8 ≤ L) : Real.log L ≤ (Nat.log 2 L : ℝ) := by
  have h3 : 3 ≤ Nat.log 2 L := Nat.le_log_of_pow_le one_lt_two (le_trans (by norm_num) hL)
  have h1 : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two L).le
  have h2 := Real.log_le_log (Nat.cast_pos.2 (by omega)) h1
  rw [Real.log_pow] at h2
  have h4 : (3 : ℝ) ≤ (Nat.log 2 L : ℝ) := by exact_mod_cast h3
  have h5 := Real.log_two_lt_d9
  refine h2.trans ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h5.le
    (show (0 : ℝ) ≤ (Nat.log 2 L : ℝ) + 1 by linarith)]

/-- A multiple of the logarithm is at most `L`. -/
theorem mul_log_le {T L : ℝ} (hT : 0 ≤ T) (hL : 1 ≤ L) (h : 4 * T ^ 2 ≤ L) :
    T * Real.log L ≤ L := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have h1 : Real.log (√L) ≤ √L - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hL0)
  rw [Real.log_sqrt hL0.le] at h1
  have h2 : 2 * T ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
  have h3 : √L * √L = L := Real.mul_self_sqrt hL0.le
  have h4 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg L)
  have h5 := mul_le_mul_of_nonneg_left h1 hT
  have h6 := Real.sqrt_nonneg L
  linarith [mul_nonneg hT h6]

/-- The bound for the deep paths is eventually smaller than the errors that are allowed. -/
theorem eventually_pathBound {c : ℝ} (hc : 0 ≤ c) (n C : ℕ) (hC : 1 ≤ C) :
    ∃ b₁ : ℝ, ∀ b : ℝ, b₁ ≤ b → ∀ᶠ L : ℕ in atTop, pathBound c b n L (C * Nat.log 2 L) ≤ 1 ∧
      2 * ((cube (n + 2) L).card * pathBound c b n L (C * Nat.log 2 L)) ≤ err n L := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (n + 1) + (n + 2) + (4 * n + 14) + 1 := ⟨_, rfl⟩
  refine ⟨max (c + 4 * T) 8, fun b hb ↦ ?_⟩
  have hbc : c + 4 * (T : ℝ) ≤ b := (le_max_left _ _).trans hb
  have hb8 : (8 : ℝ) ≤ b := (le_max_right _ _).trans hb
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 8 * C + 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = c * (c + 2) * Real.exp 1 * (M : ℝ) ^ (n + 1) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop ⌈4 * (T : ℝ) ^ 2⌉₊,
    eventually_ge_atTop ⌈2 * A⌉₊] with L hL hLT hLA
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num : 1 ≤ 16) hL
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL1
  have hLT' : 4 * (T : ℝ) ^ 2 ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.2 hLT)
  have hLA' : 2 * A ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.2 hLA)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C * Nat.log 2 L := ⟨_, rfl⟩
  have hk4 : 4 ≤ Nat.log 2 L :=
    Nat.le_log_of_pow_le one_lt_two (le_trans (by norm_num) hL)
  have hkK : Nat.log 2 L ≤ K := hK ▸ Nat.le_mul_of_pos_left _ hC
  have hKL : K ≤ C * L := hK ▸ Nat.mul_le_mul_left C (Nat.log_le_self 2 L)
  have hKr : Real.log L ≤ (K : ℝ) :=
    (log_le_natLog (le_trans (by norm_num) hL)).trans (by exact_mod_cast hkK)
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast le_trans hk4 hkK
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  rw [← hK]
  -- every exponential is at most `exp 1 * L ^ (-T)`
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 1 * ((L : ℝ) ^ T)⁻¹ := ⟨_, rfl⟩
  have hexp : ∀ y : ℝ, (T : ℝ) * Real.log L - 1 ≤ y → Real.exp (-y) ≤ E := by
    intro y hy
    have e : ((L : ℝ) ^ T)⁻¹ = Real.exp (-((T : ℝ) * Real.log L)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hL0]
    rw [hE, e, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hbound : pathBound c b n L K ≤ A * (L : ℝ) ^ (n + 1) * ((L : ℝ) ^ T)⁻¹ := by
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((L + 8 * K + 1 : ℕ) : ℝ) ^ (n + 1) := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := hE ▸ by positivity
    have hsize : L + 8 * K + 1 ≤ M * L := by
      have hL' : 1 ≤ L := le_trans (by norm_num) hL
      rw [hM]
      nlinarith
    have hS1 : 1 ≤ S := by
      rw [hS]
      exact one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
    have hSM : S ≤ (M : ℝ) ^ (n + 1) * (L : ℝ) ^ (n + 1) := by
      rw [hS, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsize) _
    have hbc' : 4 * (T : ℝ) ≤ b - c := by linarith
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have hquarter : (T : ℝ) * Real.log L ≤ (b - c) * ((K : ℝ) / 4) := by
      have h1 := mul_le_mul hbc' (div_le_div_of_nonneg_right hKr (by norm_num : (0 : ℝ) ≤ 4))
        (div_nonneg hlog (by norm_num)) (le_trans (mul_nonneg (by norm_num) hT0) hbc')
      linarith
    have hbc0 : 0 ≤ b - c := le_trans (mul_nonneg (by norm_num) hT0) hbc'
    have e1 : Real.exp (-((b - c) * ((K : ℝ) / 2 - 1))) ≤ E := by
      refine hexp _ ?_
      have h3 := mul_le_mul_of_nonneg_left
        (show (K : ℝ) / 4 ≤ (K : ℝ) / 2 - 1 by linarith) hbc0
      linarith
    have e3 : Real.exp (-((b - c) * ((K : ℝ) / 2) / 2)) ≤ E := by
      refine hexp _ ?_
      have e : (b - c) * ((K : ℝ) / 2) / 2 = (b - c) * ((K : ℝ) / 4) := by ring
      linarith
    have e2 : Real.exp (-(b * (max ((L + 8 * K + 1) ^ (n + 1))
        (8 * (L + 8 * K + 1) * (L + 8 * K + 1)) : ℕ) / 8)) ≤ E := by
      refine hexp _ ?_
      have h3 : (L : ℝ) ≤ (max ((L + 8 * K + 1) ^ (n + 1))
          (8 * (L + 8 * K + 1) * (L + 8 * K + 1)) : ℕ) := by
        refine Nat.cast_le.2 (le_trans ?_ (le_max_right _ _))
        exact le_trans (by omega : L ≤ 8 * (L + 8 * K + 1))
          (Nat.le_mul_of_pos_right _ (by omega))
      have h4 : 8 * (L : ℝ) ≤ b * (max ((L + 8 * K + 1) ^ (n + 1))
          (8 * (L + 8 * K + 1) * (L + 8 * K + 1)) : ℕ) :=
        mul_le_mul hb8 h3 (Nat.cast_nonneg _) (by linarith)
      have h5 := mul_log_le hT0 hL1 hLT'
      linarith
    have e4 : ((base n L K).card : ℝ) ≤ S := by
      rw [hS]
      exact_mod_cast card_base_le (n := n) L K
    have t1 : c * S * Real.exp (-((b - c) * ((K : ℝ) / 2 - 1))) ≤ c * S * E :=
      mul_le_mul_of_nonneg_left e1 (mul_nonneg hc (by linarith))
    have t2 : E ≤ S * E := le_mul_of_one_le_left hE0 hS1
    have t3 : ((base n L K).card : ℝ) *
        Real.exp (-((b - c) * ((K : ℝ) / 2) / 2)) ≤ S * E :=
      mul_le_mul e4 e3 (Real.exp_pos _).le (by linarith)
    have t4 : pathBound c b n L K ≤ c * ((c + 2) * (S * E)) := by
      unfold pathBound
      rw [← hS]
      refine mul_le_mul_of_nonneg_left ?_ hc
      linarith
    refine t4.trans ?_
    have t5 : c * ((c + 2) * (S * E)) ≤
        c * ((c + 2) * ((M : ℝ) ^ (n + 1) * (L : ℝ) ^ (n + 1) * E)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hSM hE0) (by linarith)) hc
    refine t5.trans (le_of_eq ?_)
    rw [hA, hE]
    ring
  have hcard : ((cube (n + 2) L).card : ℝ) = (L : ℝ) ^ (n + 2) := by
    rw [← Nat.cast_pow]
    congr 1
    unfold cube
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    omega
  have herr : err n L = ((L : ℝ) ^ (4 * n + 14))⁻¹ := by
    unfold err
    rw [Real.rpow_neg hL0.le, ← Real.rpow_natCast]
    congr 2
    push_cast
    ring
  have hmain : 2 * ((L : ℝ) ^ (n + 2) * pathBound c b n L K) ≤ ((L : ℝ) ^ (4 * n + 14))⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hbound
      (show (0 : ℝ) ≤ 2 * (L : ℝ) ^ (n + 2) by positivity)
    have e : 2 * (L : ℝ) ^ (n + 2) * (A * (L : ℝ) ^ (n + 1) * ((L : ℝ) ^ T)⁻¹) =
        (2 * A / L) * ((L : ℝ) ^ (4 * n + 14))⁻¹ := by
      have eT : (L : ℝ) ^ T =
          (L : ℝ) ^ (n + 1) * (L : ℝ) ^ (n + 2) * (L : ℝ) ^ (4 * n + 14) * L := by
        rw [hT, pow_succ, pow_add, pow_add]
      rw [eT]
      have := hL0.ne'
      field_simp
    have h2 : 2 * A / L ≤ 1 := (div_le_one hL0).2 hLA'
    have h3 := mul_le_mul_of_nonneg_right h2
      (inv_nonneg.2 (pow_nonneg hL0.le (4 * n + 14)))
    linarith
  refine ⟨?_, by rw [hcard, herr]; exact hmain⟩
  have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (n + 2) := one_le_pow₀ hL1
  have h2 : ((L : ℝ) ^ (4 * n + 14))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have h3 : 0 ≤ pathBound c b n L K := by
    unfold pathBound
    refine mul_nonneg hc (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hc (by positivity))
      (Real.exp_pos _).le) (Real.exp_pos _).le) (by positivity))
  have h4 := le_mul_of_one_le_left h3 h1
  linarith

/-- **The paper's inputs, from the relaxation of the stages and the wrapped resets.** -/
theorem paperInputs_of_core (hn : 1 ≤ n) (h : CoreInputs n) : PaperInputs n := by
  obtain ⟨C, hC, b₀, c₀, h⟩ := h
  obtain ⟨c, β₀, hc, _, hres⟩ := exists_end_resets hn
  obtain ⟨b₁, hb₁⟩ := eventually_pathBound hc n C hC
  refine ⟨C, hC, max (max b₀ β₀) b₁, c₀, fun b hb ↦ ?_⟩
  have hb₀ : b₀ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hbβ : β₀ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbb : b₁ ≤ b := le_trans (le_max_right _ _) hb
  obtain ⟨L₀, h⟩ := h b hb₀
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hb₁ b hbb)
  refine ⟨max (max L₀ L₁) 16, fun L hL ↦ ?_⟩
  have hL₀ : L₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL₁' : L₁ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL16 : 16 ≤ L := le_trans (le_max_right _ _) hL
  have hK : 4 ≤ C * Nat.log 2 L :=
    le_trans (Nat.le_log_of_pow_le one_lt_two (le_trans (by norm_num) hL16))
      (Nat.le_mul_of_pos_left _ hC)
  obtain ⟨hle, herr⟩ := hL₁ L hL₁'
  have hends := hres b hbβ L (C * Nat.log 2 L) hK hle (err n L) herr
  have herr0 : 0 ≤ err n L := Real.rpow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨hrel, hwrap⟩ := h L hL₀
  refine ⟨hrel, fun p hp hmax ↦ ?_, fun p' hp' p hp hlt hmin ↦ ?_, fun p hp hmin ↦ ?_⟩
  · rw [eq_topLevel hp hmax]
    exact hends.1
  · by_cases hw : Wraps p' p
    · exact hwrap p' hp' p hp hlt hmin hw
    · exact near_next herr0 (by omega) hp hlt fun t ht ↦ not_lt.1 fun htp ↦ hw ⟨t, ht, htp⟩
  · rw [eq_bottomLevel hp hmin]
    exact hends.2 _

end

end ColdIsing.Mixing
