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
    (∀ p ∈ levels n L (C * L), ∀ i, 1 ≤ i → i ≤ 4 * L →
      Relaxes b ((L : ℝ) ^ (c₀ * b)) (err n L) (desc L (C * L) p i)) ∧
    (∀ p' ∈ levels n L (C * L), ∀ p ∈ levels n L (C * L), p' < p →
      (∀ r ∈ levels n L (C * L), p' < r → p ≤ r) → Wraps p' p →
        Near b (err n L) (frozen (cube (n + 2) L)) (desc L (C * L) p (4 * L))
          (desc L (C * L) p' 0))

/-- The relaxation of the stages alone: Proposition 2 of the paper. -/
def DescentRelaxes (n : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ b₀ c₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ p ∈ levels n L (C * L), ∀ i, 1 ≤ i → i ≤ 4 * L →
      Relaxes b ((L : ℝ) ^ (c₀ * b)) (err n L) (desc L (C * L) p i)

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

/-- A power times `exp (-L / 4)` is eventually small. -/
theorem eventually_exp_small (s A : ℝ) :
    ∀ᶠ L : ℕ in atTop, A * ((L : ℝ) ^ s * Real.exp (-(1 / 4) * L)) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (1 / 4) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul A
  rw [mul_zero] at h'
  exact (h'.eventually_le_const one_pos)

/-- The bound for the deep paths is eventually smaller than the errors that are allowed. -/
theorem eventually_pathBound {c b : ℝ} (hc : 0 ≤ c) (hb : c + 1 ≤ b) (hb8 : 8 ≤ b) (n C : ℕ)
    (hC : 1 ≤ C) : ∀ᶠ L : ℕ in atTop, pathBound c b n L (C * L) ≤ 1 ∧
      2 * ((cube (n + 2) L).card * pathBound c b n L (C * L)) ≤ err n L := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 8 * C + 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = c * (c + 2) * Real.exp 1 * (M : ℝ) ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ,
      m = 10 * ((((n + 2 : ℕ) : ℝ) + 2) + ((n + 2 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  filter_upwards [eventually_exp_small ((n + 1 : ℕ) : ℝ) A,
    eventually_exp_small (((n + 1 : ℕ) : ℝ) + ((n + 2 : ℕ) : ℝ) + m) (2 * A),
    eventually_ge_atTop 8] with L h1 h2 hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num : 1 ≤ 8) hL
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL1
  -- the bound is at most a power times `exp (-L / 4)`
  have hbound : pathBound c b n L (C * L) ≤
      A * ((L : ℝ) ^ ((n + 1 : ℕ) : ℝ) * Real.exp (-(1 / 4) * L)) := by
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 1 * Real.exp (-(1 / 4) * L) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((L + 8 * (C * L) + 1 : ℕ) : ℝ) ^ (n + 1) := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := hE ▸ by positivity
    have hsize : L + 8 * (C * L) + 1 ≤ M * L := by
      rw [hM]
      nlinarith
    have hS1 : 1 ≤ S := by
      rw [hS]
      exact one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
    have hSM : S ≤ (M : ℝ) ^ (n + 1) * (L : ℝ) ^ (n + 1) := by
      rw [hS, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsize) _
    have hK : (L : ℝ) ≤ ((C * L : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left L hC
    have hK8 : (8 : ℝ) ≤ ((C * L : ℕ) : ℝ) := le_trans (by exact_mod_cast hL) hK
    have hexp : ∀ y : ℝ, (L : ℝ) / 4 - 1 ≤ y → Real.exp (-y) ≤ E := by
      intro y hy
      rw [hE, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have e1 : Real.exp (-((b - c) * (((C * L : ℕ) : ℝ) / 2 - 1))) ≤ E := by
      refine hexp _ ?_
      have h3 : 1 * (((C * L : ℕ) : ℝ) / 2 - 1) ≤ (b - c) * (((C * L : ℕ) : ℝ) / 2 - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have e3 : Real.exp (-((b - c) * (((C * L : ℕ) : ℝ) / 2) / 2)) ≤ E := by
      refine hexp _ ?_
      have h3 : 1 * (((C * L : ℕ) : ℝ) / 2) ≤ (b - c) * (((C * L : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have e2 : Real.exp (-(b * (max ((L + 8 * (C * L) + 1) ^ (n + 1))
        (8 * (L + 8 * (C * L) + 1) * (L + 8 * (C * L) + 1)) : ℕ) / 8)) ≤ E := by
      refine hexp _ ?_
      have h3 : (L : ℝ) ≤ (max ((L + 8 * (C * L) + 1) ^ (n + 1))
          (8 * (L + 8 * (C * L) + 1) * (L + 8 * (C * L) + 1)) : ℕ) := by
        refine Nat.cast_le.2 (le_trans ?_ (le_max_right _ _))
        exact le_trans (by omega : L ≤ 8 * (L + 8 * (C * L) + 1))
          (Nat.le_mul_of_pos_right _ (by omega))
      have h4 : 8 * (L : ℝ) ≤ b * (max ((L + 8 * (C * L) + 1) ^ (n + 1))
          (8 * (L + 8 * (C * L) + 1) * (L + 8 * (C * L) + 1)) : ℕ) :=
        mul_le_mul hb8 h3 (Nat.cast_nonneg _) (by linarith)
      linarith
    have e4 : ((base n L (C * L)).card : ℝ) ≤ S := by
      rw [hS]
      exact_mod_cast card_base_le (n := n) L (C * L)
    have t1 : c * S * Real.exp (-((b - c) * (((C * L : ℕ) : ℝ) / 2 - 1))) ≤ c * S * E :=
      mul_le_mul_of_nonneg_left e1 (mul_nonneg hc (by linarith))
    have t2 : E ≤ S * E := le_mul_of_one_le_left hE0 hS1
    have t3 : ((base n L (C * L)).card : ℝ) *
        Real.exp (-((b - c) * (((C * L : ℕ) : ℝ) / 2) / 2)) ≤ S * E :=
      mul_le_mul e4 e3 (Real.exp_pos _).le (by linarith)
    have t4 : pathBound c b n L (C * L) ≤ c * ((c + 2) * (S * E)) := by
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
    rw [hA, hE, Real.rpow_natCast]
    ring
  refine ⟨hbound.trans h1, ?_⟩
  have hcard : ((cube (n + 2) L).card : ℝ) = (L : ℝ) ^ ((n + 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, ← Nat.cast_pow]
    congr 1
    unfold cube
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    omega
  rw [hcard]
  unfold err
  rw [← hm, Real.rpow_neg hL0.le, ← one_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hL0 m)]
  refine le_trans ?_ h2
  have h3 := mul_le_mul_of_nonneg_left hbound
    (show (0 : ℝ) ≤ 2 * (L : ℝ) ^ ((n + 2 : ℕ) : ℝ) * (L : ℝ) ^ m by positivity)
  refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
  rw [Real.rpow_add hL0, Real.rpow_add hL0]
  ring

/-- **The paper's inputs, from the relaxation of the stages and the wrapped resets.** -/
theorem paperInputs_of_core (hn : 1 ≤ n) (h : CoreInputs n) : PaperInputs n := by
  obtain ⟨C, hC, b₀, c₀, h⟩ := h
  obtain ⟨c, β₀, hc, _, hres⟩ := exists_end_resets hn
  refine ⟨C, hC, max (max b₀ β₀) (max (c + 1) 8), c₀, fun b hb ↦ ?_⟩
  have hb₀ : b₀ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hbβ : β₀ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbc : c + 1 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb8 : (8 : ℝ) ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
  obtain ⟨L₀, h⟩ := h b hb₀
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (eventually_pathBound hc hbc hb8 n C hC)
  refine ⟨max (max L₀ L₁) 4, fun L hL ↦ ?_⟩
  have hL₀ : L₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL₁' : L₁ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL4 : 4 ≤ L := le_trans (le_max_right _ _) hL
  have hK : 4 ≤ C * L := le_trans hL4 (Nat.le_mul_of_pos_left L hC)
  obtain ⟨hle, herr⟩ := hL₁ L hL₁'
  have hends := hres b hbβ L (C * L) hK hle (err n L) herr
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
