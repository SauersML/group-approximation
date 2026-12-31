/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.PlusStartPower
public import ColdIsingBox.Mixing.WorstStart

/-!
# Polynomial mixing from every start follows from the chain of equilibria

`HasChain d` is the part of the argument that is not yet proved here: a chain of polynomially many
stages, from a stage with all spins frozen to the box with plus outside, each with a weak Poincaré
inequality or being a reset. `mixes_of_hasChain` proves the rest.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open ColdIsing.Stages
open ColdIsing.PlusStart (frozen)
open ColdIsing.Frame (cube)

namespace ColdIsing.Mixing

noncomputable section

/-- **The missing input.** In `ℤ^d`, for large `b` and all large `L`, there is a chain of at most
`L ^ c₁` steps from a stage without free sites to the box of side `L` with plus outside. Each warm
step has a weak Poincaré inequality with the constant `L ^ (c₀ * b)`, and the errors are below
`L ^ (-2 * (c₁ + d + 1))`. -/
def HasChain (d : ℕ) : Prop :=
  ∃ b₀ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ (n : ℕ) (s₀ : Stage d), (n : ℝ) ≤ (L : ℝ) ^ c₁ ∧ s₀.free = ∅ ∧
      Low (frozen (cube d L)) s₀ ∧
      Chain b ((L : ℝ) ^ (c₀ * b)) ((L : ℝ) ^ (-(2 * (c₁ + d + 1))))
        (1 + Real.exp (2 * d * b)) ((L : ℝ) ^ (-(2 * (c₁ + d + 1))))
        (frozen (cube d L)) s₀ n (frozen (cube d L))

/-- The error of the chain: `y` is the time of one stage divided by the constant. -/
theorem error_bound {L c₁ D K B n y : ℝ} (hL : 1 ≤ L) (hLK : 4 * K ^ 2 ≤ L) (hc : 0 ≤ c₁)
    (hD : 2 ≤ D) (hK : K = c₁ + D + 1) (hB : 0 ≤ B) (hn0 : 0 ≤ n) (hn : n ≤ L ^ c₁)
    (hy : L ≤ y) :
    L ^ D * (n * (B * (Real.exp (-y) + √(L ^ (-(2 * (c₁ + D + 1))))) + L ^ (-(2 * (c₁ + D + 1))))) ≤
      (2 * B + 1) / L := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hK0 : 0 ≤ K := by
    rw [hK]
    linarith
  have hlog : K * Real.log L ≤ L := by
    have h1 : Real.log (√L) ≤ √L - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hL0)
    rw [Real.log_sqrt hL0.le] at h1
    have h2 : 2 * K ≤ √L := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    have h3 : √L * √L = L := Real.mul_self_sqrt hL0.le
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg L)
    have h5 := mul_le_mul_of_nonneg_left h1 hK0
    have h6 := Real.sqrt_nonneg L
    linarith [mul_nonneg hK0 h6]
  have h1 : Real.exp (-y) ≤ L ^ (-K) := by
    rw [Real.rpow_def_of_pos hL0, Real.exp_le_exp]
    linarith
  have h2 : √(L ^ (-(2 * (c₁ + D + 1)))) = L ^ (-K) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le, hK]
    congr 1
    ring
  have h3 : L ^ (-(2 * (c₁ + D + 1))) ≤ L ^ (-K) :=
    Real.rpow_le_rpow_of_exponent_le hL (by rw [hK]; linarith)
  have hq : 0 ≤ L ^ (-K) := Real.rpow_nonneg hL0.le _
  have h4 : B * (Real.exp (-y) + √(L ^ (-(2 * (c₁ + D + 1))))) + L ^ (-(2 * (c₁ + D + 1))) ≤
      (2 * B + 1) * L ^ (-K) := by
    rw [h2]
    have h5 := mul_le_mul_of_nonneg_left h1 hB
    linarith
  have h6 : 0 ≤ (2 * B + 1) * L ^ (-K) := mul_nonneg (by linarith) hq
  have h7 : n * (B * (Real.exp (-y) + √(L ^ (-(2 * (c₁ + D + 1))))) +
      L ^ (-(2 * (c₁ + D + 1)))) ≤
      L ^ c₁ * ((2 * B + 1) * L ^ (-K)) :=
    (mul_le_mul_of_nonneg_left h4 hn0).trans (mul_le_mul_of_nonneg_right hn h6)
  refine (mul_le_mul_of_nonneg_left h7 (Real.rpow_nonneg hL0.le _)).trans ?_
  have h8 : L ^ D * (L ^ c₁ * L ^ (-K)) ≤ L⁻¹ := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by rw [hK]; linarith)
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * B + 1 by linarith)
  rw [div_eq_mul_inv]
  linarith

/-- **Every start.** Given the chain of equilibria, the dynamics in the box with plus outside is
within `1 / 4` of equilibrium from every start, at all times from a power of `L` on. -/
theorem mixes_of_hasChain {d : ℕ} (hd : 2 ≤ d) (h : HasChain d) :
    ∃ b₀ c : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (σ : (frozen (cube d L)).Config) (t : ℝ), (L : ℝ) ^ (c * b) ≤ t →
        tv (fun τ ↦ semigroup (dyn b (frozen (cube d L))) t σ τ) (law b (frozen (cube d L))) ≤
          1 / 4 := by
  obtain ⟨b₀, c₀, c₁, hc₀, hc₁, h⟩ := h
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨max b₀ (max 1 (2 * Real.log (128 * (d : ℝ) ^ 2))), c₀ + c₁ + 45 * d + 27,
    fun b hb ↦ ?_⟩
  have hb0' : b₀ ≤ b := (le_max_left _ _).trans hb
  have hb1 : 1 ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb2 : 2 * Real.log (128 * (d : ℝ) ^ 2) ≤ b :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  obtain ⟨L₁, h₁⟩ := h b hb0'
  obtain ⟨L₂, h₂⟩ := ColdIsing.PlusStart.tv_plus_start_pow hd hb2
    (K := (d : ℝ) + 1) (by linarith)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + Real.exp (2 * d * b) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact (add_pos one_pos (Real.exp_pos _)).le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = c₁ + d + 1 := ⟨_, rfl⟩
  refine ⟨max (max L₁ L₂) (max ⌈4 * K ^ 2⌉₊ ⌈32 * (B + 1)⌉₊), fun L hL σ t ht ↦ ?_⟩
  have hLa : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLb : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLK : 4 * K ^ 2 ≤ L := (Nat.le_ceil _).trans
    (Nat.cast_le.2 (((le_max_left _ _).trans (le_max_right _ _)).trans hL))
  have hLB : 32 * (B + 1) ≤ L := (Nat.le_ceil _).trans
    (Nat.cast_le.2 (((le_max_right _ _).trans (le_max_right _ _)).trans hL))
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
  obtain ⟨n, s₀, hn, hs₀, hlow, hch⟩ := h₁ L hLa
  generalize hc : frozen (cube d L) = c at hlow hch σ ⊢
  have hcout : ∀ v, c.out v = true := by
    intro v
    rw [← hc]
    rfl
  have hcard : (c.free.card : ℝ) = (L : ℝ) ^ (d : ℝ) := by
    rw [← hc, Real.rpow_natCast]
    change (((cube d L).card : ℕ) : ℝ) = _
    rw [ColdIsing.PlusStart.card_cube, Nat.cast_pow]
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hch
    have h3 : c = s₀ := by
      cases hch
      rfl
    have h4 : c.free.card = 0 := by rw [h3, hs₀, card_empty]
    rw [h4, Nat.cast_zero] at hcard
    exact (Real.rpow_pos_of_pos hL0 (d : ℝ)).ne hcard
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  have ht0 : 0 ≤ t := (Real.rpow_nonneg hL0.le _).trans ht
  have htn : 0 ≤ t / n := div_nonneg ht0 hn'.le
  have hα : 0 < (L : ℝ) ^ (c₀ * b) := Real.rpow_pos_of_pos hL0 _
  obtain ⟨_, ν, hν, hE, hbelow⟩ := hch.follow hb0 hcout hα (Real.rpow_nonneg hL0.le _)
    (add_pos one_pos (Real.exp_pos _)).le (Real.rpow_nonneg hL0.le _) htn hlow
  have hstart : Below s₀ c (law b s₀) (point (fun _ ↦ false : c.Config)) := by
    intro f g hfg
    rw [mean_point]
    have h3 : mean (law b s₀) f ≤ ∑ τ, law b s₀ τ * g (fun _ ↦ false) := by
      refine sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hfg τ _ fun v ↦ ?_)
        ((isProbability_law b s₀).nonneg τ)
      by_cases hv : v ∈ c.free
      · have hv' : v ∉ s₀.free := by
          rw [hs₀]
          exact notMem_empty v
        rw [fill_of_notMem τ hv', hlow v hv hv']
        exact minus_le _
      · rw [fill_of_notMem (s := c) _ hv, hcout v]
        exact le_plus _
    rwa [← sum_mul, (isProbability_law b s₀).sum_eq_one, one_mul] at h3
  have hle := hbelow _ hstart
  have em : (n : ℝ) * (t / n) = t := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hn'.ne']
  rw [em, push_point] at hle
  have hP : tv (fun τ ↦ semigroup (dyn b c) t (fun _ ↦ true) τ) (law b c) ≤
      (L : ℝ) ^ (-((d : ℝ) + 1)) := by
    have h3 := h₂ L hLb t (le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by
      have h4 : 0 ≤ c₀ + c₁ + 45 * d + 27 := by linarith
      have h5 := le_mul_of_one_le_right h4 hb1
      linarith)) ht)
    rw [ColdIsing.Spins.gibbs_eq, ColdIsing.Spins.glauber_eq] at h3
    rw [← hc]
    exact h3
  have hfinal := tv_any_start_le hb0 ht0 c σ hP hν hE
    fun f hf ↦ hle f f (le_of_fill_le hf)
  have hy : (L : ℝ) ≤ t / n / (L : ℝ) ^ (c₀ * b) := by
    rw [div_div, le_div_iff₀ (mul_pos hn' hα)]
    refine le_trans ?_ ht
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hα.le) hL0.le).trans ?_
    have e : (L : ℝ) * ((L : ℝ) ^ c₁ * (L : ℝ) ^ (c₀ * b)) =
        (L : ℝ) ^ (1 + (c₁ + c₀ * b)) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
    have h4 := le_mul_of_one_le_right hc₁ hb1
    have h5 : 1 ≤ (45 * (d : ℝ) + 27) * b :=
      one_le_mul_of_one_le_of_one_le (by linarith) hb1
    linarith
  have herr := error_bound hL1 hLK hc₁ hD hK hB0 hn'.le hn hy
  rw [← hB] at hfinal
  have hP' : (L : ℝ) ^ (d : ℝ) * (L : ℝ) ^ (-((d : ℝ) + 1)) = 1 / L := by
    rw [← Real.rpow_add hL0, one_div, ← Real.rpow_neg_one]
    congr 1
    ring
  have hsum : 4 * (1 / (L : ℝ)) + 4 * ((2 * B + 1) / L) ≤ 1 / 4 := by
    have e : 4 * (1 / (L : ℝ)) + 4 * ((2 * B + 1) / L) = 8 * (B + 1) / L := by ring
    rw [e, div_le_iff₀ hL0]
    linarith
  refine hfinal.trans ?_
  rw [hcard]
  linarith

end

end ColdIsing.Mixing
