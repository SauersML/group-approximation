/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.PlusStart

/-!
# The start from all plus: any accuracy, and an exponent that does not depend on the temperature

The setting is that of `ColdIsingPlusStart.Ising.PlusStart`: the Glauber dynamics of the Ising model
in the box `{1, …, L}^d` with plus outside, started from all plus.

* `tv_plus_start_pow`: let `d ≥ 2`, `b ≥ 2 * log (128 * d ^ 2)` and `K ≥ 0`.  For all large `L` the
  distance from the equilibrium is at most `L ^ (-K)` at all times
  `t ≥ L ^ (33 * d + 12 * K + 14)`.

The exponent does not depend on `b`, for this reason.  In `PlusStart.tv_plus_start_le` the contours
with up to `n` plaquettes are treated one by one, where `n` is free.  The other contours cost an
error of about `exp (-b * n / 2)`, and the time needed is about `exp (3 * b * n)`.  So the error
`L ^ (-κ)` is reached with a number `n` of about `2 * κ * log L / b`, and then the time is a power
of `L` whose exponent is a multiple of `κ`.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Bubbles (coldFrom)
open ColdIsing.Frame (gibbs glauber cube)

namespace ColdIsing.PlusStart

noncomputable section

variable {d : ℕ}

/-- The choice of the constants.  Here `exp x` is the side of the box, `V` is the number of its
sites, `D` is the dimension, and `κ = K + 5 / 2 * D + 1`. -/
theorem power_bound {b c₀ x D B V T K κ : ℝ} {n : ℕ} (hx : 0 ≤ x) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hκ : κ = K + 5 / 2 * D + 1) (hB : 0 ≤ B) (hV : V = Real.exp (D * x))
    (hBx : 8 * B ≤ Real.exp x) (hbx : 3 * b + κ ≤ x) (hn : 2 * κ * x ≤ (b - c₀) * n)
    (hn' : 3 * b * n ≤ 12 * κ * x + 3 * b)
    (hT : Real.exp (x * (33 * D + 12 * K + 14)) ≤ T) :
    4 * V * (V * (B * (Real.exp (-(T / V / (V ^ 2 * Real.exp (3 * b * n)))) +
      √(V * Real.exp (-(b - c₀) * n))))) ≤ Real.exp (x * -K) := by
  have hDx : 0 ≤ D * x := mul_nonneg hD hx
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    linarith
  have hV0 : 0 < V := by
    rw [hV]
    exact Real.exp_pos _
  -- the time
  have h1 : Real.exp (x + κ) ≤ T / V / (V ^ 2 * Real.exp (3 * b * n)) := by
    have hden : V * (V ^ 2 * Real.exp (3 * b * n)) =
        Real.exp (D * x + (D * x + D * x + 3 * b * n)) := by
      rw [hV, pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    rw [div_div, hden, le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.2 ?_) hT
    have h : 12 * κ * x = 12 * (K * x) + 30 * (D * x) + 12 * x := by
      rw [hκ]
      ring
    have h' : x * (33 * D + 12 * K + 14) = 33 * (D * x) + 12 * (K * x) + 14 * x := by ring
    linarith
  have h2 : κ * x ≤ Real.exp (x + κ) := by
    have h : (x + 1) * (κ + 1) ≤ Real.exp x * Real.exp κ :=
      mul_le_mul (Real.add_one_le_exp x) (Real.add_one_le_exp κ) (by linarith)
        (Real.exp_pos x).le
    have h' : (x + 1) * (κ + 1) = κ * x + x + κ + 1 := by ring
    rw [Real.exp_add]
    linarith
  have h3 : Real.exp (-(T / V / (V ^ 2 * Real.exp (3 * b * n)))) ≤
      Real.exp (1 / 2 * (D * x) - κ * x) :=
    Real.exp_le_exp.2 ((neg_le_neg (h2.trans h1)).trans (by linarith))
  -- the long contours
  have h4 : √(V * Real.exp (-(b - c₀) * n)) ≤ Real.exp (1 / 2 * (D * x) - κ * x) := by
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    rw [hV, pow_two, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h : -(b - c₀) * (n : ℝ) = -((b - c₀) * n) := neg_mul _ _
    have h' : 2 * κ * x = κ * x + κ * x := by ring
    linarith
  -- both together
  have h5 : 0 ≤ 4 * V * (V * B) := mul_nonneg (by linarith) (mul_nonneg hV0.le hB)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (1 / 2 * (D * x) - κ * x) := ⟨_, rfl⟩
  rw [← hE] at h3 h4
  have h6 : V * V * E * Real.exp x = Real.exp (x * -K) := by
    rw [hV, hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    rw [hκ]
    ring
  have h7 : 0 ≤ V * V * E := by
    rw [hE]
    exact mul_nonneg (mul_nonneg hV0.le hV0.le) (Real.exp_pos _).le
  calc 4 * V * (V * (B * (Real.exp (-(T / V / (V ^ 2 * Real.exp (3 * b * n)))) +
        √(V * Real.exp (-(b - c₀) * n)))))
      = 4 * V * (V * B) * (Real.exp (-(T / V / (V ^ 2 * Real.exp (3 * b * n)))) +
          √(V * Real.exp (-(b - c₀) * n))) := by ring
    _ ≤ 4 * V * (V * B) * (E + E) := mul_le_mul_of_nonneg_left (add_le_add h3 h4) h5
    _ = V * V * E * (8 * B) := by ring
    _ ≤ V * V * E * Real.exp x := mul_le_mul_of_nonneg_left hBx h7
    _ = Real.exp (x * -K) := h6

/-- The number `n` of plaquettes up to which the contours are treated one by one: it is large enough
for the error, and small enough for the time. -/
theorem exists_count {b c₀ x κ : ℝ} (hc : 0 < c₀) (hb : 2 * c₀ ≤ b) (hx : 0 ≤ x) (hκ : 0 ≤ κ) :
    ∃ n : ℕ, 2 * κ * x ≤ (b - c₀) * n ∧ 3 * b * n ≤ 12 * κ * x + 3 * b := by
  have hb4 : 0 < b - c₀ := by linarith
  have hb5 : 0 ≤ 3 * b := by linarith
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ y * (b - c₀) = 2 * κ * x :=
    ⟨2 * κ * x / (b - c₀), div_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ) hx) hb4.le,
      div_mul_cancel₀ _ hb4.ne'⟩
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · rw [← hy, mul_comm y]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil y) hb4.le
  · have h1 : 3 * b * (⌈y⌉₊ : ℝ) ≤ 3 * b * (y + 1) :=
      mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hy0).le hb5
    have h2 : 0 ≤ y * (b - 2 * c₀) := mul_nonneg hy0 (sub_nonneg.2 hb)
    have h3 : 12 * κ * x = 6 * (y * (b - c₀)) := by
      rw [hy]
      ring
    have h4 : 6 * (y * (b - c₀)) + 3 * b - 3 * b * (y + 1) = 3 * (y * (b - 2 * c₀)) := by ring
    linarith

/-- **The start from all plus, with any accuracy.**  Let `d ≥ 2` and `b ≥ 2 * log (128 * d ^ 2)`.
For each `K ≥ 0` and all large `L` the dynamics in the box of side `L` with plus outside, started
from all plus, is within `L ^ (-K)` of its equilibrium at all times
`t ≥ L ^ (33 * d + 12 * K + 14)`.  The exponent does not depend on `b`. -/
theorem tv_plus_start_pow (hd : 2 ≤ d) {b K : ℝ} (hb : 2 * Real.log (128 * (d : ℝ) ^ 2) ≤ b)
    (hK : 0 ≤ K) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ t : ℝ, (L : ℝ) ^ (33 * (d : ℝ) + 12 * K + 14) ≤ t →
      tv (fun τ ↦ semigroup (glauber b (fun _ ↦ true) (cube d L)) t (fun _ ↦ true) τ)
        (gibbs b (fun _ ↦ true) (cube d L)) ≤ (L : ℝ) ^ (-K) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hb2 : 2 * coldFrom d ≤ b := hb
  have hc : 0 < coldFrom d := by
    have h : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (one_le_two.trans hd))
    exact Real.log_pos (by linarith)
  have hb3 : coldFrom d ≤ b := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = K + 5 / 2 * d + 1 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    linarith
  have hB : 0 ≤ 1 + Real.exp (2 * d * b) := (add_pos one_pos (Real.exp_pos _)).le
  refine ⟨⌈8 * (1 + Real.exp (2 * d * b)) + Real.exp (3 * b + κ)⌉₊, fun L hL t ht ↦ ?_⟩
  have hL1 : 8 * (1 + Real.exp (2 * d * b)) + Real.exp (3 * b + κ) ≤ L :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 hL)
  have hL2 : 8 * (1 + Real.exp (2 * d * b)) ≤ L := by
    have h := Real.exp_pos (3 * b + κ)
    linarith
  have hL3 : Real.exp (3 * b + κ) ≤ L := by linarith
  have hL4 : (0 : ℝ) < L := (Real.exp_pos _).trans_le hL3
  have he : Real.exp (Real.log L) = L := Real.exp_log hL4
  have hx' : 3 * b + κ ≤ Real.log L := by rwa [← Real.exp_le_exp, he]
  have hx : 0 ≤ Real.log L := by linarith
  have hV : ((cube d L).card : ℝ) = Real.exp (d * Real.log L) := by
    rw [card_cube, Nat.cast_pow, Real.exp_natCast_mul, he]
  have hne : (cube d L).Nonempty := by
    rw [← Finset.card_pos, card_cube]
    exact pow_pos (Nat.cast_pos.1 hL4) d
  rw [Real.rpow_def_of_pos hL4] at ht ⊢
  obtain ⟨m, hn, hn'⟩ := exists_count hc hb2 hx hκ0
  have h := tv_plus_start_le hd hb3 hne (Contours.escapes_box (0 : ZMod 2) 1 (L : ℤ)) m
    ((Real.exp_pos _).le.trans ht)
  exact h.trans (power_bound hx hd0 hK hκ hB hV (by rwa [he]) hx' hn hn' ht)

end

end ColdIsing.PlusStart
