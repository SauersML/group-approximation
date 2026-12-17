/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Greedy
public import Mathlib

/-!
# From an interval to all numbers below `1`

Laziness moves the radius `x` to `(1 - p) * x + p`, so rational `p` carry the interval of
`exists_interval` over all numbers between its lower end and `1`. Powers of walks do the rest.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace EverySpectralRadius

/-- Every number between `0` and `1` is the radius of a symmetric walk with rational weights. -/
theorem exists_law {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ (G : Type) (_ : Group G) (L : Law G), L.Symm ∧ Ratl L ∧ IsRad L r := by
  obtain ⟨a, b, ha0, hab, hb1, hI⟩ := exists_interval
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 hb1
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hj : n + 1 ≠ 0 := Nat.succ_ne_zero n
  obtain ⟨s, hs⟩ : ∃ s, s = r ^ (((n + 1 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.rpow_nonneg h0.le _
  have hsr : s ^ (n + 1) = r := by rw [hs]; exact Real.rpow_inv_natCast_pow h0.le hj
  have hbs : b < s := by
    by_contra! h2
    have h3 := pow_le_pow_left₀ hs0 h2 (n + 1)
    have h4 : b ^ (n + 1) ≤ b ^ n := pow_le_pow_of_le_one hb0 hb1.le (Nat.le_succ n)
    linarith
  have hs1 : s < 1 := by
    by_contra! h2
    have h3 : 1 ≤ s ^ (n + 1) := one_le_pow₀ h2
    linarith
  have ha1 : 0 < 1 - a := by linarith
  have hb1' : 0 < 1 - b := by linarith
  have hlt : (s - b) / (1 - b) < (s - a) / (1 - a) := by
    rw [div_lt_div_iff₀ hb1' ha1]
    have h2 := mul_pos (sub_pos.2 hab) (sub_pos.2 hs1)
    linarith
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt
  rw [div_lt_iff₀ hb1'] at hp1
  rw [lt_div_iff₀ ha1] at hp2
  have hp0 : (0 : ℝ) < p := by
    by_contra! h2
    have h3 := mul_nonneg (neg_nonneg.2 h2) hb1'.le
    linarith
  have hpl : (p : ℝ) < 1 := by
    by_contra! h2
    have h3 := mul_le_mul_of_nonneg_right h2 ha1.le
    linarith
  have hp' : 0 < 1 - (p : ℝ) := by linarith
  obtain ⟨I, hr⟩ := hI ((s - p) / (1 - p)) (by rw [lt_div_iff₀ hp']; linarith)
    (by rw [div_lt_iff₀ hp']; linarith)
  have h2 := slow_isRad hp0 hpl (HI_symm I) hr
  rw [mul_div_cancel₀ _ hp'.ne', sub_add_cancel] at h2
  have hS := slow_symm hp0 hpl (HI_symm I)
  obtain ⟨H, _, K, h3, h4, h5⟩ := exists_pow (slow (HI I) p hp0 hpl) hS
    (slow_ratl hp0 hpl rfl (HI_ratl I)) n
  refine ⟨H, inferInstance, K, h3, h4, ?_⟩
  have h6 := h2.pow hj h5
  rwa [hsr] at h6

/-- The walk on the trivial group. -/
noncomputable def triv : Law Unit where
  ι := Unit
  w _ := 1
  g _ := 1
  w_pos _ := one_pos
  w_sum := by rw [Finset.sum_const, card_univ, Fintype.card_unit, one_smul]

theorem triv_isRad : IsRad triv 1 := by
  refine ⟨zero_le_one, bdd_one _, fun q _ hq => ?_⟩
  have h1 := hq 1
  have h2 : triv.prob 1 1 = 1 := by
    rw [triv.prob_succ, triv.prob_zero]
    show ∑ _s : Unit, (1 : ℝ) * dirac (1 : Unit) = 1
    rw [Finset.sum_const, card_univ, Fintype.card_unit, one_smul, dirac_one, one_mul]
  rwa [h2, pow_one] at h1

/-- The number `1` is a radius too. -/
theorem exists_law' {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    ∃ (G : Type) (_ : Group G) (L : Law G), L.Symm ∧ Ratl L ∧ IsRad L r := by
  rcases h1.lt_or_eq with h | h
  · exact exists_law h0 h
  · rw [h]
    exact ⟨Unit, inferInstance, triv, ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩,
      fun _ => ⟨1, Rat.cast_one.symm⟩, triv_isRad⟩

end EverySpectralRadius
