/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Hotel.Fade
public import Mathlib

/-!
# Averaging finitely many moves and their inverses

A finite family of isometries contains with each `R k` its inverse `R (τ k)`; no `R k` needs to have finite order.  `halves R` is the average of the maps `(1 + R k) / 2`.

* `Moving.fade`: a high power of the average forgets each of the moves;
* `pythagoras`: many small moves are compared with a single one.  Here the errors are absolute.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Perfect

open Hotel
open scoped InnerProductSpace

noncomputable section

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {κ : Type} [Fintype κ] {R : κ → Module.End ℝ H} {τ : κ → κ}

/-- A family of isometries that contains the inverse `R (τ k)` of each member `R k`. -/
structure Moving (R : κ → Module.End ℝ H) (τ : κ → κ) : Prop where
  iso : ∀ k v, ‖R k v‖ = ‖v‖
  inv : ∀ k v, R (τ k) (R k v) = v
  invol : Function.Involutive τ

omit [Fintype κ] in
theorem Moving.adj (h : Moving R τ) (k : κ) (u v : H) : ⟪R k u, v⟫_ℝ = ⟪u, R (τ k) v⟫_ℝ := by
  have h1 := (⟨R (τ k), h.iso (τ k)⟩ : H →ₗᵢ[ℝ] H).inner_map_map (R k u) v
  change ⟪R (τ k) (R k u), R (τ k) v⟫_ℝ = _ at h1
  rw [h.inv] at h1
  exact h1.symm

omit [Fintype κ] in
theorem Moving.norm_sq (h : Moving R τ) (k : κ) (v : H) : ‖v - R k v‖ ^ 2 = 2 * ⟪v, v - R k v⟫_ℝ := by
  rw [norm_sub_sq_real, h.iso, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

theorem Moving.symm (h : Moving R τ) (u v : H) : ⟪halves R u, v⟫_ℝ = ⟪u, halves R v⟫_ℝ := by
  rw [halves_apply, halves_apply, uavg, uavg, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (h.invol.toPerm τ) fun k => ⟪u, (1 / 2 : ℝ) • (v + R k v)⟫_ℝ)
  refine Finset.sum_congr rfl fun k _ => ?_
  show ⟪(1 / 2 : ℝ) • (u + R k u), v⟫_ℝ = ⟪u, (1 / 2 : ℝ) • (v + R (τ k) v)⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, h.adj]

theorem Moving.nonneg (h : Moving R τ) (v : H) : 0 ≤ ⟪halves R v, v⟫_ℝ := by
  rw [halves_apply, uavg, real_inner_smul_left, sum_inner]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
  have h1 := (abs_le.1 (abs_real_inner_le_norm (R k v) v)).1
  rw [h.iso] at h1
  nlinarith

variable [Nonempty κ]

theorem Moving.inner_sub (h : Moving R τ) (v : H) :
    ⟪v, v - halves R v⟫_ℝ = (Fintype.card κ : ℝ)⁻¹ * ∑ k, 1 / 4 * ‖v - R k v‖ ^ 2 := by
  rw [sub_halves, uavg, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, h.norm_sq]
  ring

theorem Moving.le_one (h : Moving R τ) (v : H) : 0 ≤ ⟪v, v - halves R v⟫_ℝ := by
  rw [h.inner_sub]
  positivity

/-- One of the moves alone is controlled by the average. -/
theorem Moving.gap (h : Moving R τ) (k : κ) (v : H) :
    ‖v - R k v‖ ^ 2 ≤ 4 * Fintype.card κ * ⟪v, v - halves R v⟫_ℝ := by
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : 4 * (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹ * ∑ k, 1 / 4 * ‖v - R k v‖ ^ 2)
      = ∑ k, ‖v - R k v‖ ^ 2 := by
    rw [← Finset.mul_sum]
    have h2 : ∀ S : ℝ, 4 * (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹ * (1 / 4 * S))
        = Fintype.card κ * (Fintype.card κ : ℝ)⁻¹ * S := fun S => by ring
    rw [h2, mul_inv_cancel₀ hc.ne', one_mul]
  rw [h.inner_sub, h1]
  exact Finset.single_le_sum (f := fun k => ‖v - R k v‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- **A high power of the average forgets each of the moves.** -/
theorem Moving.fade (h : Moving R τ) (q : ℕ) (k : κ) (v : H) :
    ‖(halves R ^ q) (v - R k v)‖ ≤ 2 * √(Fintype.card κ / (2 * q + 1)) * ‖v‖ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Fintype.card κ / (2 * q + 1) := ⟨_, rfl⟩
  have hq : (0 : ℝ) < 2 * q + 1 := by positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h1 : ∀ k u, ‖(halves R ^ q) u - R k ((halves R ^ q) u)‖ ^ 2 ≤ 4 * t * ‖u‖ ^ 2 := by
    intro k u
    have h2 := h.gap k ((halves R ^ q) u)
    have h3 := pow_gap h.symm h.nonneg h.le_one q u
    have h4 : ⟪(halves R ^ q) u, (halves R ^ q) u - halves R ((halves R ^ q) u)⟫_ℝ ≤ ‖u‖ ^ 2 / (2 * q + 1) :=
      (le_div_iff₀' hq).2 h3
    calc _ ≤ _ := h2
      _ ≤ 4 * Fintype.card κ * (‖u‖ ^ 2 / (2 * q + 1)) := by gcongr
      _ = 4 * t * ‖u‖ ^ 2 := by rw [ht]; ring
  have h2 : ‖(halves R ^ q) (v - R k v)‖ ^ 2 ≤ 4 * t * ‖v‖ ^ 2 := by
    obtain ⟨y, hy⟩ : ∃ y, y = (halves R ^ q) (v - R k v) := ⟨_, rfl⟩
    rw [← hy]
    have h3 : ‖y‖ ^ 2 = ⟪v, (halves R ^ q) y - R (τ k) ((halves R ^ q) y)⟫_ℝ := by
      rw [inner_sub_right, ← h.adj, ← inner_sub_left, ← pow_symm h.symm, ← hy, real_inner_self_eq_norm_sq]
    have h4 : ‖y‖ ^ 2 ≤ ‖v‖ * ‖(halves R ^ q) y - R (τ k) ((halves R ^ q) y)‖ := by
      rw [h3]; exact real_inner_le_norm _ _
    have h5 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ 4 * t * ‖v‖ ^ 2 * ‖y‖ ^ 2 := by
      calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖v‖ * ‖(halves R ^ q) y - R (τ k) ((halves R ^ q) y)‖) ^ 2 := by gcongr
        _ = ‖v‖ ^ 2 * ‖(halves R ^ q) y - R (τ k) ((halves R ^ q) y)‖ ^ 2 := by ring
        _ ≤ ‖v‖ ^ 2 * (4 * t * ‖y‖ ^ 2) := by gcongr; exact h1 (τ k) y
        _ = _ := by ring
    rcases (sq_nonneg ‖y‖).eq_or_lt with h6 | h6
    · rw [← h6]; positivity
    · exact le_of_mul_le_mul_right h5 h6
  rw [← ht]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt ht0]
  linarith

/-! ### Pythagoras -/

theorem contr_of_sq_le {L : Module.End ℝ H} (hp : ∀ u, ‖L u‖ ^ 2 ≤ ⟪L u, u⟫_ℝ) (v : H) : ‖L v‖ ≤ ‖v‖ := by
  have h3 := (hp v).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (L v)).eq_or_lt with h4 | h4
  · rw [← h4]; exact norm_nonneg v
  · exact le_of_mul_le_mul_left (by rw [← sq]; exact h3) h4

/-- **Many rooms are no louder than one move.**  `A i` runs a program in room `i`, `B` in all rooms at once,
`R i` in all rooms but room `i`; `L i` nearly forgets the other rooms, with an error of at most `e`. -/
theorem pythagoras {I : Type} [Fintype I] [DecidableEq I] {A R L : I → Module.End ℝ H} {B : Module.End ℝ H}
    (hA : ∀ i v, ‖A i v‖ = ‖v‖) (hR : ∀ i v, A i (R i v) = B v)
    (hs : ∀ i u v, ⟪L i u, v⟫_ℝ = ⟪u, L i v⟫_ℝ) (hp : ∀ i u, ‖L i u‖ ^ 2 ≤ ⟪L i u, u⟫_ℝ)
    (hc : ∀ i v, L i (A i v) = A i (L i v)) {Z : H} {c e : ℝ} (hc0 : 0 ≤ c) (he : 0 ≤ e)
    (hZ : ∀ i, ‖Z - A i Z‖ ≤ c) (h1 : ∀ i k, i ≠ k → ‖L k (L i Z - A i (L i Z))‖ ≤ e)
    (h2 : ∀ i, ‖L i (Z - R i Z)‖ ≤ e) :
    ∑ i, ‖L i Z - A i (L i Z)‖ ^ 2
      ≤ ‖Z - B Z‖ ^ 2 + (Fintype.card I ^ 2 + 2 * Fintype.card I) * (c * e) := by
  have hce : 0 ≤ c * e := mul_nonneg hc0 he
  obtain ⟨u, hu⟩ : ∃ u, u = Z - B Z := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : I → H, y = fun i => L i Z - A i (L i Z) := ⟨_, rfl⟩
  have hyi : ∀ i, y i = L i (Z - A i Z) := fun i => by simp only [hy, map_sub, hc]
  -- the disturbances and the single move
  have h3 : ∀ i, ‖y i‖ ^ 2 - c * e ≤ ⟪y i, u⟫_ℝ := by
    intro i
    have e1 : u = (Z - A i Z) + A i (Z - R i Z) := by rw [hu, map_sub, hR]; abel
    have e2 : ⟪y i, A i (Z - R i Z)⟫_ℝ = ⟪Z - A i Z, A i (L i (Z - R i Z))⟫_ℝ := by
      rw [hyi, hs, hc]
    have h4 : |⟪Z - A i Z, A i (L i (Z - R i Z))⟫_ℝ| ≤ c * e := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hA]
      exact mul_le_mul (hZ i) (h2 i) (norm_nonneg _) hc0
    have h5 := hp i (Z - A i Z)
    rw [e1, inner_add_right, e2]
    rw [← hyi] at h5
    linarith [(abs_le.1 h4).1]
  -- the disturbances of two rooms
  have h4 : ∀ i k, i ≠ k → ⟪y i, y k⟫_ℝ ≤ c * e := by
    intro i k hik
    have e1 : ⟪y i, y k⟫_ℝ = ⟪L k (y i), Z - A k Z⟫_ℝ := by rw [hs k, ← hyi k]
    have h5 : ‖L k (y i)‖ ≤ e := by
      have h6 := h1 i k hik
      simpa only [hy] using h6
    rw [e1]
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖L k (y i)‖ * ‖Z - A k Z‖ ≤ e * c := mul_le_mul h5 (hZ k) (norm_nonneg _) he
      _ = c * e := mul_comm _ _
  have h5 : ∀ i, ∑ k, ⟪y i, y k⟫_ℝ ≤ ‖y i‖ ^ 2 + Fintype.card I * (c * e) := by
    intro i
    have h6 : ∀ k, ⟪y i, y k⟫_ℝ ≤ (if k = i then ‖y i‖ ^ 2 else 0) + c * e := by
      intro k
      by_cases hk : k = i
      · rw [ite_eq_left hk, hk, real_inner_self_eq_norm_sq]; linarith
      · rw [ite_eq_right hk, zero_add]; exact h4 i k (Ne.symm hk)
    refine (Finset.sum_le_sum fun k _ => h6 k).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  -- the square of the difference
  have h6 : ‖u - ∑ i, y i‖ ^ 2 = ‖u‖ ^ 2 - 2 * ∑ i, ⟪y i, u⟫_ℝ + ∑ i, ∑ k, ⟪y i, y k⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sum, ← real_inner_self_eq_norm_sq (∑ i, y i), sum_inner]
    simp only [inner_sum]
    rw [Finset.sum_congr rfl fun i _ => real_inner_comm (y i) u]
  have h7 : ∑ i, (‖y i‖ ^ 2 - c * e) ≤ ∑ i, ⟪y i, u⟫_ℝ := Finset.sum_le_sum fun i _ => h3 i
  have h8 : ∑ i, ∑ k, ⟪y i, y k⟫_ℝ ≤ ∑ i, (‖y i‖ ^ 2 + Fintype.card I * (c * e)) :=
    Finset.sum_le_sum fun i _ => h5 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h7
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h8
  have h9 := sq_nonneg ‖u - ∑ i, y i‖
  have e3 : ∑ i, ‖L i Z - A i (L i Z)‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by simp only [hy]
  rw [e3, ← hu]
  nlinarith

end

end LocallyIndicableNonsofic.Perfect
