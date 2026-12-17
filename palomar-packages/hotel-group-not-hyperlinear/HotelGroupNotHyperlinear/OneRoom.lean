/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Corner
public import HotelGroupNotHyperlinear.Models

/-!
# One room can be made silent

`Silent.Corridor S G` is what the proof uses about the group: finitely many programs `s t`, for each of them an element `corr t`,
which runs `s t` in the rooms `1, 2, 3, …`, and the step `τ` along the corridor.  Two products are made of them:

* `rest t = τ * corr t * τ⁻¹`, which runs `s t` in the rooms `2, 3, 4, …`;
* `room t = corr t * rest t`, which runs it in room `1` alone.

The noise of the programs at a vector `v` is the sum of all `‖(s t) v - v‖ ^ 2`.

`Silent.Corridor.exists_silent`: for every `η > 0` there is one average `Λ` of group elements such that, in every action by
isometries and for every vector `v`, the noise of room `1` at `Λ v` is at most `η` times the noise of the programs at `v`.

The reason is that noise adds up.  What happens in room `1` and what happens in the rest of the corridor are independent, so their
noises add up to the noise of the corridor.  But the rest is as loud as the corridor, seen from one step further on.  So for room
`1` nothing is left.

* `Hotel.fade`: a high power of the average of all `(1 + r) / 2` forgets each of the finitely many moves `r`;
* `Hotel.pythagoras`, `Unseen.Crew.sum_rooms_le`: averaged in this way, the noises of the rooms add up to at most the noise of the
  program that runs in all of them at once, up to a small error;
* `Silent.Corridor.exists_round`: the same for the two rooms "room `1`" and "the rest";
* `Silent.Corridor.en_carry`: the step `τ⁻¹` carries the noise of the rest to the noise of the corridor.  So the next round begins
  there;
* `Silent.Corridor.exists_rounds`: after `J` rounds, `J` noises of room `1` are together at most the noise of the corridor at the
  start.  So the mean of the `J` averages does it.

The number of rounds and all the averages are chosen before the action.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## A high power of an average -/

section

namespace HotelGroupNotHyperlinear.Proof.Hotel

open scoped InnerProductSpace

noncomputable section

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An isometry with square `1`. -/
structure Flip (R : Module.End ℝ H) : Prop where
  iso : ∀ v, ‖R v‖ = ‖v‖
  sq : ∀ v, R (R v) = v

theorem Flip.symm {R : Module.End ℝ H} (h : Flip R) (u v : H) : ⟪R u, v⟫_ℝ = ⟪u, R v⟫_ℝ := by
  have h1 := (⟨R, h.iso⟩ : H →ₗᵢ[ℝ] H).inner_map_map u (R v)
  change ⟪R u, R (R v)⟫_ℝ = _ at h1
  rwa [h.sq] at h1

theorem Flip.norm_sq {R : Module.End ℝ H} (h : Flip R) (v : H) :
    ‖v - R v‖ ^ 2 = 2 * ⟪v, v - R v⟫_ℝ := by
  rw [norm_sub_sq_real, h.iso, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

/-! ### Powers of a symmetric map between `0` and `1` -/

section Power

variable {P : Module.End ℝ H}

theorem pow_symm (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (q : ℕ) (u v : H) :
    ⟪(P ^ q) u, v⟫_ℝ = ⟪u, (P ^ q) v⟫_ℝ := by
  induction q generalizing u with
  | zero => rw [pow_zero]; rfl
  | succ q ih =>
    rw [pow_succ, Module.End.mul_apply, ih, hs, ← Module.End.mul_apply, ← pow_succ', pow_succ]

/-- The numbers `c n = ⟨P ^ n v, v⟩` decrease, and their steps decrease. -/
theorem pow_steps (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (h1 : ∀ v, 0 ≤ ⟪v, v - P v⟫_ℝ) (v : H) : ∃ c : ℕ → ℝ,
      (∀ a b n, a + b = n → ⟪(P ^ a) v, (P ^ b) v⟫_ℝ = c n) ∧ Antitone c ∧
        Antitone (fun n => c n - c (n + 1)) ∧ ∀ n, 0 ≤ c (2 * n + 1) := by
  have hP : ∀ n, (P ^ (n + 1)) v = P ((P ^ n) v) := fun n => by rw [pow_succ', Module.End.mul_apply]
  have e : ∀ a b n, a + b = n → ⟪(P ^ a) v, (P ^ b) v⟫_ℝ = ⟪(P ^ n) v, v⟫_ℝ := by
    intro a b n h
    rw [← h, add_comm a b, pow_add, Module.End.mul_apply, pow_symm hs b]
  have hstep : ∀ n, ⟪(P ^ (n + 1)) v, v⟫_ℝ - ⟪(P ^ (n + 1 + 1)) v, v⟫_ℝ
      ≤ ⟪(P ^ n) v, v⟫_ℝ - ⟪(P ^ (n + 1)) v, v⟫_ℝ := by
    intro n
    obtain ⟨i, rfl | rfl⟩ := n.even_or_odd'
    · have h := real_inner_self_nonneg (x := (P ^ i) v - (P ^ (i + 1)) v)
      rw [inner_sub_left, inner_sub_right, inner_sub_right, e i i (2 * i) (by omega),
        e i (i + 1) (2 * i + 1) (by omega), e (i + 1) i (2 * i + 1) (by omega),
        e (i + 1) (i + 1) (2 * i + 1 + 1) (by omega)] at h
      linarith
    · have h := h0 ((P ^ i) v - (P ^ (i + 1)) v)
      rw [map_sub, ← hP i, ← hP (i + 1), inner_sub_left, inner_sub_right, inner_sub_right,
        e (i + 1) i (2 * i + 1) (by omega), e (i + 1) (i + 1) (2 * i + 1 + 1) (by omega),
        e (i + 1 + 1) i (2 * i + 1 + 1) (by omega),
        e (i + 1 + 1) (i + 1) (2 * i + 1 + 1 + 1) (by omega)] at h
      linarith
  have hanti : Antitone fun n => ⟪(P ^ n) v, v⟫_ℝ - ⟪(P ^ (n + 1)) v, v⟫_ℝ :=
    antitone_nat_of_succ_le hstep
  have hpos : ∀ n, 0 ≤ ⟪(P ^ n) v, v⟫_ℝ - ⟪(P ^ (n + 1)) v, v⟫_ℝ := by
    intro n
    have h := h1 ((P ^ n) v)
    rw [← hP n, inner_sub_right, e n n (2 * n) (by omega), e n (n + 1) (2 * n + 1) (by omega)] at h
    exact h.trans (hanti (by omega : n ≤ 2 * n))
  refine ⟨fun n => ⟪(P ^ n) v, v⟫_ℝ, e, antitone_nat_of_succ_le fun n => ?_, hanti, fun n => ?_⟩
  · show ⟪(P ^ (n + 1)) v, v⟫_ℝ ≤ ⟪(P ^ n) v, v⟫_ℝ
    linarith [hpos n]
  · have h := h0 ((P ^ n) v)
    rwa [← hP n, e (n + 1) n (2 * n + 1) (by omega)] at h

theorem sq_le_inner (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (h1 : ∀ v, 0 ≤ ⟪v, v - P v⟫_ℝ) (q : ℕ) (v : H) : ‖(P ^ q) v‖ ^ 2 ≤ ⟪(P ^ q) v, v⟫_ℝ := by
  obtain ⟨c, hc, ha, -, -⟩ := pow_steps hs h0 h1 v
  have h2 := hc q 0 q (by omega)
  rw [pow_zero, Module.End.one_apply] at h2
  rw [← real_inner_self_eq_norm_sq, hc q q (2 * q) (by omega), h2]
  exact ha (by omega)

theorem pow_gap (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (h1 : ∀ v, 0 ≤ ⟪v, v - P v⟫_ℝ) (q : ℕ) (v : H) :
    (2 * q + 1) * ⟪(P ^ q) v, (P ^ q) v - P ((P ^ q) v)⟫_ℝ ≤ ‖v‖ ^ 2 := by
  obtain ⟨c, hc, -, hd, hp⟩ := pow_steps hs h0 h1 v
  have h2 := hc 0 0 0 rfl
  rw [pow_zero, Module.End.one_apply, real_inner_self_eq_norm_sq] at h2
  have h3 : P ((P ^ q) v) = (P ^ (q + 1)) v := by rw [pow_succ', Module.End.mul_apply]
  rw [h3, inner_sub_right, hc q q (2 * q) (by omega), hc q (q + 1) (2 * q + 1) (by omega), h2]
  have h4 : ((2 * q + 1 : ℕ) : ℝ) * (c (2 * q) - c (2 * q + 1))
      ≤ ∑ n ∈ Finset.range (2 * q + 1), (c n - c (n + 1)) := by
    calc ((2 * q + 1 : ℕ) : ℝ) * (c (2 * q) - c (2 * q + 1))
        = ∑ _n ∈ Finset.range (2 * q + 1), (c (2 * q) - c (2 * q + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun n hn => hd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  rw [Finset.sum_range_sub'] at h4
  push_cast at h4
  linarith [hp q]

end Power

/-! ### The average of the halves -/

variable {κ : Type} [Fintype κ]

/-- The average of the maps `(1 + r) / 2`. -/
def halves (R : κ → Module.End ℝ H) : Module.End ℝ H := uavg fun k => (1 / 2 : ℝ) • (1 + R k)

theorem halves_apply (R : κ → Module.End ℝ H) (v : H) :
    halves R v = uavg fun k => (1 / 2 : ℝ) • (v + R k v) := by
  rw [halves, uavg_apply]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply]

variable {R : κ → Module.End ℝ H}

theorem halves_symm (hR : ∀ k, Flip (R k)) (u v : H) : ⟪halves R u, v⟫_ℝ = ⟪u, halves R v⟫_ℝ := by
  rw [halves_apply, halves_apply, uavg, uavg, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, (hR k).symm]

theorem halves_nonneg (hR : ∀ k, Flip (R k)) (v : H) : 0 ≤ ⟪halves R v, v⟫_ℝ := by
  rw [halves_apply, uavg, real_inner_smul_left, sum_inner]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
  have h1 := (abs_le.1 (abs_real_inner_le_norm (R k v) v)).1
  rw [(hR k).iso] at h1
  nlinarith

variable [Nonempty κ]

theorem sub_halves (v : H) : v - halves R v = uavg fun k => (1 / 2 : ℝ) • (v - R k v) := by
  calc v - halves R v = (uavg fun _ : κ => v) - uavg fun k => (1 / 2 : ℝ) • (v + R k v) := by
        rw [uavg_const, halves_apply]
    _ = _ := by
        rw [uavg_sub]
        congr 1
        funext k
        module

theorem inner_sub_halves (hR : ∀ k, Flip (R k)) (v : H) :
    ⟪v, v - halves R v⟫_ℝ = (Fintype.card κ : ℝ)⁻¹ * ∑ k, 1 / 4 * ‖v - R k v‖ ^ 2 := by
  rw [sub_halves, uavg, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, (hR k).norm_sq]
  ring

theorem halves_le_one (hR : ∀ k, Flip (R k)) (v : H) : 0 ≤ ⟪v, v - halves R v⟫_ℝ := by
  rw [inner_sub_halves hR]
  positivity

/-- One of the moves alone is controlled by the average. -/
theorem halves_gap (hR : ∀ k, Flip (R k)) (k : κ) (v : H) :
    ‖v - R k v‖ ^ 2 ≤ 4 * Fintype.card κ * ⟪v, v - halves R v⟫_ℝ := by
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : 4 * (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹ * ∑ k, 1 / 4 * ‖v - R k v‖ ^ 2)
      = ∑ k, ‖v - R k v‖ ^ 2 := by
    rw [← Finset.mul_sum]
    have h2 : ∀ S : ℝ, 4 * (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹ * (1 / 4 * S))
        = Fintype.card κ * (Fintype.card κ : ℝ)⁻¹ * S := fun S => by ring
    rw [h2, mul_inv_cancel₀ hc.ne', one_mul]
  rw [inner_sub_halves hR, h1]
  exact Finset.single_le_sum (f := fun k => ‖v - R k v‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- **A high power of the average forgets each of the moves.** -/
theorem fade (hR : ∀ k, Flip (R k)) (q : ℕ) (k : κ) (v : H) :
    ‖(halves R ^ q) (v - R k v)‖ ≤ √(Fintype.card κ / (2 * q + 1)) * ‖v - R k v‖ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Fintype.card κ / (2 * q + 1) := ⟨_, rfl⟩
  have hq : (0 : ℝ) < 2 * q + 1 := by positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h1 : ∀ u, ‖(halves R ^ q) u - R k ((halves R ^ q) u)‖ ^ 2 ≤ 4 * t * ‖u‖ ^ 2 := by
    intro u
    have h2 := halves_gap hR k ((halves R ^ q) u)
    have h3 := pow_gap (halves_symm hR) (halves_nonneg hR) (halves_le_one hR) q u
    have h4 : ⟪(halves R ^ q) u, (halves R ^ q) u - halves R ((halves R ^ q) u)⟫_ℝ ≤ ‖u‖ ^ 2 / (2 * q + 1) :=
      (le_div_iff₀' hq).2 h3
    calc _ ≤ _ := h2
      _ ≤ 4 * Fintype.card κ * (‖u‖ ^ 2 / (2 * q + 1)) := by gcongr
      _ = 4 * t * ‖u‖ ^ 2 := by rw [ht]; ring
  have h2 : ∀ u, ‖(halves R ^ q) (u - R k u)‖ ^ 2 ≤ 4 * t * ‖u‖ ^ 2 := by
    intro u
    obtain ⟨y, hy⟩ : ∃ y, y = (halves R ^ q) (u - R k u) := ⟨_, rfl⟩
    rw [← hy]
    have h3 : ‖y‖ ^ 2 = ⟪u, (halves R ^ q) y - R k ((halves R ^ q) y)⟫_ℝ := by
      rw [inner_sub_right, ← (hR k).symm, ← inner_sub_left, ← pow_symm (halves_symm hR), ← hy,
        real_inner_self_eq_norm_sq]
    have h4 : ‖y‖ ^ 2 ≤ ‖u‖ * ‖(halves R ^ q) y - R k ((halves R ^ q) y)‖ := by
      rw [h3]; exact real_inner_le_norm _ _
    have h5 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ 4 * t * ‖u‖ ^ 2 * ‖y‖ ^ 2 := by
      calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖u‖ * ‖(halves R ^ q) y - R k ((halves R ^ q) y)‖) ^ 2 := by gcongr
        _ = ‖u‖ ^ 2 * ‖(halves R ^ q) y - R k ((halves R ^ q) y)‖ ^ 2 := by ring
        _ ≤ ‖u‖ ^ 2 * (4 * t * ‖y‖ ^ 2) := by gcongr; exact h1 y
        _ = _ := by ring
    rcases (sq_nonneg ‖y‖).eq_or_lt with h6 | h6
    · rw [← h6]; positivity
    · exact le_of_mul_le_mul_right h5 h6
  have h3 : (1 / 2 : ℝ) • (v - R k v) - R k ((1 / 2 : ℝ) • (v - R k v)) = v - R k v := by
    rw [map_smul, map_sub, (hR k).sq]
    module
  have h4 := h2 ((1 / 2 : ℝ) • (v - R k v))
  rw [h3, norm_smul, mul_pow] at h4
  have h5 : ‖(1 / 2 : ℝ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [h5] at h4
  rw [← ht]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt ht0]
  linarith

/-! ### Pythagoras -/

/-- **Many rooms are no louder than one move.**  `A i` runs a program in room `i`, `B` in all rooms at once,
`R i` in all rooms but room `i`; `L i` nearly forgets the other rooms.  Then the disturbances
`L i Z - A i (L i Z)` are nearly perpendicular, and their squares add up to at most that of `Z - B Z`. -/
theorem pythagoras {I : Type} [Fintype I] [DecidableEq I] {A R L : I → Module.End ℝ H} {B : Module.End ℝ H}
    (hA : ∀ i, Flip (A i)) (hR : ∀ i v, A i (R i v) = B v)
    (hs : ∀ i u v, ⟪L i u, v⟫_ℝ = ⟪u, L i v⟫_ℝ) (hp : ∀ i u, ‖L i u‖ ^ 2 ≤ ⟪L i u, u⟫_ℝ)
    (hc : ∀ i v, L i (A i v) = A i (L i v)) {κ c : ℝ} (hκ : 0 ≤ κ)
    (h1 : ∀ i k, i ≠ k → ∀ v, ‖L k (v - A i v)‖ ≤ κ * ‖v - A i v‖)
    (h2 : ∀ i v, ‖L i (v - R i v)‖ ≤ κ * ‖v - R i v‖)
    {Z : H} (hZ : ∀ i, ‖Z - A i Z‖ ≤ c) (hZ' : ∀ i, ‖Z - R i Z‖ ≤ c) :
    ∑ i, ‖L i Z - A i (L i Z)‖ ^ 2
      ≤ ‖Z - B Z‖ ^ 2 + (Fintype.card I ^ 2 + 2 * Fintype.card I) * (κ * c ^ 2) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Fintype.card_eq_zero]
    positivity
  obtain ⟨i₀⟩ := hI
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hZ i₀)
  have hcontr : ∀ i v, ‖L i v‖ ≤ ‖v‖ := by
    intro i v
    have h3 := (hp i v).trans (real_inner_le_norm _ _)
    rcases (norm_nonneg (L i v)).eq_or_lt with h4 | h4
    · rw [← h4]; exact norm_nonneg v
    · exact le_of_mul_le_mul_left (by rw [← sq]; exact h3) h4
  obtain ⟨u, hu⟩ : ∃ u, u = Z - B Z := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : I → H, y = fun i => L i Z - A i (L i Z) := ⟨_, rfl⟩
  have hyi : ∀ i, y i = L i (Z - A i Z) := fun i => by simp only [hy, map_sub, hc]
  have hyc : ∀ i, ‖y i‖ ≤ c := fun i => by rw [hyi]; exact (hcontr i _).trans (hZ i)
  -- the disturbances and the single move
  have h3 : ∀ i, ‖y i‖ ^ 2 - κ * c ^ 2 ≤ ⟪y i, u⟫_ℝ := by
    intro i
    have e1 : u = (Z - A i Z) + A i (Z - R i Z) := by rw [hu, map_sub, hR]; abel
    have e2 : ⟪y i, A i (Z - R i Z)⟫_ℝ = ⟪Z - A i Z, A i (L i (Z - R i Z))⟫_ℝ := by
      rw [hyi, hs, hc]
    have h4 : |⟪Z - A i Z, A i (L i (Z - R i Z))⟫_ℝ| ≤ κ * c ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(hA i).iso]
      calc ‖Z - A i Z‖ * ‖L i (Z - R i Z)‖ ≤ c * (κ * c) := by
            refine mul_le_mul (hZ i) ((h2 i Z).trans ?_) (norm_nonneg _) hc0
            exact mul_le_mul_of_nonneg_left (hZ' i) hκ
        _ = κ * c ^ 2 := by ring
    have h5 := hp i (Z - A i Z)
    rw [e1, inner_add_right, e2]
    rw [← hyi] at h5
    linarith [(abs_le.1 h4).1]
  -- the disturbances of two rooms
  have h4 : ∀ i k, i ≠ k → ⟪y i, y k⟫_ℝ ≤ κ * c ^ 2 := by
    intro i k hik
    have e1 : ⟪y i, y k⟫_ℝ = ⟪L k (y i), Z - A k Z⟫_ℝ := by rw [hs k, ← hyi k]
    have e2 : y i = L i Z - A i (L i Z) := by simp only [hy]
    have h5 : ‖L k (y i)‖ ≤ κ * c := by
      have h6 := h1 i k hik (L i Z)
      rw [← e2] at h6
      exact h6.trans (mul_le_mul_of_nonneg_left (hyc i) hκ)
    rw [e1]
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖L k (y i)‖ * ‖Z - A k Z‖ ≤ (κ * c) * c := mul_le_mul h5 (hZ k) (norm_nonneg _) (by positivity)
      _ = κ * c ^ 2 := by ring
  have h5 : ∀ i, ∑ k, ⟪y i, y k⟫_ℝ ≤ ‖y i‖ ^ 2 + Fintype.card I * (κ * c ^ 2) := by
    intro i
    have h6 : ∀ k, ⟪y i, y k⟫_ℝ ≤ (if k = i then ‖y i‖ ^ 2 else 0) + κ * c ^ 2 := by
      intro k
      have h7 : 0 ≤ κ * c ^ 2 := by positivity
      by_cases hk : k = i
      · rw [if_pos hk, hk, real_inner_self_eq_norm_sq]; linarith
      · rw [if_neg hk, zero_add]; exact h4 i k (Ne.symm hk)
    refine (Finset.sum_le_sum fun k _ => h6 k).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  -- the square of the difference
  have h6 : ‖u - ∑ i, y i‖ ^ 2 = ‖u‖ ^ 2 - 2 * ∑ i, ⟪y i, u⟫_ℝ + ∑ i, ∑ k, ⟪y i, y k⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sum, ← real_inner_self_eq_norm_sq (∑ i, y i), sum_inner]
    simp only [inner_sum]
    rw [Finset.sum_congr rfl fun i _ => real_inner_comm (y i) u]
  have h7 : ∑ i, (‖y i‖ ^ 2 - κ * c ^ 2) ≤ ∑ i, ⟪y i, u⟫_ℝ := Finset.sum_le_sum fun i _ => h3 i
  have h8 : ∑ i, ∑ k, ⟪y i, y k⟫_ℝ ≤ ∑ i, (‖y i‖ ^ 2 + Fintype.card I * (κ * c ^ 2)) :=
    Finset.sum_le_sum fun i _ => h5 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h7
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h8
  have h9 := sq_nonneg ‖u - ∑ i, y i‖
  have e3 : ∑ i, ‖L i Z - A i (L i Z)‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by simp only [hy]
  rw [e3, ← hu]
  nlinarith

end

end HotelGroupNotHyperlinear.Proof.Hotel

end

/-! ## Moves that undo themselves -/

section

open Filter Matrix

open scoped Matrix ComplexOrder InnerProductSpace

namespace HotelGroupNotHyperlinear.Proof.Hotel

noncomputable section

variable {G : Type} [Group G]

/-! ### In actions by isometries -/

section Exact

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

theorem flip_gl (hΦ : IsIso Φ) {g : G} (hg : g * g = 1) : Flip (Φ (gl g)) :=
  ⟨hΦ g, fun v => by rw [gl_apply_mul, hg, gl_apply_one]⟩

end Exact

/-- The number `q`, once `n` and the constant `c` are known. -/
theorem exists_power (m a : ℝ) (ha : 0 ≤ a) : ∃ q : ℕ, a * √(m / (2 * q + 1)) ≤ 1 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (m * (a + 1) ^ 2)
  refine ⟨q, ?_⟩
  have h1 : 0 < a + 1 := by linarith
  have h2 : √(m / (2 * q + 1)) ≤ (a + 1)⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [inv_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have h3 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  calc a * √(m / (2 * q + 1)) ≤ a * (a + 1)⁻¹ := mul_le_mul_of_nonneg_left h2 ha
    _ ≤ (a + 1) * (a + 1)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 := mul_inv_cancel₀ h1.ne'

/-! ### In approximate models -/

theorem half_eq (g : G) : (1 / 2 : ℝ) • (1 + gl g) = uavg fun b : Bool => gl (if b = true then (1 : G) else g) := by
  rw [uavg, Fintype.card_bool, Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, gl_one, Nat.cast_ofNat,
    one_div]

end

end HotelGroupNotHyperlinear.Proof.Hotel

end

/-! ## Many rooms are no louder than one move -/

section

open Filter Matrix

open scoped Matrix ComplexOrder InnerProductSpace

namespace HotelGroupNotHyperlinear.Proof.Unseen

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-- Elements `s t`, their copies in `n` rooms, and elements `plus t` that run the copy in every one of these rooms. -/
structure Crew (S G : Type) [Group G] (n : ℕ) where
  s : S → G
  copy : Fin n → S → G
  plus : S → G
  copy_sq : ∀ i t, copy i t * copy i t = 1
  plus_sq : ∀ t, plus t * plus t = 1
  copy_mem : ∀ i t, copy i t ∈ Subgroup.closure (Set.range s)
  plus_mem : ∀ t, plus t ∈ Subgroup.closure (Set.range s)
  copy_comm : ∀ i j, i ≠ j → ∀ t t', Commute (copy i t) (copy j t')
  copy_comm_rest : ∀ i t t', Commute (copy i t) (plus t' * copy i t')

namespace Crew

variable {S G : Type} [Fintype S] [Group G] {n : ℕ} (D : Crew S G n)

/-- What `plus t` does outside room `i`. -/
def rest (i : Fin n) (t : S) : G := D.plus t * D.copy i t

/-- The moves outside room `i`: `(t, k)` stands for the copy of `s t` in room `k`, and `(t, i)` for `rest i t`. -/
def other (i : Fin n) (m : S × Fin n) : G := if m.2 = i then D.rest i m.1 else D.copy m.2 m.1

/-- The average of all `(1 + r) / 2`, where `r` runs through the moves outside room `i`. -/
def avgM (i : Fin n) : MonoidAlgebra ℝ G := uavg fun m : S × Fin n => (1 / 2 : ℝ) • (1 + gl (D.other i m))

/-- The average `Λ_i`. -/
def Lam (q : ℕ) (i : Fin n) : MonoidAlgebra ℝ G := D.avgM i ^ q

omit [Fintype S] in
theorem copy_mul_rest (i : Fin n) (t : S) : D.copy i t * D.rest i t = D.plus t := by
  rw [rest, (D.copy_comm_rest i t t).eq, mul_assoc, D.copy_sq, mul_one]

omit [Fintype S] in
theorem rest_sq (i : Fin n) (t : S) : D.rest i t * D.rest i t = 1 := by
  have h := D.copy_mul_rest i t
  calc D.rest i t * D.rest i t = D.plus t * (D.copy i t * D.rest i t) := mul_assoc _ _ _
    _ = 1 := by rw [h, D.plus_sq]

omit [Fintype S] in
theorem rest_mem (i : Fin n) (t : S) : D.rest i t ∈ Subgroup.closure (Set.range D.s) :=
  mul_mem (D.plus_mem t) (D.copy_mem i t)

omit [Fintype S] in
theorem other_mem (i : Fin n) (m : S × Fin n) : D.other i m ∈ Subgroup.closure (Set.range D.s) := by
  unfold other
  split_ifs
  · exact D.rest_mem _ _
  · exact D.copy_mem _ _

omit [Fintype S] in
theorem other_sq (i : Fin n) (m : S × Fin n) : D.other i m * D.other i m = 1 := by
  unfold other
  split_ifs
  · exact D.rest_sq _ _
  · exact D.copy_sq _ _

omit [Fintype S] in
/-- What commutes with the copies in the other rooms and with all `rest i t` commutes with every move outside room `i`. -/
theorem comm_other {g : G} (i : Fin n) (h1 : ∀ k, k ≠ i → ∀ t, Commute g (D.copy k t)) (h2 : ∀ t, Commute g (D.rest i t))
    (m : S × Fin n) : Commute g (D.other i m) := by
  unfold other
  split_ifs with h
  · exact h2 _
  · exact h1 _ h _

omit [Fintype S] in
theorem copy_comm_other (i : Fin n) (t : S) (m : S × Fin n) : Commute (D.copy i t) (D.other i m) :=
  D.comm_other i (fun k hk t' => D.copy_comm i k (Ne.symm hk) t t') (fun t' => D.copy_comm_rest i t t') m

/-- What commutes with every move outside room `i` commutes with `Λ_i`. -/
theorem Lam_comm_of {g : G} (i : Fin n) (h : ∀ m, Commute g (D.other i m)) (q : ℕ) : Commute (gl g) (D.Lam q i) := by
  refine Commute.pow_right ?_ q
  rw [Commute, SemiconjBy, avgM, mul_uavg, uavg_mul]
  congr 1
  funext m
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, gl_mul, gl_mul, (h m).eq]

theorem Lam_comm (q : ℕ) (i : Fin n) (t : S) : Commute (gl (D.copy i t)) (D.Lam q i) :=
  D.Lam_comm_of i (D.copy_comm_other i t) q

/-! ### In actions by isometries -/

section Exact

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

theorem map_Lam (q : ℕ) (i : Fin n) : Φ (D.Lam q i) = halves (fun m => Φ (gl (D.other i m))) ^ q := by
  rw [Lam, map_pow, avgM, map_uavg, halves]
  simp only [map_smul, map_add, map_one]

/-- One element of `S`: Pythagoras for the rooms. -/
theorem sum_rooms_le (hΦ : IsIso Φ) (q : ℕ) (t : S) (v : H) {c : ℝ}
    (hc : ∀ i, ‖Φ (gl (D.copy i t)) v - v‖ ≤ c) (hc' : ∀ i, ‖Φ (gl (D.rest i t)) v - v‖ ≤ c) :
    ∑ i, ‖Φ (gl (D.copy i t)) (Φ (D.Lam q i) v) - Φ (D.Lam q i) v‖ ^ 2
      ≤ ‖Φ (gl (D.plus t)) v - v‖ ^ 2
        + (n ^ 2 + 2 * n) * (√(Fintype.card (S × Fin n) / (2 * q + 1)) * c ^ 2) := by
  have hf : ∀ i m, Flip (Φ (gl (D.other i m))) := fun i m => flip_gl hΦ (D.other_sq i m)
  have h := pythagoras (I := Fin n) (A := fun i => Φ (gl (D.copy i t))) (R := fun i => Φ (gl (D.rest i t)))
    (L := fun i => Φ (D.Lam q i)) (B := Φ (gl (D.plus t))) (Z := v) (c := c)
    (κ := √(Fintype.card (S × Fin n) / (2 * q + 1)))
    (fun i => flip_gl hΦ (D.copy_sq i t))
    (fun i v => by rw [gl_apply_mul, D.copy_mul_rest])
    (fun i u v => by
      rw [D.map_Lam]; exact pow_symm (halves_symm (hf i)) q u v)
    (fun i u => by
      haveI : Nonempty (S × Fin n) := ⟨(t, i)⟩
      rw [D.map_Lam]
      exact sq_le_inner (halves_symm (hf i)) (halves_nonneg (hf i)) (halves_le_one (hf i)) q u)
    (fun i v => by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, (D.Lam_comm q i t).eq])
    (Real.sqrt_nonneg _)
    (fun i k hik v => by
      haveI : Nonempty (S × Fin n) := ⟨(t, i)⟩
      have h1 := fade (hf k) q (t, i) v
      rw [← D.map_Lam] at h1
      have h2 : D.other k (t, i) = D.copy i t := if_neg hik
      rwa [h2] at h1)
    (fun i v => by
      haveI : Nonempty (S × Fin n) := ⟨(t, i)⟩
      have h1 := fade (hf i) q (t, i) v
      rw [← D.map_Lam] at h1
      have h2 : D.other i (t, i) = D.rest i t := if_pos rfl
      rwa [h2] at h1)
    (fun i => by rw [norm_sub_rev]; exact hc i) (fun i => by rw [norm_sub_rev]; exact hc' i)
  rw [Fintype.card_fin, norm_sub_rev v] at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]

end Exact

/-! ### In models, for both norms -/

theorem isAvg_Lam (q : ℕ) (i : Fin n) (h : Nonempty S) : IsAvg (D.Lam q i) := by
  haveI : Nonempty (S × Fin n) := ⟨(h.some, i)⟩
  unfold Lam avgM
  refine IsAvg.pow (IsAvg.uavg fun m => ?_) q
  rw [half_eq]
  exact IsAvg.uavg fun b => IsAvg.single _

/-- The averages `Λ_i` move vectors of small energy little. -/
theorem exists_ctl_Lam (q : ℕ) (h : Nonempty S) : ∃ C, 0 ≤ C ∧ ∀ i, Lamps.Ctl D.s (D.Lam q i) C := by
  refine exists_unif (P := fun i C => Lamps.Ctl D.s (D.Lam q i) C) (fun _ _ _ hC h => h.weaken hC) fun i => ?_
  haveI : Nonempty (S × Fin n) := ⟨(h.some, i)⟩
  obtain ⟨C, hC, h1⟩ := exists_unif (κ := S × Fin n) (P := fun m C => Lamps.Ctl D.s (gl (D.other i m)) C)
    (fun _ _ _ hC h => h.weaken hC) fun m => Lamps.exists_ctl (D.other_mem i m)
  refine ⟨q * C, by positivity, ?_⟩
  unfold Lam avgM
  refine Lamps.Ctl.npow (Lamps.ctl_avg fun m => ?_) q
  rw [half_eq]
  refine Lamps.ctl_avg fun b => ?_
  cases b
  · rw [if_neg Bool.false_ne_true]; exact h1 m
  · rw [if_pos rfl, gl_one]; exact Lamps.ctl_one.weaken hC

end Crew

end

end HotelGroupNotHyperlinear.Proof.Unseen

end

/-! ## Round after round -/

section

set_option autoImplicit false

namespace HotelGroupNotHyperlinear.Proof.Silent

open Hotel Unseen

set_option linter.unusedSectionVars false

noncomputable section

/-- A corridor of rooms: the programs `s t`, the same in the rooms `1, 2, 3, …`, and the step `τ` to the next room. -/
structure Corridor (S G : Type) [Group G] where
  /-- the programs -/
  s : S → G
  /-- the program in the rooms `1, 2, 3, …` -/
  corr : S → G
  /-- the step along the corridor -/
  τ : G
  corr_mem : ∀ t, corr t ∈ Subgroup.closure (Set.range s)
  τ_mem : τ ∈ Subgroup.closure (Set.range s)
  /-- twice is nothing -/
  corr_sq : ∀ t, corr t * corr t = 1
  /-- what runs in room `1` commutes with what runs in the rooms `2, 3, 4, …` -/
  room_comm : ∀ t t', Commute (corr t * (τ * corr t * τ⁻¹)) (τ * corr t' * τ⁻¹)

namespace Corridor

variable {S G : Type} [Group G] (R : Corridor S G)

/-- The program in the rooms `2, 3, 4, …`. -/
def rest (t : S) : G := R.τ * R.corr t * R.τ⁻¹

/-- The program in room `1` alone. -/
def room (t : S) : G := R.corr t * R.rest t

/-! ### The rules of the rooms -/

theorem conj_sq {g b : G} (h : b * b = 1) : g * b * g⁻¹ * (g * b * g⁻¹) = 1 := by
  have h1 : g * b * g⁻¹ * (g * b * g⁻¹) = g * (b * b) * g⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
  rw [h1, h, mul_one, mul_inv_cancel]

theorem rest_sq (t : S) : R.rest t * R.rest t = 1 := conj_sq (R.corr_sq t)

theorem room_comm_rest (t t' : S) : Commute (R.room t) (R.rest t') := R.room_comm t t'

theorem corr_comm_rest (t : S) : Commute (R.corr t) (R.rest t) := by
  have h1 : R.corr t = R.room t * R.rest t := by rw [room, mul_assoc, R.rest_sq, mul_one]
  rw [h1]
  exact (R.room_comm_rest t t).mul_left (Commute.refl _)

theorem room_sq (t : S) : R.room t * R.room t = 1 := by
  have h1 : R.rest t * R.corr t = R.corr t * R.rest t := (R.corr_comm_rest t).symm.eq
  calc R.room t * R.room t = R.corr t * (R.rest t * R.corr t) * R.rest t := by simp only [room, mul_assoc]
    _ = R.corr t * R.corr t * (R.rest t * R.rest t) := by rw [h1]; simp only [mul_assoc]
    _ = 1 := by rw [R.corr_sq, R.rest_sq, mul_one]

theorem corr_mul_room (t : S) : R.corr t * R.room t = R.rest t := by rw [room, ← mul_assoc, R.corr_sq, one_mul]

theorem rest_mem (t : S) : R.rest t ∈ Subgroup.closure (Set.range R.s) :=
  mul_mem (mul_mem R.τ_mem (R.corr_mem t)) (inv_mem R.τ_mem)

theorem room_mem (t : S) : R.room t ∈ Subgroup.closure (Set.range R.s) := mul_mem (R.corr_mem t) (R.rest_mem t)

/-- Room `1` is the first of two rooms, and the rest of the corridor is the second. -/
def two : Fin 2 → S → G
  | 0 => R.room
  | 1 => R.rest

/-- Room `1` and the rest of the corridor, as a crew with two rooms. -/
def crew : Crew S G 2 where
  s := R.s
  copy := R.two
  plus := R.corr
  copy_sq := Fin.forall_fin_two.2 ⟨R.room_sq, R.rest_sq⟩
  plus_sq := R.corr_sq
  copy_mem := Fin.forall_fin_two.2 ⟨R.room_mem, R.rest_mem⟩
  plus_mem := R.corr_mem
  copy_comm := Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => R.room_comm_rest⟩,
    Fin.forall_fin_two.2 ⟨fun _ t t' => (R.room_comm_rest t' t).symm, fun h => absurd rfl h⟩⟩
  copy_comm_rest := Fin.forall_fin_two.2 ⟨fun t t' => by
    show Commute (R.room t) (R.corr t' * R.room t')
    rw [R.corr_mul_room]
    exact R.room_comm_rest t t', fun t t' => (R.room_comm_rest t' t).symm⟩

/-! ### Noises -/

section Noise

variable [Fintype S] {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

/-- The step `τ⁻¹` carries the noise of the rest to the noise of the corridor. -/
theorem en_carry (hΦ : IsIso Φ) (w : H) : Lamps.en R.corr Φ (Φ (gl R.τ⁻¹) w) = Lamps.en R.rest Φ w := by
  unfold Lamps.en
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : R.corr t * R.τ⁻¹ = R.τ⁻¹ * R.rest t := by
    rw [rest, mul_assoc R.τ, inv_mul_cancel_left]
  rw [gl_apply_mul, e, ← gl_apply_mul, ← map_sub, hΦ R.τ⁻¹]

/-- The noise at a mean is at most the mean of the noises. -/
theorem en_uavg_le (u : S → G) {κ : Type} [Fintype κ] [Nonempty κ] (f : κ → MonoidAlgebra ℝ G) (v : H) :
    Fintype.card κ * Lamps.en u Φ (Φ (uavg f) v) ≤ ∑ k, Lamps.en u Φ (Φ (f k) v) := by
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  unfold Lamps.en
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have e1 : Φ (gl (u t)) (Φ (uavg f) v) = uavg fun k => Φ (gl (u t)) (Φ (f k) v) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_uavg, map_uavg, uavg_apply]
    simp only [map_mul, Module.End.mul_apply]
  rw [e1, map_uavg, uavg_apply, uavg_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sq_uavg_le _) hc.le).trans_eq ?_
  rw [mul_inv_cancel_left₀ hc.ne']

end Noise

/-! ### Rounds -/

variable [Fintype S]

/-- **One round.**  The average `V` is known, and the accuracy `δ` is given.  Then there is a number `q` for the two averages
that begin with `V`. -/
theorem exists_round {V : MonoidAlgebra ℝ G} {C : ℝ} (hC : 0 ≤ C) (hV : Lamps.Ctl R.s V C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        Lamps.en R.room Φ (Φ (R.crew.Lam q 0) (Φ V v)) + Lamps.en R.rest Φ (Φ (R.crew.Lam q 1) (Φ V v))
          ≤ Lamps.en R.corr Φ (Φ V v) + δ * Lamps.en R.s Φ v := by
  obtain ⟨c, hc, hcc⟩ := exists_unif (κ := S × Fin 2) (P := fun k C => Lamps.Ctl R.s (gl (R.crew.copy k.2 k.1)) C)
    (fun _ _ _ hC h => h.weaken hC) fun k => Lamps.exists_ctl (R.crew.copy_mem k.2 k.1)
  obtain ⟨c', _, hcc'⟩ := exists_unif (κ := S × Fin 2) (P := fun k C => Lamps.Ctl R.s (gl (R.crew.rest k.2 k.1)) C)
    (fun _ _ _ hC h => h.weaken hC) fun k => Lamps.exists_ctl (R.crew.rest_mem k.2 k.1)
  obtain ⟨B, hB⟩ : ∃ B, B = max c c' + 2 * C := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have h1 := hc.trans (le_max_left c c')
    rw [hB]
    linarith
  obtain ⟨q, hq⟩ := exists_power (Fintype.card (S × Fin 2)) (Fintype.card S * 8 * B ^ 2 / δ) (by positivity)
  refine ⟨q, fun H _ _ Φ hΦ v => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √((Fintype.card (S × Fin 2) : ℝ) / (2 * q + 1)) := ⟨_, rfl⟩
  rw [← hr] at hq
  obtain ⟨E, hE⟩ : ∃ E, E = Lamps.en R.s Φ v := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Lamps.en_nonneg _ Φ v
  rw [← hE]
  -- a fixed element moves the vector `V v` by at most a multiple of the noise at `v`
  have hmove : ∀ (g : G) (C' : ℝ), Lamps.Ctl R.s (gl g) C' → ‖Φ (gl g) (Φ V v) - Φ V v‖ ≤ (C' + 2 * C) * √E := by
    intro g C' hg
    have h1 := ((hg.comp hV) H Φ hΦ v).2
    have h2 := (hV H Φ hΦ v).2
    rw [map_mul, Module.End.mul_apply, ← hE] at h1
    rw [← hE] at h2
    have h3 : Φ (gl g) (Φ V v) - Φ V v = (Φ (gl g) (Φ V v) - v) - (Φ V v - v) := by abel
    rw [h3]
    linarith [norm_sub_le (Φ (gl g) (Φ V v) - v) (Φ V v - v)]
  -- one program
  have h8 : ((2 : ℕ) : ℝ) ^ 2 + 2 * ((2 : ℕ) : ℝ) = 8 := by norm_num
  have hone : ∀ t, ‖Φ (gl (R.room t)) (Φ (R.crew.Lam q 0) (Φ V v)) - Φ (R.crew.Lam q 0) (Φ V v)‖ ^ 2
      + ‖Φ (gl (R.rest t)) (Φ (R.crew.Lam q 1) (Φ V v)) - Φ (R.crew.Lam q 1) (Φ V v)‖ ^ 2
        ≤ ‖Φ (gl (R.corr t)) (Φ V v) - Φ V v‖ ^ 2 + 8 * (r * (B * √E) ^ 2) := by
    intro t
    have h1 := R.crew.sum_rooms_le hΦ q t (Φ V v) (c := B * √E)
      (fun i => by rw [hB]; exact hmove _ _ ((hcc (t, i)).weaken (le_max_left c c')))
      (fun i => by rw [hB]; exact hmove _ _ ((hcc' (t, i)).weaken (le_max_right c c')))
    rw [Fin.sum_univ_two, ← hr, h8] at h1
    exact h1
  -- all programs
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hone t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hR : (Fintype.card S : ℝ) * (8 * (r * (B * √E) ^ 2)) ≤ δ * E := by
    have h4 := mul_le_mul_of_nonneg_right hq (mul_nonneg hδ.le hE0)
    rw [one_mul] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [mul_pow, Real.sq_sqrt hE0]
    have h5 : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
    linear_combination (-(Fintype.card S * 8 * B ^ 2 * r * E)) * h5
  exact hsum.trans (add_le_add le_rfl hR)

/-- **`J` rounds.**  The averages `U i` come from the rounds, and `V` is where the next round would begin. -/
theorem exists_rounds (hS : Nonempty S) {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    ∃ (U : ℕ → MonoidAlgebra ℝ G) (V : MonoidAlgebra ℝ G),
      (∀ i, IsAvg (U i) ∧ ∃ C, 0 ≤ C ∧ Lamps.Ctl R.s (U i) C) ∧ (IsAvg V ∧ ∃ C, 0 ≤ C ∧ Lamps.Ctl R.s V C) ∧
        ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
          (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
            ∑ i ∈ Finset.range J, Lamps.en R.room Φ (Φ (U i) v) + Lamps.en R.corr Φ (Φ V v)
              ≤ Lamps.en R.corr Φ v + J * δ * Lamps.en R.s Φ v := by
  have h1avg : IsAvg (1 : MonoidAlgebra ℝ G) := IsAvg.single 1
  induction J with
  | zero =>
    refine ⟨fun _ => 1, 1, fun _ => ⟨h1avg, 0, le_rfl, Lamps.ctl_one⟩, ⟨h1avg, 0, le_rfl, Lamps.ctl_one⟩,
      fun H _ _ Φ _ v => ?_⟩
    refine le_of_eq ?_
    rw [Finset.sum_range_zero, map_one, Module.End.one_apply, Nat.cast_zero, zero_mul, zero_mul, zero_add, add_zero]
  | succ J ih =>
    obtain ⟨U, V, hU, ⟨hVa, C, hC, hV⟩, h⟩ := ih
    obtain ⟨q, hq⟩ := R.exists_round hC hV hδ
    obtain ⟨C₁, hC₁, hL⟩ := R.crew.exists_ctl_Lam q hS
    obtain ⟨C₂, hC₂, hτ⟩ := Lamps.exists_ctl (inv_mem R.τ_mem)
    obtain ⟨W, hW⟩ : ∃ W, W = R.crew.Lam q 0 * V := ⟨_, rfl⟩
    have hWa : IsAvg W := by rw [hW]; exact (R.crew.isAvg_Lam q 0 hS).mul hVa
    have hWc : Lamps.Ctl R.s W (C₁ + C) := by rw [hW]; exact (hL 0).comp hV
    obtain ⟨U', hU'⟩ : ∃ U' : ℕ → MonoidAlgebra ℝ G, ∀ i, U' i = if i < J then U i else W := ⟨_, fun _ => rfl⟩
    refine ⟨U', gl R.τ⁻¹ * (R.crew.Lam q 1 * V), fun i => ?_,
      ⟨(IsAvg.single _).mul ((R.crew.isAvg_Lam q 1 hS).mul hVa), C₂ + (C₁ + C),
        add_nonneg hC₂ (add_nonneg hC₁ hC), hτ.comp ((hL 1).comp hV)⟩, fun H _ _ Φ hΦ v => ?_⟩
    · rw [hU']
      split_ifs
      · exact hU i
      · exact ⟨hWa, C₁ + C, add_nonneg hC₁ hC, hWc⟩
    · have h1 := h H Φ hΦ v
      have h2 := hq H Φ hΦ v
      have e1 : ∑ i ∈ Finset.range J, Lamps.en R.room Φ (Φ (U' i) v)
          = ∑ i ∈ Finset.range J, Lamps.en R.room Φ (Φ (U i) v) :=
        Finset.sum_congr rfl fun i hi => by rw [hU', if_pos (Finset.mem_range.1 hi)]
      have e2 : Φ (U' J) v = Φ (R.crew.Lam q 0) (Φ V v) := by
        rw [hU', if_neg (lt_irrefl J), hW, map_mul, Module.End.mul_apply]
      have e3 : Lamps.en R.corr Φ (Φ (gl R.τ⁻¹ * (R.crew.Lam q 1 * V)) v)
          = Lamps.en R.rest Φ (Φ (R.crew.Lam q 1) (Φ V v)) := by
        rw [map_mul, Module.End.mul_apply, R.en_carry hΦ, map_mul, Module.End.mul_apply]
      rw [Finset.sum_range_succ, e1, e2, e3, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Room `1` is silent.**  One average `Λ` serves all actions by isometries. -/
theorem exists_silent (hS : Nonempty S) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : MonoidAlgebra ℝ G, IsAvg Λ ∧ (∃ C, 0 ≤ C ∧ Lamps.Ctl R.s Λ C) ∧
      ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
        (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
          Lamps.en R.room Φ (Φ Λ v) ≤ η * Lamps.en R.s Φ v := by
  obtain ⟨c, _, hcc⟩ := exists_unif (κ := S) (P := fun t C => Lamps.Ctl R.s (gl (R.corr t)) C)
    (fun _ _ _ hC h => h.weaken hC) fun t => Lamps.exists_ctl (R.corr_mem t)
  -- the number of rounds
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * (Fintype.card S * c ^ 2) / η)
  have hJ0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  haveI : Nonempty (Fin J) := ⟨⟨0, Nat.cast_pos.1 hJ0⟩⟩
  obtain ⟨U, V, hU, -, h⟩ := R.exists_rounds hS (half_pos hη) J
  obtain ⟨D, hD, hDc⟩ := exists_unif (κ := Fin J) (P := fun i C => Lamps.Ctl R.s (U i) C)
    (fun _ _ _ hC h => h.weaken hC) fun i => (hU i).2
  refine ⟨uavg fun i : Fin J => U i, IsAvg.uavg fun i => (hU i).1, ⟨D, hD, Lamps.ctl_avg hDc⟩, fun H _ _ Φ hΦ v => ?_⟩
  have hE := Lamps.en_nonneg R.s Φ v
  have h1 := h H Φ hΦ v
  have h2 : Lamps.en R.corr Φ v ≤ Fintype.card S * c ^ 2 * Lamps.en R.s Φ v := by
    show ∑ t, ‖Φ (gl (R.corr t)) v - v‖ ^ 2 ≤ _
    refine (Finset.sum_le_sum fun t _ => (hcc t).sq_le Φ hΦ v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have h3 : (J : ℝ) * Lamps.en R.room Φ (Φ (uavg fun i : Fin J => U i) v)
      ≤ ∑ i ∈ Finset.range J, Lamps.en R.room Φ (Φ (U i) v) := by
    have h7 := en_uavg_le (Φ := Φ) R.room (fun i : Fin J => U i) v
    rw [Fintype.card_fin] at h7
    exact h7.trans_eq (Fin.sum_univ_eq_sum_range (fun i => Lamps.en R.room Φ (Φ (U i) v)) J)
  have h4 := Lamps.en_nonneg R.corr Φ (Φ V v)
  have h5 : Fintype.card S * c ^ 2 ≤ J * (η / 2) := by
    have h6 := (div_lt_iff₀ hη).1 hJ
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hE
  refine le_of_mul_le_mul_left ?_ hJ0
  linarith

end Corridor

end

end HotelGroupNotHyperlinear.Proof.Silent

end
