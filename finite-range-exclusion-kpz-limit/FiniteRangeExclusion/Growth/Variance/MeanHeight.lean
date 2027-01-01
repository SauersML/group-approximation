/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Rings.Rising
public import FiniteRangeExclusion.Growth.Variance.Exchange

/-!
# The mean height in equilibrium

In equilibrium at slope `0` the mean height at the site `0` grows at the speed `(p - q) / 2`, exactly,
in every box and for every rate of the windows (`flat_mean_height`).

* `flat_semi`: the mean of a bounded function of the shape does not change in time.  This is the
  adjoint rule, summed over all heights.
* `flat_gain`: the mean gain of the height per time.  A site is a local minimum with probability
  `1 / 4` and a local maximum with probability `1 / 4`, and a window that is drawn anew keeps the mean
  height: the average over all permutations is the straight line between its two ends
  (`sum_redraw`), and in the mean all heights of the start are `0`.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth

open Corner Rings

/-! ### Functions that grow at most linearly are tame -/

theorem tame_of_abs_le {Ω I : Type*} {R : Rings Ω I} {f g : Ω → ℝ} (hg : R.Tame g) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C * |g x|) : R.Tame f := by
  intro x
  obtain ⟨D, B, hD, hB, h1⟩ := hg x
  refine ⟨C * D, B, mul_nonneg hC hD, hB, fun l ↦ (h _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 l) hC

section Linear

variable {N m : ℕ} {a b p q k : ℝ}

theorem abs_move_sub_le (i : BoxClock N m) (h : Front) :
    |(((boxRule N m a b p q k).move i h 0 : ℤ) : ℝ) - (h 0 : ℝ)| ≤ 2 * m + 2 := by
  have h1 := move_zero_bound (a := a) (b := b) (p := p) (q := q) (k := k) i h
  have h2 : (((boxRule N m a b p q k).move i h 0 : ℤ) : ℝ) - (h 0 : ℝ) ≤ 2 * m + 2 := by
    exact_mod_cast h1.1
  have h3 : (h 0 : ℝ) - (((boxRule N m a b p q k).move i h 0 : ℤ) : ℝ) ≤ 2 * m + 2 := by
    exact_mod_cast h1.2
  exact abs_le.2 ⟨by linarith, h2⟩

theorem tame_linear {C : ℝ} (hC : 0 ≤ C) {f : Front → ℝ} (h : ∀ x, |f x| ≤ C * (1 + |(x 0 : ℝ)|)) :
    (boxRule N m a b p q k).Tame f := by
  have h1 : (boxRule N m a b p q k).Tame fun x : Front ↦ 1 + |(x 0 : ℝ)| := by
    refine tame_of_move (B := 2 * m + 3) (by positivity) fun i x ↦ ?_
    have h2 := abs_move_sub_le (a := a) (b := b) (p := p) (q := q) (k := k) i x
    have h3 := (abs_sub_abs_le_abs_sub _ _).trans h2
    have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 2) (abs_nonneg (x 0 : ℝ))
    have h5 : (0 : ℝ) ≤ 1 + |(((boxRule N m a b p q k).move i x 0 : ℤ) : ℝ)| := by positivity
    have h6 : (0 : ℝ) ≤ 1 + |(x 0 : ℝ)| := by positivity
    rw [abs_of_nonneg h5, abs_of_nonneg h6]
    linarith
  refine tame_of_abs_le h1 hC fun x ↦ ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |(x 0 : ℝ)|)]
  exact h x

theorem tame_height : (boxRule N m a b p q k).Tame fun h : Front ↦ (h 0 : ℝ) :=
  tame_linear zero_le_one fun x ↦ by
    rw [one_mul]
    linarith

end Linear

/-! ### Functions of the shape -/

section Shape

variable {L m : ℕ} {p q k t M : ℝ}

theorem flat_semi_nonneg (hA : AdjointRule) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 ≤ t)
    {ψ : Front → ℝ} (h0 : ∀ h, 0 ≤ ψ h) (hM : ∀ h, ψ h ≤ M) (hs : ∀ u h, ψ (h.shift u) = ψ h) :
    cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 p q k).semi t ψ) =
      cornerMean (L + 1) 0 0 ψ := by
  obtain ⟨χ, hχ⟩ : ∃ χ : Front → ℝ, χ = fun h : Front ↦ if h 0 = 0 then 1 else 0 := ⟨_, rfl⟩
  have hR := boxRule_nonneg (N := L + 1) (m := m) (a := 0) (b := 0) hq hp hk
  have b1 : ∀ h, |ψ h| ≤ M := fun h ↦ by
    rw [abs_of_nonneg (h0 h)]
    exact hM h
  have hχ1 : ∀ h, 0 ≤ χ h ∧ χ h ≤ 1 := by
    intro h
    simp only [hχ]
    split_ifs <;> norm_num
  have s1 : Summable fun h ↦ boxWeight (L + 1) 0 0 h * |χ h| := by
    refine (summable_congr fun h ↦ ?_).2 (hasSum_cornerMean (L := L) 0 0 fun _ ↦ 1).summable
    rw [abs_of_nonneg (hχ1 h).1]
    simp only [hχ]
    split_ifs
    · rfl
    · exact mul_zero _
  have h1 := (hA (L + 1) m 0 0 q p k t M ψ χ (Nat.succ_pos L) hq hp hk ht b1 s1).2
  have c0 : (q - p) * cornerRate 0 0 * t = 0 := by
    rw [cornerRate, sub_self (Real.tanh 0), zero_div, mul_zero, zero_mul]
  rw [c0, Real.exp_zero, one_mul] at h1
  have h2 : ∑' h, boxWeight (L + 1) 0 0 h * ((boxRule (L + 1) m 0 0 p q k).semi t ψ h * χ h) =
      cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 p q k).semi t ψ) := by
    rw [cornerMean]
    refine tsum_congr fun h ↦ ?_
    simp only [hχ]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, mul_zero]
  have h3 : HasSum (fun h ↦ boxWeight (L + 1) 0 0 h *
      (ψ h * (boxRule (L + 1) m 0 0 q p k).semi t χ h)) (cornerMean (L + 1) 0 0 ψ) := by
    refine hasSum_fronts (fun h ↦ mul_nonneg (h0 h) (semi_mem hR ht hχ1 h).1)
      (flat_hasSum fun x _ ↦ ?_)
    have h4 : ∀ y : Front, HasSum (fun u : ℤ ↦ χ (y.shift u)) 1 := by
      intro y
      obtain ⟨r, hr⟩ : ∃ r : ℤ, y 0 = 2 * r := by
        obtain ⟨r, hr⟩ := y.2.1.two_dvd
        exact ⟨r, hr⟩
      have h5 : HasSum (fun u : ℤ ↦ χ (y.shift u)) (χ (y.shift (-r))) :=
        hasSum_single (-r) fun u hu ↦ by
          rw [hχ]
          change (if y 0 + 2 * u = 0 then (1 : ℝ) else 0) = 0
          exact if_neg (by omega)
      have e : χ (y.shift (-r)) = 1 := by
        rw [hχ]
        change (if y 0 + 2 * -r = 0 then (1 : ℝ) else 0) = 1
        exact if_pos (by omega)
      rwa [e] at h5
    have h5 : HasSum (fun u : ℤ ↦ (boxRule (L + 1) m 0 0 q p k).semi t (fun y ↦ χ (y.shift u)) x)
        ((boxRule (L + 1) m 0 0 q p k).semi t (fun _ ↦ 1) x) :=
      hasSum_semi_index hR ht (fun u y ↦ (hχ1 _).1) h4
        (fun u ↦ tame_of_bounded (M := 1) fun y ↦ abs_le.2
          ⟨by linarith [(hχ1 (y.shift u)).1], (hχ1 (y.shift u)).2⟩) (tame_const 1) x
    rw [semi_const] at h5
    have h6 := h5.mul_left (ψ x)
    rw [mul_one] at h6
    have e : (fun u : ℤ ↦ ψ (x.shift u) * (boxRule (L + 1) m 0 0 q p k).semi t χ (x.shift u)) =
        fun u ↦ ψ x * (boxRule (L + 1) m 0 0 q p k).semi t (fun y ↦ χ (y.shift u)) x :=
      funext fun u ↦ by rw [hs, semi_boxRule_shift]
    exact (congrArg (fun F ↦ HasSum F (ψ x)) e).mpr h6
  exact h2.symm.trans (h1.symm.trans h3.tsum_eq)

/-- **The mean of a bounded function of the shape does not change.** -/
theorem flat_semi (hA : AdjointRule) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 ≤ t)
    {ψ : Front → ℝ} (hM : ∀ h, |ψ h| ≤ M) (hs : ∀ u h, ψ (h.shift u) = ψ h) :
    cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 p q k).semi t ψ) =
      cornerMean (L + 1) 0 0 ψ := by
  have h1 := flat_semi_nonneg (L := L) (m := m) (M := M + M) hA hp hq hk ht
    (ψ := fun h ↦ M + 1 * ψ h) (fun h ↦ by linarith [(abs_le.1 (hM h)).1])
    (fun h ↦ by linarith [(abs_le.1 (hM h)).2]) fun u h ↦ by rw [hs]
  have e : (boxRule (L + 1) m 0 0 p q k).semi t (fun h ↦ M + 1 * ψ h) =
      fun h ↦ M + 1 * (boxRule (L + 1) m 0 0 p q k).semi t ψ h :=
    funext fun x ↦ semi_affine (tame_of_bounded hM) M 1 t x
  rw [e, flat_add L (fun _ ↦ M) fun h ↦ 1 * (boxRule (L + 1) m 0 0 p q k).semi t ψ h,
    flat_add L (fun _ ↦ M) fun h ↦ 1 * ψ h, flat_mul_left, flat_mul_left, one_mul, one_mul] at h1
  exact add_left_cancel h1

/-! ### Windows keep the mean height -/

theorem sum_perm_newStep {b : ℕ} (hb : b ≤ m + 1) (i : ℕ) :
    ((m + 1 : ℕ) : ℝ) * ∑ σ : Equiv.Perm (Fin (m + 1)), ((Front.newStep σ b i : ℤ) : ℝ) =
      ((m + 1)! : ℝ) * ((2 * (b : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
  have h1 : ∀ i : ℕ, ∑ σ : Equiv.Perm (Fin (m + 1)), ((Front.newStep σ b i : ℤ) : ℝ) =
      ∑ σ : Equiv.Perm (Fin (m + 1)), ((Front.newStep σ b 0 : ℤ) : ℝ) := by
    intro i
    have h2 := Equiv.sum_comp
      (Equiv.mulRight (Equiv.swap (Fin.ofNat (m + 1) i) (Fin.ofNat (m + 1) 0)))
      fun σ : Equiv.Perm (Fin (m + 1)) ↦ ((Front.newStep σ b 0 : ℤ) : ℝ)
    refine Eq.trans (sum_congr rfl fun σ _ ↦ ?_) h2
    have e : Front.newStep (σ * Equiv.swap (Fin.ofNat (m + 1) i) (Fin.ofNat (m + 1) 0)) b 0 =
        Front.newStep σ b i := by
      unfold Front.newStep
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact congrArg (Int.cast : ℤ → ℝ) e.symm
  have h2 : ∑ σ : Equiv.Perm (Fin (m + 1)), ∑ i ∈ range (m + 1), ((Front.newStep σ b i : ℤ) : ℝ) =
      ((m + 1)! : ℝ) * ((2 * (b : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
    have e : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin (m + 1)))),
        ∑ i ∈ range (m + 1), ((Front.newStep σ b i : ℤ) : ℝ) =
          ((2 * (b : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := fun σ _ ↦ by
      rw [← Int.cast_sum, Front.sum_newStep σ hb]
    rw [sum_congr rfl e, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm, sum_congr rfl fun i _ ↦ h1 i, sum_const, card_range, nsmul_eq_mul] at h2
  rw [h1 i]
  exact h2

/-- The average over all permutations is the straight line between the ends of the window. -/
theorem sum_redraw (h : Front) (x : ℤ) {r : ℕ} (hr : r ≤ m + 1) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), ((h.redraw x σ (x + r) : ℤ) : ℝ) =
      ((m + 1)! : ℝ) * (h x + r / ((m + 1 : ℕ) : ℝ) * ((h (x + m + 1) : ℝ) - h x)) := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have e0 : 2 * (h.ups m x : ℤ) - ((m + 1 : ℕ) : ℤ) = h (x + m + 1) - h x := by
    have h1 := Front.add_sum_newStep x (1 : Equiv.Perm (Fin (m + 1))) h
    rw [Front.sum_newStep _ (h.ups_le m x)] at h1
    linarith
  have e1 : ∀ i : ℕ, ∑ σ : Equiv.Perm (Fin (m + 1)), ((Front.newStep σ (h.ups m x) i : ℤ) : ℝ) =
      ((m + 1)! : ℝ) * ((h (x + m + 1) : ℝ) - h x) / ((m + 1 : ℕ) : ℝ) := by
    intro i
    have h1 := sum_perm_newStep (h.ups_le m x) i
    rw [e0, Int.cast_sub] at h1
    rw [eq_div_iff hm, mul_comm]
    exact h1
  have e2 : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin (m + 1)))), ((h.redraw x σ (x + r) : ℤ) : ℝ) =
      (h x : ℝ) + ∑ i ∈ range r, ((Front.newStep σ (h.ups m x) i : ℤ) : ℝ) := fun σ _ ↦ by
    rw [Front.redraw_apply, Front.redrawn_inside x σ h hr, Int.cast_add, Int.cast_sum]
  rw [sum_congr rfl e2, sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, sum_comm, sum_congr rfl fun i _ ↦ e1 i, sum_const, card_range, nsmul_eq_mul]
  ring

theorem flat_redraw (x : Place (L + 1) m) : cornerMean (L + 1) 0 0 (fun h ↦
    ∑ σ : Equiv.Perm (Fin (m + 1)), (((h.redraw (x : ℤ) σ 0 : ℤ) : ℝ) - (h 0 : ℝ))) = 0 := by
  have hx := mem_Icc.1 x.2
  push_cast at hx
  by_cases hz : (x : ℤ) < 0 ∧ 0 ≤ (x : ℤ) + m
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, (0 : ℤ) = x + r := ⟨(-(x : ℤ)).toNat, by omega⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r / ((m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have h1 := flat_height_mean (L := L) (y := (x : ℤ)) (abs_le.2 ⟨by omega, by omega⟩)
    have h2 := flat_height_mean (L := L) (y := (x : ℤ) + m + 1) (abs_le.2 ⟨by omega, by omega⟩)
    have e : ∀ h : Front, h 0 = 0 →
        ∑ σ : Equiv.Perm (Fin (m + 1)), (((h.redraw (x : ℤ) σ 0 : ℤ) : ℝ) - (h 0 : ℝ)) =
          ((m + 1)! : ℝ) * (1 - ρ) * (h x : ℝ) + ((m + 1)! : ℝ) * ρ * (h (x + m + 1) : ℝ) := by
      intro h h0
      have h3 := sum_redraw h x (r := r) (m := m) (by omega)
      rw [← hr, ← hρ] at h3
      rw [h0, Int.cast_zero]
      simp only [sub_zero]
      rw [h3]
      ring
    rw [flat_congr e, flat_add L (fun h ↦ ((m + 1)! : ℝ) * (1 - ρ) * (h x : ℝ))
      fun h ↦ ((m + 1)! : ℝ) * ρ * (h (x + m + 1) : ℝ), flat_mul_left, flat_mul_left, h1, h2,
      mul_zero, mul_zero, add_zero]
  · refine Eq.trans (flat_congr fun h _ ↦ ?_) (flat_const L 0)
    refine sum_eq_zero fun σ _ ↦ ?_
    rw [Front.redraw_outside (x : ℤ) σ h hz, sub_self]

/-! ### The gain per time -/

theorem valley_eq (h : Front) : (if h.Valley 0 then (2 : ℝ) else 0) =
    ((h 1 : ℝ) - h 0 + ((h (-1) : ℝ) - h 0)) / 2 + (4 - ((h 1 : ℝ) - h (-1)) ^ 2) / 4 := by
  have s1 := h.step 0
  have s2 := h.step_left 0
  rw [zero_add] at s1
  rw [zero_sub] at s2
  have hv : h.Valley 0 ↔ h 1 = h 0 + 1 ∧ h (-1) = h 0 + 1 := by
    unfold Front.Valley
    rw [zero_add, zero_sub]
  rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
  · rw [if_pos (hv.2 ⟨s1, s2⟩), s1, s2]
    push_cast
    ring
  · rw [if_neg fun h1 ↦ by have := (hv.1 h1).2; omega, s1, s2]
    push_cast
    ring
  · rw [if_neg fun h1 ↦ by have := (hv.1 h1).1; omega, s1, s2]
    push_cast
    ring
  · rw [if_neg fun h1 ↦ by have := (hv.1 h1).1; omega, s1, s2]
    push_cast
    ring

theorem peak_eq (h : Front) : (if h.Peak 0 then (-2 : ℝ) else 0) =
    ((h 1 : ℝ) - h 0 + ((h (-1) : ℝ) - h 0)) / 2 - (4 - ((h 1 : ℝ) - h (-1)) ^ 2) / 4 := by
  have s1 := h.step 0
  have s2 := h.step_left 0
  rw [zero_add] at s1
  rw [zero_sub] at s2
  have hv : h.Peak 0 ↔ h 1 = h 0 - 1 ∧ h (-1) = h 0 - 1 := by
    unfold Front.Peak
    rw [zero_add, zero_sub]
  rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
  · rw [if_neg fun h1 ↦ by have := (hv.1 h1).1; omega, s1, s2]
    push_cast
    ring
  · rw [if_neg fun h1 ↦ by have := (hv.1 h1).1; omega, s1, s2]
    push_cast
    ring
  · rw [if_neg fun h1 ↦ by have := (hv.1 h1).2; omega, s1, s2]
    push_cast
    ring
  · rw [if_pos (hv.2 ⟨s1, s2⟩), s1, s2]
    push_cast
    ring

/-- The gain of the height at the site `0` per time. -/
theorem gen_height (h : Front) :
    (boxRule (L + 1) m 0 0 p q k).gen (fun h : Front ↦ (h 0 : ℝ)) h =
      p * (if h.Valley 0 then (2 : ℝ) else 0) + q * (if h.Peak 0 then (-2 : ℝ) else 0) +
        ∑ x : Place (L + 1) m, k / ((m + 1)! : ℝ) *
          ∑ σ : Equiv.Perm (Fin (m + 1)), (((h.redraw (x : ℤ) σ 0 : ℤ) : ℝ) - (h 0 : ℝ)) := by
  obtain ⟨F, hF⟩ : ∃ F : BoxClock (L + 1) m → ℝ, F = fun i ↦ (boxRule (L + 1) m 0 0 p q k).rate i *
      ((((boxRule (L + 1) m 0 0 p q k).move i h 0 : ℤ) : ℝ) - (h 0 : ℝ)) := ⟨_, rfl⟩
  have e : ∑ i, F i = (∑ y, F (Sum.inl (Sum.inl y)) + ∑ y, F (Sum.inl (Sum.inr y))) +
      (∑ s, F (Sum.inr (Sum.inl s)) + ∑ w, F (Sum.inr (Sum.inr w))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h0 : (0 : ℤ) ∈ Ioo (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) :=
    mem_Ioo.2 ⟨by omega, by omega⟩
  have e1 : ∑ y, F (Sum.inl (Sum.inl y)) = p * (if h.Valley 0 then (2 : ℝ) else 0) := by
    refine (sum_eq_single (⟨0, h0⟩ : Inner (L + 1)) (fun y _ hy ↦ ?_)
      fun h1 ↦ absurd (mem_univ _) h1).trans ?_
    · rw [hF]
      change p * (((h.up (y : ℤ) 0 : ℤ) : ℝ) - (h 0 : ℝ)) = 0
      rw [Front.up_apply, if_neg fun h1 ↦ hy (Subtype.ext h1.2.symm), sub_self, mul_zero]
    · rw [hF]
      change p * (((h.up 0 0 : ℤ) : ℝ) - (h 0 : ℝ)) = _
      rw [Front.up_apply]
      by_cases hv : h.Valley 0
      · rw [if_pos ⟨hv, rfl⟩, if_pos hv, Int.cast_add, add_sub_cancel_left, Int.cast_ofNat]
      · rw [if_neg fun h1 ↦ hv h1.1, if_neg hv, sub_self]
  have e2 : ∑ y, F (Sum.inl (Sum.inr y)) = q * (if h.Peak 0 then (-2 : ℝ) else 0) := by
    refine (sum_eq_single (⟨0, h0⟩ : Inner (L + 1)) (fun y _ hy ↦ ?_)
      fun h1 ↦ absurd (mem_univ _) h1).trans ?_
    · rw [hF]
      change q * (((h.down (y : ℤ) 0 : ℤ) : ℝ) - (h 0 : ℝ)) = 0
      rw [Front.down_apply, if_neg fun h1 ↦ hy (Subtype.ext h1.2.symm), sub_self, mul_zero]
    · rw [hF]
      change q * (((h.down 0 0 : ℤ) : ℝ) - (h 0 : ℝ)) = _
      rw [Front.down_apply]
      by_cases hv : h.Peak 0
      · rw [if_pos ⟨hv, rfl⟩, if_pos hv, Int.cast_sub, Int.cast_ofNat]
        ring
      · rw [if_neg fun h1 ↦ hv h1.1, if_neg hv, sub_self]
  have e3 : ∑ s, F (Sum.inr (Sum.inl s)) = 0 := by
    refine sum_eq_zero fun s _ ↦ ?_
    rw [hF]
    rcases s with s | s
    · change _ * (((Front.liftLeft (-((L + 1 : ℕ) : ℤ)) (if s then 1 else -1) h 0 : ℤ) : ℝ) -
        (h 0 : ℝ)) = 0
      rw [Front.liftLeft_apply, if_neg (by omega), sub_self, mul_zero]
    · change _ * (((Front.liftRight ((L + 1 : ℕ) : ℤ) (if s then 1 else -1) h 0 : ℤ) : ℝ) -
        (h 0 : ℝ)) = 0
      rw [Front.liftRight_apply, if_neg (by omega), sub_self, mul_zero]
  have e4 : ∑ w, F (Sum.inr (Sum.inr w)) = ∑ x : Place (L + 1) m, k / ((m + 1)! : ℝ) *
      ∑ σ : Equiv.Perm (Fin (m + 1)), (((h.redraw (x : ℤ) σ 0 : ℤ) : ℝ) - (h 0 : ℝ)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum, hF]
    rfl
  have e5 : (boxRule (L + 1) m 0 0 p q k).gen (fun h : Front ↦ (h 0 : ℝ)) h = ∑ i, F i := by
    rw [hF]
    rfl
  rw [e5, e, e1, e2, e3, e4, zero_add]

/-- **The mean gain per time.** -/
theorem flat_gain : cornerMean (L + 1) 0 0
    ((boxRule (L + 1) m 0 0 p q k).gen fun h : Front ↦ (h 0 : ℝ)) = (p - q) / 2 := by
  have a1 : |(1 : ℤ)| ≤ (L : ℤ) + 1 := by
    rw [abs_one]
    omega
  have a2 : |(-1 : ℤ)| ≤ (L : ℤ) + 1 := by
    rw [abs_neg, abs_one]
    omega
  have a0 : |(0 : ℤ)| ≤ (L : ℤ) + 1 := by
    rw [abs_zero]
    omega
  have m1 := flat_step_mean (L := L) a1 a0
  have m2 := flat_step_mean (L := L) a2 a0
  have m3 := flat_step_sq (L := L) a1 a2
  have e3 : |((1 : ℤ) : ℝ) - ((-1 : ℤ) : ℝ)| = 2 := by
    push_cast
    norm_num
  rw [e3] at m3
  have e : (boxRule (L + 1) m 0 0 p q k).gen (fun h : Front ↦ (h 0 : ℝ)) = fun h ↦
      ((p + q) / 2 * ((h 1 : ℝ) - h 0) + (p + q) / 2 * ((h (-1) : ℝ) - h 0)) +
        ((p - q + -((p - q) / 4) * ((h 1 : ℝ) - h (-1)) ^ 2) +
          ∑ x : Place (L + 1) m, k / ((m + 1)! : ℝ) *
            ∑ σ : Equiv.Perm (Fin (m + 1)), (((h.redraw (x : ℤ) σ 0 : ℤ) : ℝ) - (h 0 : ℝ))) := by
    funext h
    rw [gen_height, valley_eq, peak_eq]
    ring
  have w : cornerMean (L + 1) 0 0 (fun h ↦ ∑ x : Place (L + 1) m, k / ((m + 1)! : ℝ) *
      ∑ σ : Equiv.Perm (Fin (m + 1)), (((h.redraw (x : ℤ) σ 0 : ℤ) : ℝ) - (h 0 : ℝ))) = 0 := by
    rw [flat_sum L univ fun (x : Place (L + 1) m) (h : Front) ↦ k / ((m + 1)! : ℝ) *
      ∑ σ : Equiv.Perm (Fin (m + 1)), (((h.redraw (x : ℤ) σ 0 : ℤ) : ℝ) - (h 0 : ℝ))]
    refine sum_eq_zero fun x _ ↦ ?_
    rw [flat_mul_left, flat_redraw, mul_zero]
  rw [e, flat_add L (fun h ↦ (p + q) / 2 * ((h 1 : ℝ) - h 0) + (p + q) / 2 * ((h (-1) : ℝ) - h 0))
      fun h ↦ (p - q + -((p - q) / 4) * ((h 1 : ℝ) - h (-1)) ^ 2) +
        ∑ x : Place (L + 1) m, k / ((m + 1)! : ℝ) *
          ∑ σ : Equiv.Perm (Fin (m + 1)), (((h.redraw (x : ℤ) σ 0 : ℤ) : ℝ) - (h 0 : ℝ)),
    flat_add L (fun h ↦ (p + q) / 2 * ((h 1 : ℝ) - h 0)) fun h ↦ (p + q) / 2 * ((h (-1) : ℝ) - h 0),
    flat_add L (fun h ↦ p - q + -((p - q) / 4) * ((h 1 : ℝ) - h (-1)) ^ 2) fun h ↦
      ∑ x : Place (L + 1) m, k / ((m + 1)! : ℝ) *
        ∑ σ : Equiv.Perm (Fin (m + 1)), (((h.redraw (x : ℤ) σ 0 : ℤ) : ℝ) - (h 0 : ℝ)),
    flat_add L (fun _ ↦ p - q) fun h ↦ -((p - q) / 4) * ((h 1 : ℝ) - h (-1)) ^ 2,
    flat_mul_left, flat_mul_left, flat_mul_left, flat_const, m1, m2, m3, w]
  ring

/-! ### The speed -/

theorem abs_gain_le (h : Front) :
    |(boxRule (L + 1) m 0 0 p q k).gen (fun h : Front ↦ (h 0 : ℝ)) h| ≤
      ∑ i, |(boxRule (L + 1) m 0 0 p q k).rate i| * (2 * m + 2) := by
  rw [gen_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_move_sub_le i h) (abs_nonneg _)

theorem gain_shift (u : ℤ) (h : Front) :
    (boxRule (L + 1) m 0 0 p q k).gen (fun h : Front ↦ (h 0 : ℝ)) (h.shift u) =
      (boxRule (L + 1) m 0 0 p q k).gen (fun h : Front ↦ (h 0 : ℝ)) h := by
  rw [gen_apply, gen_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [boxRule_shift, Front.shift_apply, Front.shift_apply]
  push_cast
  ring

/-- **The speed in equilibrium at slope `0` is exactly `(p - q) / 2`.** -/
theorem flat_mean_height (hA : AdjointRule) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 p q k).semi t fun h : Front ↦ (h 0 : ℝ)) =
      (p - q) / 2 * t := by
  have hX := tame_height (N := L + 1) (m := m) (a := 0) (b := 0) (p := p) (q := q) (k := k)
  have hd : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s ↦ cornerMean (L + 1) 0 0
      ((boxRule (L + 1) m 0 0 p q k).semi s fun h : Front ↦ (h 0 : ℝ)) - (p - q) / 2 * s) 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun s ↦ (∑ σ : Fin (2 * L + 1 + 1) → Bool,
        (boxRule (L + 1) m 0 0 p q k).semi s (fun h : Front ↦ (h 0 : ℝ)) (cornerFront L σ)) /
          2 ^ (2 * L + 1 + 1))
        ((∑ σ : Fin (2 * L + 1 + 1) → Bool, (boxRule (L + 1) m 0 0 p q k).semi s
          ((boxRule (L + 1) m 0 0 p q k).gen fun h : Front ↦ (h 0 : ℝ)) (cornerFront L σ)) /
            2 ^ (2 * L + 1 + 1)) s :=
      (HasDerivAt.fun_sum fun σ _ ↦ hasDerivAt_semi hX s (cornerFront L σ)).div_const _
    rw [← flat_mean_eq L ((boxRule (L + 1) m 0 0 p q k).semi s
      ((boxRule (L + 1) m 0 0 p q k).gen fun h : Front ↦ (h 0 : ℝ))),
      flat_semi hA hp hq hk hs abs_gain_le gain_shift, flat_gain] at h1
    have e : (fun s ↦ cornerMean (L + 1) 0 0
        ((boxRule (L + 1) m 0 0 p q k).semi s fun h : Front ↦ (h 0 : ℝ))) =
        fun s ↦ (∑ σ : Fin (2 * L + 1 + 1) → Bool,
          (boxRule (L + 1) m 0 0 p q k).semi s (fun h : Front ↦ (h 0 : ℝ)) (cornerFront L σ)) /
            2 ^ (2 * L + 1 + 1) := funext fun s ↦ flat_mean_eq L _
    rw [← e] at h1
    exact (h1.sub ((hasDerivAt_id' s).const_mul ((p - q) / 2))).congr_deriv (by ring)
  have h2 := constant_of_has_deriv_right_zero
    (fun s hs ↦ (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have h3 : cornerMean (L + 1) 0 0
      ((boxRule (L + 1) m 0 0 p q k).semi 0 fun h : Front ↦ (h 0 : ℝ)) = 0 := by
    rw [semi_zero hX]
    exact flat_height_mean (by rw [abs_zero]; omega)
  have h4 : cornerMean (L + 1) 0 0
      ((boxRule (L + 1) m 0 0 p q k).semi t fun h : Front ↦ (h 0 : ℝ)) - (p - q) / 2 * t =
      cornerMean (L + 1) 0 0
        ((boxRule (L + 1) m 0 0 p q k).semi 0 fun h : Front ↦ (h 0 : ℝ)) - (p - q) / 2 * 0 := h2
  rw [h3, mul_zero, sub_zero] at h4
  exact sub_eq_zero.1 h4

end Shape

end FiniteRangeExclusion.Growth
