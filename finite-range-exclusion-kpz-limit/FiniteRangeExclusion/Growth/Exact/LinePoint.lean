/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingBox
public import FiniteRangeExclusion.Growth.Exact.RingPoint

/-!
# On the line the second moment at one site hardly depends on the asymmetry

On a ring the site `x` can be turned to the site `0` (`ringGap_eq`).  So the bounds on rings, which
speak of `h_T(z) - h_0(0)`, hold for `h_T(z) - h_0(x)`, and they pass to the limit of long rings.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

/-! ### Turning a ring -/

section Turn

variable {N : ℕ}

/-- The closed path seen from the site `x`. -/
def Shape.turn (x : ZMod N) (s : Shape N) : Shape N :=
  ⟨fun y ↦ s.1 (x + y) - s.1 x, fun y ↦ by
    have k := s.2.1 (x + y)
    change s.1 (x + (y + 1)) - s.1 x = s.1 (x + y) - s.1 x + 1 ∨
      s.1 (x + (y + 1)) - s.1 x = s.1 (x + y) - s.1 x - 1
    rw [← add_assoc]
    omega, by
    change s.1 (x + 0) - s.1 x = 0
    rw [add_zero, sub_self]⟩

/-- Turning back is turning the other way. -/
def turnEquiv (x : ZMod N) : Shape N ≃ Shape N where
  toFun := Shape.turn x
  invFun := Shape.turn (-x)
  left_inv s := Subtype.ext (funext fun y ↦ by
    change s.1 (x + (-x + y)) - s.1 x - (s.1 (x + -x) - s.1 x) = s.1 y
    rw [add_neg_cancel_left, add_neg_cancel, s.2.2]
    ring)
  right_inv s := Subtype.ext (funext fun y ↦ by
    change s.1 (-x + (x + y)) - s.1 (-x) - (s.1 (-x + x) - s.1 (-x)) = s.1 y
    rw [neg_add_cancel_left, neg_add_cancel, s.2.2]
    ring)

/-- The process does not see where the site `0` is. -/
theorem semi_turn [NeZero N] (c T : ℝ) (f : ℤ → ℝ) (x z : ZMod N) (s : Shape N) :
    (ringRule N c).semi T (fun h ↦ f (h z - s.1 x)) s.1 =
      (ringRule N c).semi T (fun h ↦ f (h (z - x))) (s.turn x).1 := by
  have e : (s.turn x).1 = about 0 0 (about x (-s.1 x) s.1) := funext fun y ↦ by
    change s.1 (x + y) - s.1 x = s.1 (x - (0 - y)) + -s.1 x + 0
    rw [show x - (0 - y) = x + y by ring]
    ring
  rw [e, semi_about, semi_about]
  refine congrArg (fun F ↦ (ringRule N c).semi T F s.1) (funext fun h ↦ ?_)
  change f (h z - s.1 x) = f (h (x - (0 - (z - x))) + -s.1 x + 0)
  rw [show x - (0 - (z - x)) = z by ring]
  exact congrArg f (by ring)

end Turn

/-- **On a ring only the distance of the two sites counts.** -/
theorem ringGap_eq (L : ℕ) [NeZero L] (c T : ℝ) (x z : ℤ) (f : ℤ → ℝ) : ringGap L c T x z f =
    (∑ s : Shape L, (ringRule L c).semi T (fun h ↦ f (h ((z : ZMod L) - (x : ZMod L)))) s.1) /
      Fintype.card (Shape L) := by
  rw [ringGap, sum_congr rfl fun s _ ↦ semi_turn c T f (x : ZMod L) (z : ZMod L) s]
  exact congrArg (· / (Fintype.card (Shape L) : ℝ)) (Equiv.sum_comp (turnEquiv (x : ZMod L))
    fun s : Shape L ↦ (ringRule L c).semi T (fun h ↦ f (h ((z : ZMod L) - (x : ZMod L)))) s.1)

/-! ### Second moments -/

theorem sqrt_le_of_close {a b δ : ℝ} (hδ : 0 ≤ δ) (h : a - b ≤ δ ^ 2) : √a ≤ √b + δ := by
  have h1 := Real.sqrt_nonneg b
  have h2 : b ≤ √b ^ 2 := by
    rcases le_total 0 b with h3 | h3
    · exact (Real.sq_sqrt h3).ge
    · exact h3.trans (sq_nonneg _)
  refine Real.sqrt_le_iff.2 ⟨add_nonneg h1 hδ, ?_⟩
  have h4 := mul_nonneg h1 hδ
  linarith [add_sq (√b) δ]

section Point

variable {c T : ℝ} {x z : ℤ}

/-- A long ring that is close to the line for the asymmetries `c` and `0`. -/
theorem exists_ring (hc : 0 ≤ c) (hT : 0 ≤ T) (x z : ℤ) (k : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (_ : NeZero L), n ≤ L ∧
      |spread L c k T ((z : ZMod L) - (x : ZMod L)) -
        lineMean c T x z fun u ↦ ((u : ℝ) - k) ^ 2| ≤ ε ∧
      |spread L 0 k T ((z : ZMod L) - (x : ZMod L)) -
        lineMean 0 T x z fun u ↦ ((u : ℝ) - k) ^ 2| ≤ ε := by
  obtain ⟨L₁, h1⟩ := (lineLimit (mild_sq k) hc hT x z).2 hε
  obtain ⟨L₂, h2⟩ := (lineLimit (mild_sq k) le_rfl hT x z).2 hε
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (L₁ + L₂ + n + 1) := ⟨_, rfl⟩
  have hne : NeZero L := ⟨by omega⟩
  have k1 := h1 L (by omega) ⟨_, hL⟩
  have k2 := h2 L (by omega) ⟨_, hL⟩
  rw [ringGap_eq] at k1 k2
  exact ⟨L, hne, by omega, k1, k2⟩

theorem lineMean_sq_le (hc : 0 ≤ c) (hT : 0 ≤ T) (x z : ℤ) (k : ℝ) :
    lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2) ≤
      lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨L, _, h1, h2, h3⟩ := exists_ring hc hT x z k 7 (half_pos hε)
  have h4 := (ringSpread L h1 hc hT k).1 ((z : ZMod L) - (x : ZMod L))
  linarith [(abs_le.1 h2).2, (abs_le.1 h3).1]

theorem lineMean_sq_sub_le (hc : 0 ≤ c) (hT : 0 ≤ T) (x z : ℤ) (k : ℝ) :
    lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) ≤
      lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2) + 4 * c * T := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨L, _, h1, h2, h3⟩ := exists_ring hc hT x z k 7 (half_pos hε)
  obtain ⟨h4, h5⟩ := ringSpread L h1 hc hT k
  have h6 := single_le_sum (f := fun y ↦ spread L c k T y - spread L 0 k T y)
    (fun y _ ↦ sub_nonneg.2 (h4 y)) (mem_univ ((z : ZMod L) - (x : ZMod L)))
  have h7 := h6.trans h5
  have h8 : spread L c k T ((z : ZMod L) - (x : ZMod L)) -
      spread L 0 k T ((z : ZMod L) - (x : ZMod L)) ≤ 4 * c * T := h7
  linarith [(abs_le.1 h2).1, (abs_le.1 h3).2]

/-- A linear function of `k` that stays between two bounds is constant. -/
theorem eq_zero_of_bounds {a b C : ℝ} (h : ∀ k : ℝ, 0 ≤ a - 2 * k * b ∧ a - 2 * k * b ≤ C) :
    b = 0 := by
  by_contra hb
  have h1 := (h ((a + 1) / (2 * b))).1
  have e : 2 * ((a + 1) / (2 * b)) * b = a + 1 := by
    have h2 : (2 * b) ≠ 0 := mul_ne_zero two_ne_zero hb
    calc 2 * ((a + 1) / (2 * b)) * b = (a + 1) / (2 * b) * (2 * b) := by ring
      _ = a + 1 := div_mul_cancel₀ _ h2
  rw [e] at h1
  linarith

/-- The second moment around `k`. -/
theorem lineMean_sq_eq (hc : 0 ≤ c) (hT : 0 ≤ T) (x z : ℤ) (k : ℝ) :
    lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) =
      lineMean c T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) +
        (-(2 * k) * lineMean c T x z (fun u ↦ (u : ℝ)) + k ^ 2) := by
  have e : (fun u : ℤ ↦ ((u : ℝ) - k) ^ 2) =
      fun u : ℤ ↦ ((u : ℝ) - 0) ^ 2 + (-(2 * k) * (u : ℝ) + k ^ 2) := funext fun u ↦ by ring
  have h1 := mild_mul_left mild_id (-(2 * k))
  have h2 := mild_const (k ^ 2)
  rw [e, lineMean_add hc hT (mild_sq 0) (mild_add h1 h2), lineMean_add hc hT h1 h2,
    lineMean_mul_left hc hT mild_id, lineMean_const hc hT]

theorem lineMean_id (hc : 0 ≤ c) (hT : 0 ≤ T) (x z : ℤ) :
    lineMean c T x z (fun u ↦ (u : ℝ)) = lineMean 0 T x z (fun u ↦ (u : ℝ)) := by
  refine sub_eq_zero.1 (eq_zero_of_bounds
    (a := lineMean c T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) -
      lineMean 0 T x z (fun u ↦ ((u : ℝ) - 0) ^ 2)) (C := 4 * c * T) fun k ↦ ?_)
  have h1 := lineMean_sq_le hc hT x z k
  have h2 := lineMean_sq_sub_le hc hT x z k
  rw [lineMean_sq_eq hc hT x z k, lineMean_sq_eq le_rfl hT x z k] at h1 h2
  constructor <;> linarith

/-- See `LinePoint`. -/
theorem linePoint : LinePoint := by
  intro c T hc hT x z
  refine ⟨lineMean_id hc hT x z, fun k ↦ ⟨lineMean_sq_le hc hT x z k, fun R hR ↦ ?_⟩⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h0 : 0 ≤ ε / 2 := by positivity
  obtain ⟨L, _, h1, h2, h3⟩ := exists_ring hc hT x z k (R + 7) (by positivity : 0 < (ε / 2) ^ 2)
  have h4 := (ringPoint L (by omega) hc hT k ((z : ZMod L) - (x : ZMod L)) R hR (by omega)).2
  have h5 := sqrt_le_of_close h0 (by linarith [(abs_le.1 h2).1] :
    (lineMean c T x z fun u ↦ ((u : ℝ) - k) ^ 2) -
      spread L c k T ((z : ZMod L) - (x : ZMod L)) ≤ (ε / 2) ^ 2)
  have h6 := sqrt_le_of_close h0 (by linarith [(abs_le.1 h3).2] :
    spread L 0 k T ((z : ZMod L) - (x : ZMod L)) -
      (lineMean 0 T x z fun u ↦ ((u : ℝ) - k) ^ 2) ≤ (ε / 2) ^ 2)
  linarith

end Point

end FiniteRangeExclusion.Growth.Exact
