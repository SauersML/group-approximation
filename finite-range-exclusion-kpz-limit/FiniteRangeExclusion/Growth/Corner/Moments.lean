/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.Slices

/-!
# Growth from a corner: exact exponential moments

Mass that is sent from one height function to another, in a way that does not change under even
shifts, can be counted at the start or at the end (`transport`).  A process that commutes with even
shifts sends the mass `ν h * P h g * exp (θ * height of g at y)` from `h` to `g`, and with
`θ = a - b` this does not change under shifts.  Counted at the start it is the exponential moment for
the corner, counted at the end it is a slice of `ν` times the growth factor `r` (`moment`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Corner

/-- **Counting at the start and at the end.**  The integers act on `X`, and `φ`, `ψ` are heights that
grow by `u` under the action of `u`.  If `W x y` does not change when both points are moved, then its
sum over the pairs with `φ x = 0` is the sum over the pairs with `ψ y = 0`. -/
theorem transport {X : Type*} (τ : ℤ → X ≃ X) (φ ψ : X → ℤ) (hφ : ∀ u x, φ (τ u x) = φ x + u)
    (hψ : ∀ u x, ψ (τ u x) = ψ x + u) (W : X → X → ℝ≥0∞)
    (hW : ∀ u x y, W (τ u x) (τ u y) = W x y) :
    ∑' x, ∑' y, (if φ x = 0 then W x y else 0) = ∑' x, ∑' y, (if ψ y = 0 then W x y else 0) := by
  have e1 : ∀ x y, (if φ x = 0 then W x y else 0) =
      ∑' u : ℤ, if φ x = 0 ∧ ψ y = u then W x y else 0 := by
    intro x y
    have h : ∑' u : ℤ, (if φ x = 0 ∧ ψ y = u then W x y else 0) =
        if φ x = 0 ∧ ψ y = ψ y then W x y else 0 :=
      tsum_eq_single (ψ y) fun u hu ↦ if_neg fun h ↦ hu h.2.symm
    rw [h]
    simp
  have e2 : ∀ x y, (if ψ y = 0 then W x y else 0) =
      ∑' u : ℤ, if φ x + u = 0 ∧ ψ y = 0 then W x y else 0 := by
    intro x y
    have h : ∑' u : ℤ, (if φ x + u = 0 ∧ ψ y = 0 then W x y else 0) =
        if φ x + -φ x = 0 ∧ ψ y = 0 then W x y else 0 :=
      tsum_eq_single (-φ x) fun u hu ↦ if_neg fun h ↦ hu (by omega)
    rw [h]
    simp
  have swap : ∀ f : X → X → ℤ → ℝ≥0∞,
      ∑' x, ∑' y, ∑' u, f x y u = ∑' u, ∑' x, ∑' y, f x y u := by
    intro f
    calc ∑' x, ∑' y, ∑' u, f x y u = ∑' x, ∑' u, ∑' y, f x y u :=
          tsum_congr fun x ↦ ENNReal.tsum_comm
      _ = ∑' u, ∑' x, ∑' y, f x y u := ENNReal.tsum_comm
  calc ∑' x, ∑' y, (if φ x = 0 then W x y else 0) =
        ∑' x, ∑' y, ∑' u : ℤ, (if φ x = 0 ∧ ψ y = u then W x y else 0) :=
        tsum_congr fun x ↦ tsum_congr fun y ↦ e1 x y
    _ = ∑' u : ℤ, ∑' x, ∑' y, (if φ x = 0 ∧ ψ y = u then W x y else 0) := swap _
    _ = ∑' u : ℤ, ∑' x, ∑' y, (if φ x + u = 0 ∧ ψ y = 0 then W x y else 0) := by
        refine tsum_congr fun u ↦ ?_
        rw [← (τ u).tsum_eq fun x ↦ ∑' y, (if φ x = 0 ∧ ψ y = u then W x y else 0)]
        refine tsum_congr fun x ↦ ?_
        rw [← (τ u).tsum_eq fun y ↦ (if φ (τ u x) = 0 ∧ ψ y = u then W (τ u x) y else 0)]
        refine tsum_congr fun y ↦ ?_
        rw [hφ, hψ, hW]
        exact if_congr (by omega) rfl rfl
    _ = ∑' x, ∑' y, ∑' u : ℤ, (if φ x + u = 0 ∧ ψ y = 0 then W x y else 0) := (swap _).symm
    _ = ∑' x, ∑' y, (if ψ y = 0 then W x y else 0) :=
        tsum_congr fun x ↦ tsum_congr fun y ↦ (e2 x y).symm

variable {n : ℕ} {p : ℤ}

/-- The even shift by `2 * u` as a bijection. -/
def shiftEquiv (n : ℕ) (p u : ℤ) : Height n p ≃ Height n p where
  toFun := Height.shift u
  invFun := Height.shift (-u)
  left_inv h := Height.ext (funext fun i ↦ by rw [Height.shift_val, Height.shift_val]; ring)
  right_inv h := Height.ext (funext fun i ↦ by rw [Height.shift_val, Height.shift_val]; ring)

theorem shiftEquiv_apply (u : ℤ) (h : Height n p) : shiftEquiv n p u h = h.shift u :=
  rfl

theorem weight_shift (a b : ℝ) (u : ℤ) (h : Height n p) :
    weight a b (h.shift u) = weight a b h * Real.exp (-(a - b) * (2 * u)) := by
  rw [weight, weight, Height.shift_val, Height.shift_val, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- A sum over a subtype, written with an `if`. -/
theorem tsum_subtype_if {X : Type*} (q : X → Prop) [DecidablePred q] (f : X → ℝ≥0∞) :
    ∑' x : {x // q x}, f x.1 = ∑' x, if q x then f x else 0 := by
  have h : ∑' x : {x // q x}, f x.1 = ∑' x, Set.indicator {x | q x} f x := tsum_subtype {x | q x} f
  rw [h]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : q x
  · rw [if_pos hx, Set.indicator_of_mem (show x ∈ {x | q x} from hx)]
  · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ {x | q x} from hx)]

theorem moment : MomentStatement := by
  intro n p a b r P o y ho hP
  set W : Height n p → Height n p → ℝ≥0∞ := fun h g ↦ ENNReal.ofReal (weight a b h) *
    (P h g * ENNReal.ofReal (Real.exp ((a - b) * g.val y)))
  have hW : ∀ (u : ℤ) (h g : Height n p),
      W (shiftEquiv n p u h) (shiftEquiv n p u g) = W h g := by
    intro u h g
    have e : ENNReal.ofReal (weight a b (h.shift u)) *
          ENNReal.ofReal (Real.exp ((a - b) * (g.shift u).val y)) =
        ENNReal.ofReal (weight a b h) * ENNReal.ofReal (Real.exp ((a - b) * g.val y)) := by
      have pos : 0 ≤ weight a b h := (Real.exp_pos _).le
      have pos' : 0 ≤ weight a b (h.shift u) := (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul pos', ← ENNReal.ofReal_mul pos, weight_shift, mul_assoc,
        ← Real.exp_add, Height.shift_val]
      congr 3
      push_cast
      ring
    calc W (shiftEquiv n p u h) (shiftEquiv n p u g) =
          P (h.shift u) (g.shift u) * (ENNReal.ofReal (weight a b (h.shift u)) *
            ENNReal.ofReal (Real.exp ((a - b) * (g.shift u).val y))) := mul_left_comm _ _ _
      _ = P h g * (ENNReal.ofReal (weight a b h) *
            ENNReal.ofReal (Real.exp ((a - b) * g.val y))) := by rw [e, hP.shift]
      _ = W h g := mul_left_comm _ _ _
  have ho' : ∀ h : Height n p, h.val o / 2 = 0 ↔ h.val o = 0 := by
    intro h
    obtain ⟨k, hk⟩ := h.parity_at o
    obtain ⟨l, hl⟩ := ho
    omega
  have hy' : ∀ g : Height n p, (g.val y - (p + (y : ℕ))) / 2 = 0 ↔ g.val y = p + (y : ℕ) := by
    intro g
    obtain ⟨k, hk⟩ := g.parity_at y
    omega
  have hq : Even (p + ((y : ℕ) : ℤ) - p - ((y : ℕ) : ℤ)) := ⟨0, by ring⟩
  calc ∑' h : {h : Height n p // h.val o = 0}, ENNReal.ofReal (weight a b h.1) *
        ∑' g, P h.1 g * ENNReal.ofReal (Real.exp ((a - b) * g.val y)) =
        ∑' h : {h : Height n p // h.val o = 0}, ∑' g, W h.1 g :=
        tsum_congr fun h ↦ ENNReal.tsum_mul_left.symm
    _ = ∑' h : Height n p, if h.val o = 0 then ∑' g, W h g else 0 :=
        tsum_subtype_if (fun h : Height n p ↦ h.val o = 0) fun h ↦ ∑' g, W h g
    _ = ∑' h : Height n p, ∑' g, (if h.val o / 2 = 0 then W h g else 0) := by
        refine tsum_congr fun h ↦ ?_
        simp only [ho' h]
        split_ifs
        · rfl
        · exact (ENNReal.tsum_eq_zero.2 fun _ ↦ rfl).symm
    _ = ∑' h : Height n p, ∑' g : Height n p,
          (if (g.val y - (p + (y : ℕ))) / 2 = 0 then W h g else 0) := by
        refine transport (shiftEquiv n p) (fun h ↦ h.val o / 2)
          (fun g ↦ (g.val y - (p + (y : ℕ))) / 2) (fun u h ↦ ?_) (fun u h ↦ ?_) W hW
        · change (h.val o + 2 * u) / 2 = h.val o / 2 + u
          omega
        · change (h.val y + 2 * u - (p + (y : ℕ))) / 2 = (h.val y - (p + (y : ℕ))) / 2 + u
          omega
    _ = ∑' g : Height n p, ∑' h : Height n p,
          (if (g.val y - (p + (y : ℕ))) / 2 = 0 then W h g else 0) := ENNReal.tsum_comm
    _ = ∑' g : Height n p, if g.val y = p + (y : ℕ) then
          r * ENNReal.ofReal (Real.exp ((a - b) * ((p + (y : ℕ) : ℤ) : ℝ))) *
            ENNReal.ofReal (weight a b g) else 0 := by
        refine tsum_congr fun g ↦ ?_
        simp only [hy' g]
        split_ifs with hg
        · have e : ∀ h, W h g = ENNReal.ofReal (weight a b h) * P h g *
              ENNReal.ofReal (Real.exp ((a - b) * ((p + (y : ℕ) : ℤ) : ℝ))) := by
            intro h
            rw [← hg]
            exact (mul_assoc _ _ _).symm
          rw [tsum_congr e, ENNReal.tsum_mul_right, hP.mul]
          ring
        · exact ENNReal.tsum_eq_zero.2 fun _ ↦ rfl
    _ = ∑' g : {g : Height n p // g.val y = p + (y : ℕ)},
          r * ENNReal.ofReal (Real.exp ((a - b) * ((p + (y : ℕ) : ℤ) : ℝ))) *
            ENNReal.ofReal (weight a b g.1) :=
        (tsum_subtype_if (fun g : Height n p ↦ g.val y = p + (y : ℕ)) fun g ↦
          r * ENNReal.ofReal (Real.exp ((a - b) * ((p + (y : ℕ) : ℤ) : ℝ))) *
            ENNReal.ofReal (weight a b g)).symm
    _ = r * ENNReal.ofReal (slice n a b y) := by
        rw [ENNReal.tsum_mul_left, slice_mass n p _ a b y hq, mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
        have e : (a - b) * ((p + ((y : ℕ) : ℤ) : ℤ) : ℝ) +
            -(a - b) * ((p + ((y : ℕ) : ℤ) : ℤ) : ℝ) = 0 := by ring
        rw [e, Real.exp_zero, one_mul]

end FiniteRangeExclusion.Growth.Corner
