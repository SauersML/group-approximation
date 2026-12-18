import Mathlib
import GroupApproximation.Growth.Rings.BoxAdjoint
import GroupApproximation.Growth.Rings.Rising
import GroupApproximation.Growth.Sign.Near
import GroupApproximation.Growth.Squeeze.Slopes
import GroupApproximation.Growth.Variance.Exchange
import GroupApproximation.Growth.Variance.MeanHeight

/-!
# The exact exponential moment in the box

The weights `boxWeight N a b` of all fronts are multiplied by `exp ((p - q) * cornerRate a b * t)`
up to the time `t`.  Count the fronts that have the height `0` at the origin at the time `t`: at the
end their weight is this factor.  At the start, sort the fronts by their height `2 * u` at the
origin.  A front that starts at this height has the weight `exp (2 * u * (b - a))` times that of the
front moved to `0`, and it ends at the height `0` if the latter ends at `-2 * u`.  So the sum over
all `u` is the mean of `exp ((a - b) * h_t(0))` over the corner (`exact_moment`).  There is no error
term, in every box and at every time.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Squeeze

open Corner Rings

variable {N m L : ℕ} {a b p q k t : ℝ}

/-- Exponential functions of the height are tame. -/
theorem tame_exp (c d : ℝ) :
    (boxRule N m a b p q k).Tame fun h : Front ↦ Real.exp (c * (((h 0 : ℤ) : ℝ) - d)) := by
  refine tame_of_move (B := Real.exp (|c| * (2 * m + 2))) (Real.exp_pos _).le fun i h ↦ ?_
  rw [Real.abs_exp, Real.abs_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_move_sub_le (a := a) (b := b) (p := p) (q := q) (k := k) i h
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  have h3 := le_abs_self (c * ((((boxRule N m a b p q k).move i h 0 : ℤ) : ℝ) - ((h 0 : ℤ) : ℝ)))
  rw [abs_mul] at h3
  linarith

/-- **Sorting by the height at the origin**, for all slopes. -/
theorem hasSum_tilted {φ : Front → ℝ} (h0 : ∀ h, 0 ≤ φ h) {s : ℝ}
    (hs : HasSum (fun u : ℤ ↦ Real.exp (2 * u * (b - a)) *
      cornerMean (L + 1) a b fun h ↦ φ (h.shift u)) s) :
    HasSum (fun h ↦ boxWeight (L + 1) a b h * φ h) s := by
  refine hasSum_swap (f := fun (u : ℤ) (h : Front) ↦
    if h 0 = 2 * u then boxWeight (L + 1) a b h * φ h else 0) (fun u h ↦ ?_) (fun u ↦ ?_) hs
    fun h ↦ ?_
  · split_ifs
    · exact mul_nonneg (Corner.boxWeight_nonneg _ _ _ h) (h0 h)
    · exact le_rfl
  · refine (Front.shiftEquiv u).hasSum_iff.1 ?_
    have e : (fun h : Front ↦ if h 0 = 2 * u then boxWeight (L + 1) a b h * φ h else 0) ∘
        Front.shiftEquiv u = fun h : Front ↦ Real.exp (2 * u * (b - a)) *
          if h 0 = 0 then boxWeight (L + 1) a b h * φ (h.shift u) else 0 := by
      funext h
      change (if h 0 + 2 * u = 2 * u then
          boxWeight (L + 1) a b (h.shift u) * φ (h.shift u) else 0) =
        Real.exp (2 * u * (b - a)) *
          if h 0 = 0 then boxWeight (L + 1) a b h * φ (h.shift u) else 0
      by_cases h1 : h 0 = 0
      · rw [if_pos (by omega), if_pos h1, Sign.boxWeight_shift, mul_assoc]
      · rw [if_neg (by omega), if_neg h1, mul_zero]
    rw [e]
    exact (hasSum_cornerMean a b fun h ↦ φ (h.shift u)).mul_left _
  · obtain ⟨r, hr⟩ : ∃ r : ℤ, h 0 = 2 * r := by
      obtain ⟨r, hr⟩ := h.2.1.two_dvd
      exact ⟨r, hr⟩
    have h1 : HasSum (fun u : ℤ ↦ if h 0 = 2 * u then boxWeight (L + 1) a b h * φ h else 0)
        (if h 0 = 2 * r then boxWeight (L + 1) a b h * φ h else 0) :=
      hasSum_single r fun u hu ↦ if_neg (by omega)
    rwa [if_pos hr] at h1

/-- The indicator that the height at the origin is `0`. -/
noncomputable def atZero (h : Front) : ℝ :=
  if h 0 = 0 then 1 else 0

theorem atZero_mem (h : Front) : 0 ≤ atZero h ∧ atZero h ≤ 1 := by
  unfold atZero
  split_ifs <;> norm_num

theorem abs_atZero_le (h : Front) : |atZero h| ≤ 1 := by
  rw [abs_of_nonneg (atZero_mem h).1]
  exact (atZero_mem h).2

/-- One front, moved to all heights: just one of them is `0`. -/
theorem hasSum_atZero (a b : ℝ) (h : Front) :
    HasSum (fun u : ℤ ↦ Real.exp (2 * u * (b - a)) * atZero (h.shift u))
      (Real.exp ((a - b) * ((h 0 : ℤ) : ℝ))) := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, h 0 = 2 * r := by
    obtain ⟨r, hr⟩ := h.2.1.two_dvd
    exact ⟨r, hr⟩
  have h1 : HasSum (fun u : ℤ ↦ Real.exp (2 * u * (b - a)) * atZero (h.shift u))
      (Real.exp (2 * ((-r : ℤ) : ℝ) * (b - a)) * atZero (h.shift (-r))) :=
    hasSum_single (-r) fun u hu ↦ by
      have e : atZero (h.shift u) = 0 := by
        change (if h 0 + 2 * u = 0 then (1 : ℝ) else 0) = 0
        exact if_neg (by omega)
      rw [e, mul_zero]
  have e1 : atZero (h.shift (-r)) = 1 := by
    change (if h 0 + 2 * -r = 0 then (1 : ℝ) else 0) = 1
    exact if_pos (by omega)
  have e2 : 2 * ((-r : ℤ) : ℝ) * (b - a) = (a - b) * ((h 0 : ℤ) : ℝ) := by
    rw [hr]
    push_cast
    ring
  rwa [e1, mul_one, e2] at h1

/-- **The exact exponential moment.** -/
theorem exact_moment (hN : 0 < N) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    cornerMean N a b ((boxRule N m a b p q k).semi t fun h ↦
      Real.exp ((a - b) * ((h 0 : ℤ) : ℝ))) = Real.exp ((p - q) * cornerRate a b * t) := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have hR := boxRule_nonneg (N := L + 1) (m := m) (a := a) (b := b) hp hq hk
  have hχ : (boxRule (L + 1) m a b p q k).Tame atZero := tame_of_bounded abs_atZero_le
  have hf : (boxRule (L + 1) m a b p q k).Tame fun h ↦
      Real.exp ((a - b) * ((h 0 : ℤ) : ℝ)) := by
    have h1 := tame_exp (N := L + 1) (m := m) (a := a) (b := b) (p := p) (q := q) (k := k)
      (a - b) 0
    simpa only [sub_zero] using h1
  -- one start
  have h5 : ∀ x : Front, HasSum (fun u : ℤ ↦ Real.exp (2 * u * (b - a)) *
      (boxRule (L + 1) m a b p q k).semi t atZero (x.shift u))
      ((boxRule (L + 1) m a b p q k).semi t (fun h ↦ Real.exp ((a - b) * ((h 0 : ℤ) : ℝ))) x) := by
    intro x
    have h1 : HasSum (fun u : ℤ ↦ (boxRule (L + 1) m a b p q k).semi t
        (fun y ↦ Real.exp (2 * u * (b - a)) * atZero (y.shift u)) x)
        ((boxRule (L + 1) m a b p q k).semi t (fun h ↦ Real.exp ((a - b) * ((h 0 : ℤ) : ℝ))) x) :=
      hasSum_semi_index hR ht (fun u y ↦ mul_nonneg (Real.exp_pos _).le (atZero_mem _).1)
        (hasSum_atZero a b)
        (fun u ↦ Variance.tame_mul_left
          (tame_of_bounded fun y : Front ↦ abs_atZero_le (y.shift u)) _) hf x
    have e : (fun u : ℤ ↦ Real.exp (2 * u * (b - a)) *
        (boxRule (L + 1) m a b p q k).semi t atZero (x.shift u)) =
        fun u : ℤ ↦ (boxRule (L + 1) m a b p q k).semi t
          (fun y ↦ Real.exp (2 * u * (b - a)) * atZero (y.shift u)) x :=
      funext fun u ↦ by rw [Variance.semi_mul_left, semi_boxRule_shift]
    rw [e]
    exact h1
  -- the mean over the corner
  have h6 : HasSum (fun u : ℤ ↦ Real.exp (2 * u * (b - a)) * cornerMean (L + 1) a b fun h ↦
      (boxRule (L + 1) m a b p q k).semi t atZero (h.shift u))
      (cornerMean (L + 1) a b ((boxRule (L + 1) m a b p q k).semi t fun h ↦
        Real.exp ((a - b) * ((h 0 : ℤ) : ℝ)))) := by
    have h1 := hasSum_sum (s := (univ : Finset (Fin (2 * L + 1 + 1) → Bool))) fun σ _ ↦
      (h5 (cornerFront L σ)).mul_left
        (∏ j : Fin (2 * L + 1 + 1), stepUp (Corner.slope a b (site L 0) j * ((sgn (σ j) : ℤ) : ℝ)))
    have e : (fun u : ℤ ↦ Real.exp (2 * u * (b - a)) * cornerMean (L + 1) a b fun h ↦
        (boxRule (L + 1) m a b p q k).semi t atZero (h.shift u)) = fun u : ℤ ↦
        ∑ σ : Fin (2 * L + 1 + 1) → Bool,
          (∏ j : Fin (2 * L + 1 + 1),
            stepUp (Corner.slope a b (site L 0) j * ((sgn (σ j) : ℤ) : ℝ))) *
            (Real.exp (2 * u * (b - a)) *
              (boxRule (L + 1) m a b p q k).semi t atZero ((cornerFront L σ).shift u)) := by
      funext u
      rw [corner_mean_eq, mul_sum]
      exact sum_congr rfl fun σ _ ↦ mul_left_comm _ _ _
    rw [e, corner_mean_eq]
    exact h1
  -- all fronts
  have h7 := (hasSum_tilted (fun h ↦ (semi_mem hR ht atZero_mem h).1) h6).tsum_eq
  have e : (fun h : Front ↦ boxWeight (L + 1) a b h * atZero h) =
      fun h : Front ↦ if h 0 = 0 then boxWeight (L + 1) a b h else 0 := by
    funext h
    rw [atZero, mul_ite, mul_one, mul_zero]
  have h8 : HasSum (fun h : Front ↦ boxWeight (L + 1) a b h * atZero h) 1 := by
    rw [e]
    exact corner_mean_one (L + 1) a b hN
  have h9 : Summable fun h : Front ↦ boxWeight (L + 1) a b h * |atZero h| :=
    h8.summable.congr fun h ↦ by rw [abs_of_nonneg (atZero_mem h).1]
  have h10 := sum_boxWeight_semi (m := m) hN hp hq hk ht h9
  rw [h7, h8.tsum_eq, mul_one] at h10
  exact h10

end GroupApproximation.Growth.Squeeze
