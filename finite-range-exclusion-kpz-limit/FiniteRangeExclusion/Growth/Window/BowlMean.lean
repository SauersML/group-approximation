/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.BoxOrder
public import FiniteRangeExclusion.Growth.Exact.Loss
public import FiniteRangeExclusion.Growth.Exact.OneHeight
public import FiniteRangeExclusion.Growth.Frame.Main
public import FiniteRangeExclusion.Growth.Variance.Exchange

/-!
# Two exclusion processes, seen by two functions of one height each

Let `f` and `g` be increasing functions of the integers that go from `0` to `1` (`Ramp`).  Read `f` at
the site `x` at time `0` and `g` at the site `z` at time `T`.  `exists_ramp_loss`: in large boxes `Exact.loss`, the
difference of the values of `J` for the exclusion processes with asymmetry `0` and `c`, is at most a
quarter of the largest step of `g`, times the difference of the second moments of
`h_T(z) - h_0(x)` for `c` and for `0`.

If `f` is a single step, the sum over the height of the start turns `J` into the mean of a convex function
of `h_T(z) - h_0(x)` (`Exact.hasSum_start`), whose second differences are the steps of `g`.  A multiple of
the square minus this function is convex too, and convex functions have larger means for larger `c`
(`Exact.BoxOrder`).  That is `lineMean_sub_le`.  In general `f` is a mean of single steps.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology

namespace FiniteRangeExclusion.Growth.Window

open Exact (Bowl BoxOrder bowl flatten gapMean lineMean)
open Variance (Mild)

/-! ### Convex functions that are linear on the left -/

section Bowl

variable {K : ℤ} {S β : ℝ} {ψ : ℤ → ℝ}

theorem bowl_bounds (h : Bowl K S ψ) (n : ℕ) : ∀ u : ℤ, K ≤ u + 2 * n → 0 ≤ ψ u ∧ ψ u ≤ n * S := by
  induction n with
  | zero =>
    intro u hu
    rw [h.right u (by omega), Nat.cast_zero, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    intro u hu
    have h1 := ih (u + 2) (by omega)
    have h2 := h.drop_mem u
    push_cast
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem bowl_mild (h : Bowl K S ψ) (hS : 0 ≤ S) : Mild ψ := by
  refine Exact.mild_of_growth (a := S * (|(K : ℝ)| + 1)) (b := 1) (by positivity) zero_le_one fun u ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = |K| + |u| :=
    ⟨(|K| + |u|).toNat, Int.toNat_of_nonneg (by positivity)⟩
  have hn' : (n : ℝ) = |(K : ℝ)| + |(u : ℝ)| := by exact_mod_cast hn
  have h1 := bowl_bounds h n u (by
    have h2 := le_abs_self K
    have h3 := neg_abs_le u
    have h4 := abs_nonneg K
    have h5 := abs_nonneg u
    omega)
  have h6 := Real.add_one_le_exp |(u : ℝ)|
  have h7 := mul_nonneg (abs_nonneg (K : ℝ)) (abs_nonneg (u : ℝ))
  have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ |(K : ℝ)| + 1)
  have h9 : (n : ℝ) ≤ (|(K : ℝ)| + 1) * Real.exp |(u : ℝ)| := by
    rw [hn']
    linarith
  rw [abs_of_nonneg h1.1, one_mul]
  refine h1.2.trans ?_
  have h10 := mul_le_mul_of_nonneg_right h9 hS
  linarith

/-- A multiple of the square, cut far out, minus a convex function whose second differences are not larger. -/
theorem isBowl_sub (hβ : 0 < β) (h : Bowl K S ψ)
    (h2 : ∀ y, ψ y - ψ (y + 1) - ψ (y + 2) + ψ (y + 3) ≤ β) {Q : ℤ} (hQ : 0 ≤ Q) (hK : K + 4 ≤ Q) :
    Bowl (Q + 2) (2 * β * Q - S) (bowl β Q fun y ↦ -1 * ψ y) := by
  have hQ' : (0 : ℝ) ≤ Q := by exact_mod_cast hQ
  constructor
  · intro y
    have h3 := Exact.flatten_convex hQ' (y : ℝ)
    unfold bowl
    push_cast
    by_cases h4 : -Q ≤ y ∧ y + 3 ≤ Q
    · have c1 : -(Q : ℝ) ≤ y := by exact_mod_cast h4.1
      have c2 : (y : ℝ) + 3 ≤ Q := by exact_mod_cast h4.2
      rw [Exact.flatten_mid c1 (by linarith),
        Exact.flatten_mid (y := (y : ℝ) + 1) (by linarith) (by linarith),
        Exact.flatten_mid (y := (y : ℝ) + 2) (by linarith) (by linarith),
        Exact.flatten_mid (y := (y : ℝ) + 3) (by linarith) c2]
      linarith [h2 y]
    · have h5 : ψ y - ψ (y + 1) - ψ (y + 2) + ψ (y + 3) = 0 := by
        rcases not_and_or.1 h4 with h6 | h6
        · have a1 := h.left y (by omega)
          have a2 := h.left (y + 1) (by omega)
          have a3 : y + 1 + 2 = y + 3 := by ring
          rw [a3] at a2
          linarith
        · rw [h.right y (by omega), h.right (y + 1) (by omega), h.right (y + 2) (by omega),
            h.right (y + 3) (by omega)]
          norm_num
      have h7 := mul_nonneg (by linarith : 0 ≤ β / 4) h3
      linarith
  · intro y hy
    have c1 : (Q : ℝ) ≤ y := by exact_mod_cast (by omega : Q ≤ y)
    rw [bowl, h.right y (by omega), flatten, Exact.nearest_right hQ' c1]
    ring
  · intro y hy
    have c1 : (y : ℝ) ≤ -Q := by exact_mod_cast (by omega : y ≤ -Q)
    have c2 : ((y + 2 : ℤ) : ℝ) ≤ -Q := by exact_mod_cast (by omega : y + 2 ≤ -Q)
    have h3 := h.left y (by omega)
    rw [bowl, bowl, flatten, flatten, Exact.nearest_left hQ' c1, Exact.nearest_left hQ' c2]
    push_cast
    linarith

/-- **The mean of a convex function grows by at most a quarter of its largest second difference times what
the second moment grows.** -/
theorem lineMean_sub_le (hO : BoxOrder) {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (x z : ℤ) (hβ : 0 < β)
    (hS : 0 ≤ S) (h : Bowl K S ψ) (h2 : ∀ y, ψ y - ψ (y + 1) - ψ (y + 2) + ψ (y + 3) ≤ β) (k : ℝ) :
    lineMean c T x z ψ - lineMean 0 T x z ψ ≤ β / 4 *
      (lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) -
        lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2)) := by
  have mψ := bowl_mild h hS
  have mψ' := Exact.mild_mul_left mψ (-1)
  -- the second moments around `0` instead of `k`
  have e1 := Exact.lineMean_id hc hT x z
  have e2 : lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) -
      lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2) =
        lineMean c T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) -
          lineMean 0 T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) := by
    rw [Exact.lineMean_sq_eq hc hT x z k, Exact.lineMean_sq_eq le_rfl hT x z k, e1]
    ring
  rw [e2]
  obtain ⟨V, hV⟩ : ∃ V, V = lineMean c T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = lineMean 0 T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = lineMean 0 T x z (fun u ↦ (u : ℝ) ^ 4) := ⟨_, rfl⟩
  rw [← hV, ← hV₀]
  have key : ∀ Q : ℤ, 0 < Q → K + 4 ≤ Q → S < 2 * β * Q →
      lineMean c T x z ψ - lineMean 0 T x z ψ ≤ β / 4 * (V - V₀ + E / (Q : ℝ) ^ 2) := by
    intro Q hQ hK hSQ
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have m1 : Mild fun u : ℤ ↦ flatten Q u := Exact.mild_flatten hQ'.le
    have h5 := Exact.lineMean_bowl_le hO hc hT x z (sub_pos.2 hSQ) (Exact.mild_bowl mψ' hQ.le)
      (isBowl_sub hβ h h2 hQ.le hK)
    rw [Exact.lineMean_bowl le_rfl hT mψ' hQ.le, Exact.lineMean_bowl hc hT mψ' hQ.le, e1,
      Exact.lineMean_mul_left le_rfl hT mψ, Exact.lineMean_mul_left hc hT mψ] at h5
    have h6 : lineMean c T x z (fun u ↦ flatten Q u) ≤ V := by
      rw [hV]
      refine Exact.lineMean_mono hc hT m1 (Variance.mild_sq 0) fun u ↦ ?_
      rw [sub_zero]
      exact Exact.flatten_le Q u
    have h7 : V₀ - E / (Q : ℝ) ^ 2 ≤ lineMean 0 T x z (fun u ↦ flatten Q u) := by
      have m2 := Exact.mild_mul_left Exact.mild_fourth (-(1 / (Q : ℝ) ^ 2))
      have h8 := Exact.lineMean_mono (x := x) (z := z) le_rfl hT
        (Exact.mild_add (Variance.mild_sq 0) m2) m1 fun u ↦ by
          have h9 := Exact.sq_sub_le_flatten hQ' (u : ℝ)
          rw [sub_zero]
          have e : (u : ℝ) ^ 4 / (Q : ℝ) ^ 2 = 1 / (Q : ℝ) ^ 2 * (u : ℝ) ^ 4 := by ring
          rw [e] at h9
          linarith
      rw [Exact.lineMean_add le_rfl hT (Variance.mild_sq 0) m2,
        Exact.lineMean_mul_left le_rfl hT Exact.mild_fourth, ← hV₀, ← hE] at h8
      have e : E / (Q : ℝ) ^ 2 = 1 / (Q : ℝ) ^ 2 * E := by ring
      rw [e]
      linarith
    have h8 := mul_le_mul_of_nonneg_left (sub_le_sub h6 h7) (by linarith : 0 ≤ β / 4)
    linarith
  have hE0 : 0 ≤ E := by
    have h3 := Exact.lineMean_mono (x := x) (z := z) le_rfl hT (Exact.mild_const 0) Exact.mild_fourth
      fun u ↦ by positivity
    rwa [Exact.lineMean_const le_rfl hT, ← hE] at h3
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- a flat part that is long enough
  obtain ⟨n, hn⟩ := exists_nat_ge (β * E / ε + S / (2 * β))
  have n1 : β * E / ε ≤ n := by linarith [div_nonneg hS (by positivity : 0 ≤ 2 * β)]
  have n2 : S / (2 * β) ≤ n := by linarith [div_nonneg (mul_nonneg hβ.le hE0) hε.le]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = max (K + 4) (n + 1) := ⟨_, rfl⟩
  have q1 : K + 4 ≤ Q := by
    rw [hQ]
    exact le_max_left _ _
  have q2 : (n : ℤ) + 1 ≤ Q := by
    rw [hQ]
    exact le_max_right _ _
  have q3 : (n : ℝ) + 1 ≤ Q := by exact_mod_cast q2
  have q4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have q5 : S < 2 * β * Q := by
    have h3 := (div_le_iff₀ (by positivity : 0 < 2 * β)).1 n2
    have h4 := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ 2 * β)
    linarith
  have small : β / 4 * (E / (Q : ℝ) ^ 2) ≤ ε := by
    have h3 : 0 < (Q : ℝ) ^ 2 := by
      have h4 : 0 < (Q : ℝ) := by linarith
      positivity
    rw [← mul_div_assoc, div_le_iff₀ h3]
    have h4 := (div_le_iff₀ hε).1 n1
    have h5 : (n : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h8 := mul_nonneg (by linarith : 0 ≤ (Q : ℝ) - 1) (by linarith : 0 ≤ (Q : ℝ))
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hε.le
    have h7 := mul_nonneg hβ.le hE0
    linarith
  have a1 := key Q (by omega) q1 q5
  rw [mul_add] at a1
  linarith

end Bowl

/-! ### Ramps -/

/-- An increasing function of the integers that is `0` up to `-K` and `1` from `K` on, with steps of at most
`β`. -/
structure Ramp (K : ℤ) (β : ℝ) (g : ℤ → ℝ) : Prop where
  mono : Monotone g
  low : ∀ y, y ≤ -K → g y = 0
  high : ∀ y, K ≤ y → g y = 1
  step : ∀ y, g (y + 1) - g y ≤ β

section Ramp

variable {K : ℤ} {β : ℝ} {g : ℤ → ℝ}

theorem Ramp.nonneg (h : Ramp K β g) (y : ℤ) : 0 ≤ g y := by
  rw [← h.low _ (min_le_right y (-K))]
  exact h.mono (min_le_left _ _)

theorem Ramp.le_one (h : Ramp K β g) (y : ℤ) : g y ≤ 1 := by
  rw [← h.high _ (le_max_right y K)]
  exact h.mono (le_max_left _ _)

theorem Ramp.shift (h : Ramp K β g) (r : ℤ) : Ramp (K + |r|) β fun y ↦ g (y + r) where
  mono y y' e := h.mono (by linarith)
  low y hy := h.low _ (by linarith [le_abs_self r])
  high y hy := h.high _ (by linarith [neg_abs_le r])
  step y := by
    have e : y + 1 + r = y + r + 1 := by ring
    rw [e]
    exact h.step (y + r)

/-- The sum of `1 - g` over every second integer from `u` on. -/
noncomputable def stack (g : ℤ → ℝ) (u : ℤ) : ℝ :=
  ∑' v : ℕ, (1 - g (u + 2 * v))

theorem Ramp.stack_sub (h : Ramp K β g) (u : ℤ) : stack g u - stack g (u + 2) = 1 - g u := by
  have h1 : Summable fun v : ℕ ↦ 1 - g (u + 2 * (v : ℤ)) :=
    (hasSum_sum_of_ne_finset_zero (s := range (K - u).toNat) fun v hv ↦ by
      rw [mem_range] at hv
      rw [h.high _ (by omega), sub_self]).summable
  have h2 := h1.tsum_eq_zero_add
  have e : ∀ v : ℕ, u + 2 * ((v + 1 : ℕ) : ℤ) = u + 2 + 2 * (v : ℤ) := fun v ↦ by
    push_cast
    ring
  have h3 : stack g u = (1 - g (u + 2 * ((0 : ℕ) : ℤ))) + stack g (u + 2) :=
    h2.trans (congrArg (_ + ·) (tsum_congr fun v ↦ by rw [e]))
  rw [h3, Nat.cast_zero, mul_zero, add_zero]
  ring

theorem Ramp.isBowl (h : Ramp K β g) : Bowl K 1 (stack g) where
  convex y := by
    have h1 := h.stack_sub y
    have h2 := h.stack_sub (y + 1)
    have e : y + 1 + 2 = y + 3 := by ring
    rw [e] at h2
    linarith [h.mono (by omega : y ≤ y + 1)]
  right y hy := (tsum_congr fun v : ℕ ↦ by rw [h.high _ (by omega), sub_self]).trans tsum_zero
  left y hy := by rw [h.stack_sub, h.low y hy, sub_zero]

theorem Ramp.stack_step (h : Ramp K β g) (y : ℤ) :
    stack g y - stack g (y + 1) - stack g (y + 2) + stack g (y + 3) ≤ β := by
  have h1 := h.stack_sub y
  have h2 := h.stack_sub (y + 1)
  have e : y + 1 + 2 = y + 3 := by ring
  rw [e] at h2
  linarith [h.step y]

end Ramp

/-! ### The first function a single step -/

section Step

variable {L m : ℕ} {c T : ℝ} {x z : ℤ}

/-- `Exact.hasSum_start` for a start of any height. -/
theorem hasSum_start_at {K : ℤ} {S : ℝ} {ψ : ℤ → ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hm : Mild ψ)
    (h : Bowl K S ψ) (j : ℤ) {r : ℤ} (hr : r = x % 2 + 2 * j) :
    HasSum (fun f : Front ↦ boxWeight (L + 1) 0 0 f * (if r ≤ f x then
      (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T
        (fun y : Front ↦ ψ (y z - r) - ψ (y z - r + 2)) f else 0))
      (gapMean (L + 1) m c T x z ψ) := by
  refine (Front.shiftEquiv j).hasSum_iff.1 ?_
  refine (Exact.hasSum_start (L := L) (m := m) (x := x) (z := z) hc hT hm h).congr_fun fun f ↦ ?_
  change boxWeight (L + 1) 0 0 (f.shift j) * (if r ≤ f.shift j x then
    (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T
      (fun y : Front ↦ ψ (y z - r) - ψ (y z - r + 2)) (f.shift j) else 0) = _
  have e : (fun y : Front ↦ ψ ((y.shift j) z - r) - ψ ((y.shift j) z - r + 2)) =
      fun y : Front ↦ ψ (y z - x % 2) - ψ (y z - x % 2 + 2) := by
    funext y
    have e1 : (y.shift j) z - r = y z - x % 2 := by
      rw [Front.shift_apply, hr]
      ring
    rw [e1]
  rw [boxWeight_shift, semi_boxRule_shift, e]
  exact congrArg _ (if_congr (by rw [Front.shift_apply, hr]; constructor <;> intro i <;> omega) rfl rfl)

/-- **A single step at the start.** -/
theorem hasSum_step {K : ℤ} {β : ℝ} {g : ℤ → ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hg : Ramp K β g) (j : ℤ)
    {r : ℤ} (hr : r = x % 2 + 2 * j) :
    HasSum (fun f : Front ↦ boxWeight (L + 1) 0 0 f *
      ((if r ≤ f x then 1 else 0) * Exact.lead (L + 1) m 0 0 c T (fun h ↦ g (h z)) f))
      (gapMean (L + 1) m c T x z (stack fun y ↦ g (y + r)) -
        gapMean (L + 1) m 0 T x z (stack fun y ↦ g (y + r))) := by
  have hg' := hg.shift r
  have mild := bowl_mild hg'.isBowl zero_le_one
  have tame : ∀ c : ℝ, (boxRule (L + 1) m 0 0 (1 + c) c 0).Tame fun h : Front ↦ g (h z) := fun c ↦
    Rings.tame_of_bounded (M := 1) fun h ↦ abs_le.2 ⟨by linarith [hg.nonneg (h z)], hg.le_one (h z)⟩
  have e : (fun y : Front ↦ stack (fun y ↦ g (y + r)) (y z - r) -
      stack (fun y ↦ g (y + r)) (y z - r + 2)) = fun y : Front ↦ 1 + -1 * g (y z) := by
    funext y
    rw [hg'.stack_sub, sub_add_cancel]
    ring
  have h1 := hasSum_start_at (L := L) (m := m) (x := x) (z := z) hc hT mild hg'.isBowl j hr
  have h0 := hasSum_start_at (L := L) (m := m) (x := x) (z := z) le_rfl hT mild hg'.isBowl j hr
  rw [e] at h0 h1
  refine (h1.sub h0).congr_fun fun f ↦ ?_
  change boxWeight (L + 1) 0 0 f * ((if r ≤ f x then (1 : ℝ) else 0) *
    ((boxRule (L + 1) m 0 0 (1 + 0) 0 0).semi T (fun h ↦ g (h z)) f -
      (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T (fun h ↦ g (h z)) f)) =
    boxWeight (L + 1) 0 0 f * (if r ≤ f x then
      (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T (fun y : Front ↦ 1 + -1 * g (y z)) f else 0) -
    boxWeight (L + 1) 0 0 f * (if r ≤ f x then
      (boxRule (L + 1) m 0 0 (1 + 0) 0 0).semi T (fun y : Front ↦ 1 + -1 * g (y z)) f else 0)
  rw [Rings.semi_affine (tame c), Rings.semi_affine (tame 0)]
  by_cases h3 : r ≤ f x
  · rw [if_pos h3, if_pos h3, if_pos h3]
    ring
  · rw [if_neg h3, if_neg h3, if_neg h3]
    ring

end Step

/-! ### A ramp is a mean of single steps -/

theorem sum_steps {f : ℤ → ℝ} {v r₀ : ℤ} (hv : Even (v - r₀)) (M : ℕ) :
    ∑ n ∈ range M, (f (r₀ + 2 * n) - f (r₀ + 2 * n - 2)) * (if r₀ + 2 * (n : ℤ) ≤ v then 1 else 0) =
      f (min v (r₀ + 2 * M - 2)) - f (min v (r₀ - 2)) := by
  obtain ⟨i, hi⟩ := hv
  induction M with
  | zero => rw [sum_range_zero, Nat.cast_zero, mul_zero, add_zero, sub_self]
  | succ M ih =>
    rw [sum_range_succ, ih]
    have e : r₀ + 2 * ((M + 1 : ℕ) : ℤ) - 2 = r₀ + 2 * M := by
      push_cast
      ring
    rw [e]
    by_cases h : r₀ + 2 * (M : ℤ) ≤ v
    · rw [if_pos h, min_eq_right h, min_eq_right (by omega : r₀ + 2 * (M : ℤ) - 2 ≤ v)]
      ring
    · rw [if_neg h, min_eq_left (by omega : v ≤ r₀ + 2 * (M : ℤ)),
        min_eq_left (by omega : v ≤ r₀ + 2 * (M : ℤ) - 2)]
      ring

/-- **Two exclusion processes, seen by two ramps**, in large boxes. -/
theorem exists_ramp_loss {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (m : ℕ) (x z : ℤ) {K K' : ℤ} {β β' : ℝ}
    {f g : ℤ → ℝ} (hf : Ramp K β' f) (hg : Ramp K' β g) (hβ : 0 < β) (k : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, Exact.loss (L + 1) m 0 0 c T (fun h ↦ f (h x)) (fun h ↦ g (h z)) ≤
      β / 4 * (lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) -
        lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2)) + η := by
  have hO : BoxOrder := Exact.boxOrder_of falls test_rises Corner.converges
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℤ) = |K| + 2 := ⟨(|K| + 2).toNat, Int.toNat_of_nonneg (by positivity)⟩
  have hK := le_abs_self K
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℤ, r₀ = x % 2 + 2 * -(A : ℤ) := ⟨_, rfl⟩
  have hx := Int.emod_two_eq_zero_or_one x
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℤ → ℝ, ∀ n, ψ n = stack fun y ↦ g (y + (r₀ + 2 * n)) := ⟨_, fun _ ↦ rfl⟩
  -- every single step
  have one : ∀ n : ℕ, ∃ L₀ : ℕ, ∀ L ≥ L₀, gapMean (L + 1) m c T x z (ψ n) -
      gapMean (L + 1) m 0 T x z (ψ n) ≤ β / 4 * (lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) -
        lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2)) + η := by
    intro n
    have hg' := hg.shift (r₀ + 2 * n)
    have mild := bowl_mild hg'.isBowl zero_le_one
    rw [← hψ] at mild
    have h1 := (Exact.tendsto_gapMean (x := x) (z := z) mild hc hT m).sub
      (Exact.tendsto_gapMean (x := x) (z := z) mild le_rfl hT m)
    have h2 : lineMean c T x z (ψ n) - lineMean 0 T x z (ψ n) < β / 4 *
        (lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) -
          lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2)) + η := by
      have h3 := lineMean_sub_le hO hc hT x z hβ zero_le_one hg'.isBowl hg'.stack_step k
      rw [← hψ] at h3
      linarith
    obtain ⟨L₀, h3⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds h2))
    exact ⟨L₀, fun L hL ↦ (h3 L hL).le⟩
  choose L₁ hL₁ using one
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * A + 2 := ⟨_, rfl⟩
  refine ⟨(range M).sup L₁, fun L hL ↦ ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ n, a n = f (r₀ + 2 * n) - f (r₀ + 2 * n - 2) := ⟨_, fun _ ↦ rfl⟩
  have a0 : ∀ n, 0 ≤ a n := fun n ↦ by
    rw [ha]
    exact sub_nonneg.2 (hf.mono (by omega))
  have ends : ∀ v : ℤ, f (min v (r₀ + 2 * M - 2)) - f (min v (r₀ - 2)) = f v := by
    intro v
    rw [hf.low (min v (r₀ - 2)) ((min_le_right _ _).trans (by omega)), sub_zero]
    by_cases h : v ≤ r₀ + 2 * M - 2
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), hf.high _ (by omega), hf.high _ (by omega)]
  have total : ∑ n ∈ range M, a n = 1 := by
    have h1 := sum_steps (f := f) (v := r₀ + 2 * (M : ℤ)) (r₀ := r₀) ⟨M, by ring⟩ M
    rw [ends, hf.high _ (by omega)] at h1
    rw [← h1]
    refine sum_congr rfl fun n hn ↦ ?_
    have h2 := mem_range.1 hn
    rw [ha, if_pos (by omega), mul_one]
  have split : ∀ h : Front, f (h x) = ∑ n ∈ range M, a n * if r₀ + 2 * (n : ℤ) ≤ h x then 1 else 0 := by
    intro h
    have h1 : Even (h x - r₀) := by
      have h2 := Int.even_iff.1 (Exact.front_parity h x)
      rw [Int.even_iff]
      omega
    rw [← ends (h x), ← sum_steps h1 M]
    exact sum_congr rfl fun n _ ↦ by rw [ha]
  have h1 := hasSum_sum (s := range M) fun n _ ↦ (hasSum_step (L := L) (m := m) (x := x) (z := z) hc hT hg
    (-(A : ℤ) + n) (r := r₀ + 2 * n) (by rw [hr₀]; ring)).mul_left (a n)
  have h2 : Exact.loss (L + 1) m 0 0 c T (fun h ↦ f (h x)) (fun h ↦ g (h z)) =
      ∑ n ∈ range M, a n * (gapMean (L + 1) m c T x z (ψ n) - gapMean (L + 1) m 0 T x z (ψ n)) := by
    refine (tsum_congr fun h ↦ ?_).trans (h1.tsum_eq.trans (sum_congr rfl fun n _ ↦ by rw [hψ]))
    change boxWeight (L + 1) 0 0 h *
      (f (h x) * Exact.lead (L + 1) m 0 0 c T (fun h ↦ g (h z)) h) = _
    rw [split h, sum_mul, mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring
  rw [h2]
  refine (sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
    (hL₁ n L ((le_sup hn).trans hL)) (a0 n)).trans (le_of_eq ?_)
  rw [← sum_mul, total, one_mul]

end FiniteRangeExclusion.Growth.Window
