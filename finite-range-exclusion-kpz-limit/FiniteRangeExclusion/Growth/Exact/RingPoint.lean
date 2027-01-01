/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingMain
public import FiniteRangeExclusion.Growth.Exact.RingPointStatement

/-!
# The fluctuations at one site for all asymmetries: proof

`RingSpread` bounds the sum over all sites of the differences of the second moments.  So among `R`
neighbouring sites there is one with a difference of at most `4 * c * T / R`.  From one site to
another at the distance `r` the standard deviation changes by at most `√r` (`sqrt_spread_le`):

* the law of the shape does not change in time (`sum_semi_shape`);
* in equilibrium the mean of `(h(x + r) - h(x)) ^ 2` is at most `r` (`sum_gap_le`), because two
  different steps of a closed path have a negative correlation (`corr_nonpos`).  It is the same for
  all pairs of steps, since a reflection at a site exchanges the two steps next to it, and the sum
  of all steps is zero.
-/

@[expose] public section

set_option autoImplicit false

open Finset Function

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

variable {N : ℕ} [NeZero N] {h : ZMod N → ℤ} {x y i j : ZMod N} {c : ℝ}

/-! ### The law of the shape does not change -/

omit [NeZero N] in
theorem flip_val (y : ZMod N) (s : Shape N) :
    (s.flip y).1 = pose 1 (-reflect y s.1 0) (reflect y s.1) :=
  (s.2.1.reflect y).shape_val

/-- A function of closed paths that depends only on their shape has the same mean at all times. -/
theorem sum_semi_shape (c : ℝ) {f : (ZMod N → ℤ) → ℝ} (hT : (ringRule N c).Tame f)
    (hf : ∀ h, IsLoop h → ∀ k, f (pose 1 k h) = f h) (t : ℝ) :
    ∑ s : Shape N, (ringRule N c).semi t f s.1 = ∑ s : Shape N, f s.1 := by
  have h1 : ∀ f : (ZMod N → ℤ) → ℝ, (∀ h, IsLoop h → ∀ k, f (pose 1 k h) = f h) →
      ∀ h, IsLoop h → ∀ k, (ringRule N c).gen f (pose 1 k h) = (ringRule N c).gen f h := by
    intro f hf h hh k
    rw [gen_loop (hh.pose (Or.inl rfl) k), gen_loop hh]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hh.bend_pose (Or.inl rfl), one_mul, reflect_pose, hf _ (hh.reflect y), hf _ hh]
  have h2 : ∀ f : (ZMod N → ℤ) → ℝ, (∀ h, IsLoop h → ∀ k, f (pose 1 k h) = f h) →
      ∑ s : Shape N, (ringRule N c).gen f s.1 = 0 := by
    intro f hf
    have k1 : ∀ s ∈ (univ : Finset (Shape N)), (ringRule N c).gen f s.1 =
        ∑ y, ((1 + 2 * c) / 2 + 1 / 2 * (bend y s.1 : ℝ)) * (f (s.flip y).1 - f s.1) :=
      fun s _ ↦ (gen_loop s.2.1 c f).trans (sum_congr rfl fun y _ ↦ by
        rw [flip_val, hf _ (s.2.1.reflect y)])
    have k2 : ∀ y ∈ (univ : Finset (ZMod N)), ∑ s : Shape N,
        ((1 + 2 * c) / 2 + 1 / 2 * (bend y s.1 : ℝ)) * (f (s.flip y).1 - f s.1) =
          ∑ s : Shape N, -(f s.1 * (bend y s.1 : ℝ)) := fun y _ ↦ by
      have k3 : ∑ s : Shape N, ((1 + 2 * c) / 2 - 1 / 2 * (bend y (s.flip y).1 : ℝ)) *
          f (s.flip y).1 = ∑ s : Shape N, ((1 + 2 * c) / 2 - 1 / 2 * (bend y s.1 : ℝ)) * f s.1 :=
        (surface (0 : ZMod N)).sum_flip y fun s ↦
          ((1 + 2 * c) / 2 - 1 / 2 * (bend y s.1 : ℝ)) * f s.1
      have k4 : ∑ s : Shape N, ((1 + 2 * c) / 2 + 1 / 2 * (bend y s.1 : ℝ)) *
          (f (s.flip y).1 - f s.1) =
          ∑ s : Shape N, ((1 + 2 * c) / 2 - 1 / 2 * (bend y (s.flip y).1 : ℝ)) * f (s.flip y).1 -
            ∑ s : Shape N, ((1 + 2 * c) / 2 + 1 / 2 * (bend y s.1 : ℝ)) * f s.1 := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [s.bend_flip, Int.cast_neg]
        ring
      rw [k4, k3, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ ↦ by ring
    rw [sum_congr rfl k1, sum_comm, sum_congr rfl k2, sum_comm]
    refine sum_eq_zero fun s _ ↦ ?_
    rw [sum_neg_distrib, ← mul_sum, ← Int.cast_sum, s.2.1.sum_bend, Int.cast_zero, mul_zero,
      neg_zero]
  have h3 := sum_semi (R := ringRule N c) (s := (univ : Finset (Shape N))) (w := fun _ ↦ (1 : ℝ))
    (x := fun s ↦ s.1) (P := fun f ↦ ∀ h, IsLoop h → ∀ k, f (pose 1 k h) = f h) (c := 0) h1
    (fun f hf ↦ by
      simp only [one_mul]
      rw [h2 f hf, zero_mul]) hf hT t
  simp only [one_mul, zero_mul, Real.exp_zero] at h3
  exact h3

/-! ### Two steps of a closed path -/

omit [NeZero N] in
theorem natCast_inj_of_lt {a b : ℕ} (ha : a < N) (hb : b < N) (e : (a : ZMod N) = b) : a = b := by
  have h1 : (a : ZMod N).val = a := ZMod.val_natCast_of_lt ha
  have h2 : (b : ZMod N).val = b := ZMod.val_natCast_of_lt hb
  rw [← h1, ← h2, e]

omit [NeZero N] in
/-- The step after the site `i`. -/
def stepAt (i : ZMod N) (h : ZMod N → ℤ) : ℤ :=
  h (i + 1) - h i

omit [NeZero N] in
theorem stepAt_pose (i : ZMod N) (k : ℤ) (h : ZMod N → ℤ) : stepAt i (pose 1 k h) = stepAt i h := by
  change 1 * h (i + 1) + k - (1 * h i + k) = h (i + 1) - h i
  ring

omit [NeZero N] in
theorem IsLoop.stepAt_sq (hh : IsLoop h) (i : ZMod N) : stepAt i h * stepAt i h = 1 := by
  have h1 : stepAt i h = 1 ∨ stepAt i h = -1 := by
    have h2 := hh i
    unfold stepAt
    omega
  rcases h1 with e | e <;> rw [e] <;> norm_num

omit [NeZero N] in
/-- The reflection at a site exchanges the two steps next to it. -/
theorem IsLoop.stepAt_reflect (hh : IsLoop h) (j : ZMod N) :
    stepAt j (Exact.reflect (j + 1) h) = stepAt (j + 1) h := by
  unfold stepAt
  rw [reflect_self, reflect_ne (hh.ne_right j).symm, add_sub_cancel_right]
  ring

omit [NeZero N] in
theorem stepAt_reflect_of_ne (h1 : i ≠ y) (h2 : i + 1 ≠ y) (h : ZMod N → ℤ) :
    stepAt i (reflect y h) = stepAt i h := by
  unfold stepAt
  rw [reflect_ne h1, reflect_ne h2]

/-- The sum over all shapes of the product of two steps. -/
noncomputable def corr (i j : ZMod N) : ℝ :=
  ∑ s : Shape N, (stepAt i s.1 : ℝ) * (stepAt j s.1 : ℝ)

theorem corr_self (i : ZMod N) : corr i i = Fintype.card (Shape N) := by
  unfold corr
  rw [← card_univ, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← Int.cast_mul, s.2.1.stepAt_sq, Int.cast_one, Nat.cast_one]

theorem corr_next (h1 : i ≠ j) (h2 : i ≠ j + 1) : corr i (j + 1) = corr i j := by
  have k : ∑ s : Shape N, (stepAt i (s.flip (j + 1)).1 : ℝ) * (stepAt j (s.flip (j + 1)).1 : ℝ) =
      ∑ s : Shape N, (stepAt i s.1 : ℝ) * (stepAt j s.1 : ℝ) :=
    (surface (0 : ZMod N)).sum_flip (j + 1) fun s ↦ (stepAt i s.1 : ℝ) * (stepAt j s.1 : ℝ)
  unfold corr
  rw [← k]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [flip_val, stepAt_pose, stepAt_pose, s.2.1.stepAt_reflect,
    stepAt_reflect_of_ne h2 fun e ↦ h1 (add_right_cancel e)]

/-- All pairs of different steps have the same correlation. -/
theorem corr_eq (h1 : i ≠ j) : corr i j = corr i (i + 1) := by
  have key : ∀ n : ℕ, n + 1 < N → corr i (i + 1 + n) = corr i (i + 1) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ by rw [Nat.cast_zero, add_zero]
    | succ n ih =>
      intro hn
      have k1 : ∀ m : ℕ, 0 < m → m < N → i ≠ i + (m : ZMod N) := fun m h0 hm e ↦ by
        have k2 : ((m : ℕ) : ZMod N) = 0 := left_eq_add.1 e
        exact absurd (Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff (ZMod N) N m).1 k2)) (by omega)
      have k2 : i ≠ i + 1 + n := fun e ↦ k1 (n + 1) (by omega) (by omega) (e.trans (by
        push_cast
        ring))
      have k3 : i ≠ i + 1 + n + 1 := fun e ↦ k1 (n + 2) (by omega) (by omega) (e.trans (by
        push_cast
        ring))
      have k4 : i + 1 + ((n + 1 : ℕ) : ZMod N) = i + 1 + n + 1 := by
        push_cast
        ring
      rw [k4, corr_next k2 k3, ih (by omega)]
  obtain ⟨n, hn, e⟩ := exists_walk j (i + 1)
  rw [← e]
  refine key n (lt_of_le_of_ne hn fun k ↦ h1 ?_)
  have k1 : ((n + 1 : ℕ) : ZMod N) = 0 := by rw [k, ZMod.natCast_self]
  push_cast at k1
  rw [← e, add_assoc, add_comm (1 : ZMod N), k1, add_zero]

/-- **Two different steps are negatively correlated.** -/
theorem corr_nonpos (h1 : i ≠ j) : corr i j ≤ 0 := by
  have k1 : ∑ j, corr i j = 0 := by
    unfold corr
    rw [sum_comm]
    refine sum_eq_zero fun s _ ↦ ?_
    have e : ∑ j, s.1 (j + 1) = ∑ j, s.1 j := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) s.1
    have e2 : ∑ j, stepAt j s.1 = 0 := by
      unfold stepAt
      rw [sum_sub_distrib, e, sub_self]
    rw [← mul_sum, ← Int.cast_sum, e2, Int.cast_zero, mul_zero]
  rw [← add_sum_erase _ _ (mem_univ i), corr_self,
    sum_congr rfl fun j hj ↦ corr_eq (ne_of_mem_erase hj).symm, sum_const, nsmul_eq_mul,
    ← corr_eq h1] at k1
  have k2 : (0 : ℝ) < #(univ.erase i) := Nat.cast_pos.2 (card_pos.2
    ⟨j, mem_erase.2 ⟨h1.symm, mem_univ j⟩⟩)
  have k3 : (0 : ℝ) ≤ Fintype.card (Shape N) := Nat.cast_nonneg _
  by_contra k4
  have k5 := mul_pos k2 (not_le.1 k4)
  linarith

/-- The sum over all shapes of the squared difference of two heights. -/
noncomputable def gap (x y : ZMod N) : ℝ :=
  ∑ s : Shape N, ((s.1 y : ℝ) - (s.1 x : ℝ)) ^ 2

theorem gap_comm (x y : ZMod N) : gap x y = gap y x :=
  sum_congr rfl fun _ _ ↦ by ring

/-- In equilibrium the variance of a difference of heights is at most the distance. -/
theorem sum_gap_le (x : ZMod N) (r : ℕ) (hr : r ≤ N) :
    gap x (x + r) ≤ r * Fintype.card (Shape N) := by
  induction r with
  | zero =>
    unfold gap
    rw [Nat.cast_zero, Nat.cast_zero, add_zero, zero_mul]
    exact le_of_eq (sum_eq_zero fun s _ ↦ by ring)
  | succ r ih =>
    have e1 : x + ((r + 1 : ℕ) : ZMod N) = x + r + 1 := by
      push_cast
      ring
    have k1 : ∀ s : Shape N, (s.1 (x + r) : ℝ) - (s.1 x : ℝ) =
        ∑ n ∈ range r, (stepAt (x + (n : ZMod N)) s.1 : ℝ) := by
      intro s
      have k2 : ∑ n ∈ range r, ((s.1 (x + ((n + 1 : ℕ) : ZMod N)) : ℝ) -
          (s.1 (x + (n : ZMod N)) : ℝ)) =
          (s.1 (x + (r : ZMod N)) : ℝ) - (s.1 (x + ((0 : ℕ) : ZMod N)) : ℝ) :=
        sum_range_sub (fun n : ℕ ↦ (s.1 (x + (n : ZMod N)) : ℝ)) r
      have k3 : (s.1 (x + ((0 : ℕ) : ZMod N)) : ℝ) = s.1 x := by rw [Nat.cast_zero, add_zero]
      rw [k3] at k2
      rw [← k2]
      refine sum_congr rfl fun n _ ↦ ?_
      unfold stepAt
      rw [Int.cast_sub, show x + ((n + 1 : ℕ) : ZMod N) = x + n + 1 by push_cast; ring]
    have k2 : gap x (x + r + 1) = gap x (x + r) +
        2 * ∑ n ∈ range r, corr (x + (n : ZMod N)) (x + (r : ZMod N)) +
          corr (x + (r : ZMod N)) (x + (r : ZMod N)) := by
      unfold gap corr
      rw [sum_comm, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [← sum_mul, ← k1 s]
      unfold stepAt
      push_cast
      ring
    have k3 : ∑ n ∈ range r, corr (x + (n : ZMod N)) (x + r) ≤ 0 := by
      refine sum_nonpos fun n hn ↦ corr_nonpos fun e ↦ ?_
      have k4 : (n : ZMod N) = r := add_left_cancel e
      have k5 := mem_range.1 hn
      exact absurd (natCast_inj_of_lt (by omega) (by omega) k4) (by omega)
    rw [e1, k2, corr_self]
    have k4 := ih (by omega)
    push_cast
    linarith

/-! ### From one site to another -/

/-- If `C` is at most `(1 + a) * A + (1 + 1 / a) * B` for every `a > 0`, then `√C ≤ √A + √B`. -/
theorem sqrt_le_add_of_forall {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ a, 0 < a → C ≤ (1 + a) * A + (1 + 1 / a) * B) : √C ≤ √A + √B := by
  obtain ⟨p, hp⟩ : ∃ p, p = √A := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √B := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by
    rw [hp]
    exact Real.sqrt_nonneg A
  have q0 : 0 ≤ q := by
    rw [hq]
    exact Real.sqrt_nonneg B
  have p1 : A = p * p := by rw [hp, Real.mul_self_sqrt hA]
  have q1 : B = q * q := by rw [hq, Real.mul_self_sqrt hB]
  rw [← hp, ← hq]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg p0 q0, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  -- `e` is added to both roots, so that nothing is divided by zero
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, 0 < e ∧ e * (p + q) ≤ ε := by
    refine ⟨ε / (p + q + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have k := h ((q + e) / (p + e)) (by positivity)
  have k1 : (q + e) / (p + e) * A ≤ (q + e) * p := by
    rw [p1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_nonneg (mul_nonneg (add_nonneg q0 he.le) p0) he.le
    nlinarith
  have k2 : 1 / ((q + e) / (p + e)) * B ≤ (p + e) * q := by
    rw [one_div_div, q1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_nonneg (mul_nonneg (add_nonneg p0 he.le) q0) he.le
    nlinarith
  obtain ⟨α, hα⟩ : ∃ α, α = (q + e) / (p + e) := ⟨_, rfl⟩
  rw [← hα] at k k1 k2
  nlinarith

omit [NeZero N] in
theorem ringRule_nonneg (hc : 0 ≤ c) : (ringRule N c).Nonneg := by
  rintro (i | i)
  · change 0 ≤ 1 + c
    linarith
  · exact hc

theorem tame_gap (c : ℝ) (x y : ZMod N) :
    (ringRule N c).Tame fun h ↦ ((h y : ℝ) - (h x : ℝ)) ^ 2 := by
  refine tame_of_growth (a := 4) (b := 2) c (by norm_num) fun h K hK hh ↦ ?_
  have k1 : |(h y : ℝ) - (h x : ℝ)| ≤ 2 * K := by
    have k2 : |h y - h x| ≤ 2 * K := by
      have k3 := hh y
      have k4 := hh x
      exact abs_le.2 ⟨by omega, by omega⟩
    exact_mod_cast k2
  have k0 : (0 : ℝ) ≤ K := Int.cast_nonneg hK
  have k2 : (K : ℝ) ≤ Real.exp K := by
    have := Real.add_one_le_exp (K : ℝ)
    linarith
  have k3 : Real.exp (2 * K) = Real.exp K * Real.exp K := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [abs_of_nonneg (sq_nonneg _), k3, ← sq_abs, sq]
  calc |(h y : ℝ) - (h x : ℝ)| * |(h y : ℝ) - (h x : ℝ)|
      ≤ (2 * K) * (2 * K) := mul_le_mul k1 k1 (abs_nonneg _) (by linarith)
    _ = 4 * ((K : ℝ) * K) := by ring
    _ ≤ 4 * (Real.exp K * Real.exp K) := by
        have := mul_le_mul k2 k2 k0 (Real.exp_pos _).le
        linarith

theorem spread_nonneg (hc : 0 ≤ c) {T : ℝ} (hT : 0 ≤ T) (k : ℝ) (x : ZMod N) :
    0 ≤ spread N c k T x := by
  refine div_nonneg (sum_nonneg fun s _ ↦ ?_) (Nat.cast_nonneg _)
  have k1 := semi_le_semi (ringRule_nonneg hc) hT (tame_const 0)
    (tame_loops c x (mild_sq k)) (fun h ↦ sq_nonneg _) s.1
  rwa [semi_const] at k1

/-- From one site to another the standard deviation changes by at most the root of the distance. -/
theorem sqrt_spread_le (hc : 0 ≤ c) {T : ℝ} (hT : 0 ≤ T) (k : ℝ) (x y : ZMod N) :
    √(spread N c k T y) ≤ √(spread N c k T x) + √(gap x y / Fintype.card (Shape N)) := by
  have hM : (0 : ℝ) ≤ Fintype.card (Shape N) := Nat.cast_nonneg _
  refine sqrt_le_add_of_forall (spread_nonneg hc hT k x)
    (div_nonneg (sum_nonneg fun s _ ↦ sq_nonneg _) hM) fun a ha ↦ ?_
  have t1 := tame_loops c x (mild_sq k)
  have t2 := tame_loops c y (mild_sq k)
  have t3 := tame_gap c x y
  have k1 : ∀ s : Shape N, (ringRule N c).semi T (fun h ↦ ((h y : ℝ) - k) ^ 2) s.1 ≤
      (1 + a) * (ringRule N c).semi T (fun h ↦ ((h x : ℝ) - k) ^ 2) s.1 +
        (1 + 1 / a) * (ringRule N c).semi T (fun h ↦ ((h y : ℝ) - (h x : ℝ)) ^ 2) s.1 := by
    intro s
    rw [← semi_mul_left, ← semi_mul_left, ← semi_add_fun (tame_mul_left t1 _) (tame_mul_left t3 _)]
    refine semi_le_semi (ringRule_nonneg hc) hT t2
      (tame_add (tame_mul_left t1 _) (tame_mul_left t3 _)) (fun h ↦ ?_) s.1
    have a0 := ha.ne'
    have e : (1 + a) * ((h x : ℝ) - k) ^ 2 + (1 + 1 / a) * ((h y : ℝ) - (h x : ℝ)) ^ 2 -
        ((h y : ℝ) - k) ^ 2 = (a * ((h x : ℝ) - k) - ((h y : ℝ) - (h x : ℝ))) ^ 2 / a := by
      field_simp
      ring
    have e1 : 0 ≤ (a * ((h x : ℝ) - k) - ((h y : ℝ) - (h x : ℝ))) ^ 2 / a := by positivity
    linarith
  have k2 := sum_le_sum fun s (_ : s ∈ (univ : Finset (Shape N))) ↦ k1 s
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_semi_shape c t3 (fun h _ k ↦ by
    change (((1 * h y + k : ℤ) : ℝ) - ((1 * h x + k : ℤ) : ℝ)) ^ 2 = ((h y : ℝ) - (h x : ℝ)) ^ 2
    push_cast
    ring) T] at k2
  unfold spread gap
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right k2 hM

/-- See `RingPoint`. -/
theorem ringPoint : RingPoint := by
  intro N _ hN c T hc hT k x R hR hRN
  obtain ⟨h1, h2⟩ := ringSpread N hN hc hT k
  refine ⟨Real.sqrt_le_sqrt (h1 x), ?_⟩
  have R0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  -- a site close to `x` with a small difference
  obtain ⟨r, hr, k1⟩ : ∃ r ∈ range R,
      spread N c k T (x + (r : ZMod N)) - spread N 0 k T (x + (r : ZMod N)) ≤ 4 * c * T / R := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 hR.ne') ?_
    have e : (R : ℝ) * (4 * c * T / R) = 4 * c * T := by
      have R1 := R0.ne'
      field_simp
    rw [sum_const, card_range, nsmul_eq_mul, e]
    refine le_trans ?_ h2
    have k2 : Set.InjOn (fun r : ℕ ↦ x + (r : ZMod N)) (range R) := by
      intro a ha b hb e
      have a1 := mem_range.1 (mem_coe.1 ha)
      have b1 := mem_range.1 (mem_coe.1 hb)
      have e' : x + (a : ZMod N) = x + b := e
      exact natCast_inj_of_lt (by omega) (by omega) (add_left_cancel e')
    have k3 := sum_image (s := range R) (g := fun r : ℕ ↦ x + (r : ZMod N))
      (f := fun x ↦ spread N c k T x - spread N 0 k T x) k2
    refine le_trans (le_of_eq k3.symm) ?_
    exact sum_le_univ_sum_of_nonneg fun y ↦ sub_nonneg.2 (h1 y)
  have r1 : r ≤ R := (mem_range.1 hr).le
  -- the distance to this site
  have k2 : √(gap x (x + (r : ZMod N)) / Fintype.card (Shape N)) ≤ √R := by
    refine Real.sqrt_le_sqrt (div_le_of_le_mul₀ (Nat.cast_nonneg _) R0.le ?_)
    refine (sum_gap_le x r (r1.trans hRN)).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 r1) (Nat.cast_nonneg _)
  have k3 := sqrt_spread_le hc hT k (x + (r : ZMod N)) x
  have k4 := sqrt_spread_le le_rfl hT k x (x + (r : ZMod N))
  rw [gap_comm] at k3
  have k5 : √(spread N c k T (x + (r : ZMod N))) ≤
      √(spread N 0 k T (x + (r : ZMod N))) + √(4 * c * T / R) := by
    have p1 := spread_nonneg (N := N) le_rfl hT k (x + (r : ZMod N))
    have p2 : 0 ≤ 4 * c * T / R := by positivity
    refine sqrt_le_add_of_forall p1 p2 fun a ha ↦ ?_
    have p3 := mul_nonneg ha.le p1
    have p4 := mul_nonneg (one_div_nonneg.2 ha.le) p2
    linarith
  linarith

end FiniteRangeExclusion.Growth.Exact
