/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Numbers.Time

/-!
# Exponential moments of distances, from an even start

The starts are the whole rows `q ↦ (c * q + l) / N` with `l < N`, division with remainder
(`start`).  They have the density `c / N`, and `expo` is the mean over them, and over the rings up
to the time `T`, of `exp (s * (h (a + k) - h a))`.  Here `s ≥ 0`.

* `sum_along_start_le`: the integral along the shift at the start, summed over `l`.  All steps of a
  start are the same up to one, so on its shift the distances are at most one more than at the
  start.  The translate of a start is another start, with a larger `l`, and so the raises add up to
  `c + N`.
* `expo_step`: with the inequality in time, applied to the exponential function: the mean for the
  distance `k + 1` at the place `a + 1` is bounded by the mean for the distance `k` there and by a
  small multiple of the mean for the distance `k + 1` at the place `a`.
* `expo_le`: by induction over `k`, and for each `k` over the place from the left end of the places
  with clocks, the mean is at most the `k`-th power of one number, plus an error that gets small far
  from the left end, uniformly for all times up to `T`.  That all places are alike is not needed.
-/

@[expose] public section

set_option autoImplicit false

open Finset (Ico range)

namespace KExclusionFlux.KExclusion.Numbers

open Growth Growth.Rings

/-! ### The starts -/

theorem ediv_spec {a N : ℤ} (hN : 0 < N) : a / N * N ≤ a ∧ a < (a / N + 1) * N :=
  ⟨(Int.le_ediv_iff_mul_le hN).1 le_rfl, not_le.1 fun h ↦
    lt_irrefl _ (Int.add_one_le_iff.1 ((Int.le_ediv_iff_mul_le hN).2 h))⟩

theorem ediv_unique {a N x : ℤ} (hN : 0 < N) (h₁ : x * N ≤ a) (h₂ : a < (x + 1) * N) :
    a / N = x :=
  le_antisymm (not_lt.1 fun h ↦
    not_lt.2 ((Int.le_ediv_iff_mul_le hN).1 (Int.add_one_le_iff.2 h)) h₂)
    ((Int.le_ediv_iff_mul_le hN).2 h₁)

/-- The whole row with the density `c / N`, raised by `l / N` before rounding down. -/
def start (c N l : ℕ) (q : ℤ) : ℤ :=
  ((c : ℤ) * q + (l : ℤ)) / (N : ℤ)

section Starts

variable {c N : ℕ}

theorem start_spec (hN : 0 < N) (l : ℕ) (q : ℤ) : start c N l q * N ≤ (c : ℤ) * q + l ∧
    (c : ℤ) * q + l < (start c N l q + 1) * N :=
  ediv_spec (Nat.cast_pos.2 hN)

theorem start_shift (l : ℕ) (q : ℤ) : start c N (l + c) q = start c N l (q + 1) := by
  have h₁ : (c : ℤ) * q + ((l + c : ℕ) : ℤ) = (c : ℤ) * (q + 1) + (l : ℤ) := by
    push_cast
    ring
  unfold start
  rw [h₁]

theorem start_period (hN : 0 < N) (l : ℕ) (q : ℤ) :
    start c N (l + N) q = start c N l q + 1 := by
  obtain ⟨h₁, h₂⟩ := start_spec (c := c) hN l q
  refine ediv_unique (Nat.cast_pos.2 hN) ?_ ?_
  · push_cast
    linarith
  · push_cast
    linarith

theorem start_mono (hN : 0 < N) {l l' : ℕ} (hl : l ≤ l') (q : ℤ) :
    start c N l q ≤ start c N l' q := by
  refine (Int.le_ediv_iff_mul_le (Nat.cast_pos.2 hN)).2 ?_
  have h₁ := (start_spec (c := c) hN l q).1
  have h₂ : (l : ℤ) ≤ l' := by exact_mod_cast hl
  linarith

/-- All steps of a start are `c / N`, rounded down, or one more. -/
theorem start_step (hN : 0 < N) (l : ℕ) (q : ℤ) :
    start c N l q + (c : ℤ) / N ≤ start c N l (q + 1) ∧
      start c N l (q + 1) ≤ start c N l q + (c : ℤ) / N + 1 := by
  have hN' : (0 : ℤ) < N := Nat.cast_pos.2 hN
  obtain ⟨h₁, h₂⟩ := start_spec (c := c) hN l q
  have h₃ := (start_spec (c := c) hN l (q + 1)).1
  obtain ⟨h₅, h₆⟩ := ediv_spec (a := (c : ℤ)) hN'
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (c : ℤ) / N := ⟨_, rfl⟩
  rw [← hd] at h₅ h₆ ⊢
  constructor
  · refine (Int.le_ediv_iff_mul_le hN').2 ?_
    linarith
  · by_contra hcon
    have h₇ : start c N l q + d + 2 ≤ start c N l (q + 1) := by
      have := not_le.1 hcon
      omega
    have h₈ := mul_le_mul_of_nonneg_right h₇ hN'.le
    linarith

/-- The starts are rows, if their density is at most `K`. -/
theorem start_isRow {K : ℕ} (hN : 0 < N) (hc : c ≤ K * N) (l : ℕ) : IsRow K (start c N l) := by
  have hN' : (0 : ℤ) < N := Nat.cast_pos.2 hN
  have hc' : (c : ℤ) ≤ K * N := by exact_mod_cast hc
  have hc₀ : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  refine ⟨monotone_int_of_le_succ fun q ↦ ?_, fun q ↦ ?_⟩
  · have h₁ := (start_spec (c := c) hN l q).1
    refine (Int.le_ediv_iff_mul_le hN').2 ?_
    linarith
  · have h₂ := (start_spec (c := c) hN l q).2
    have h₃ := (start_spec (c := c) hN l (q + 1)).1
    by_contra hcon
    have h₇ : start c N l q + K + 1 ≤ start c N l (q + 1) :=
      Int.add_one_le_iff.2 (not_le.1 hcon)
    have h₈ := mul_le_mul_of_nonneg_right h₇ hN'.le
    linarith

/-- The start `l` as a state. -/
def startRow {K : ℕ} (hN : 0 < N) (hc : c ≤ K * N) (l : ℕ) : {h : ℤ → ℤ // IsRow K h} :=
  ⟨start c N l, start_isRow hN hc l⟩

end Starts

/-! ### The integral at the start, summed over the starts -/

/-- Raises over whole periods add up. -/
theorem sum_range_shift {f : ℕ → ℤ} {N : ℕ} (hf : ∀ l, f (l + N) = f l + 1) (d : ℕ) :
    ∑ l ∈ range N, (f (l + d) - f l) = d := by
  induction d with
  | zero =>
    rw [Nat.cast_zero]
    exact Finset.sum_eq_zero fun l _ ↦ sub_self (f l)
  | succ d ih =>
    have h₁ : ∑ l ∈ range N, (f (l + 1 + d) - f (l + d)) = f (N + d) - f (0 + d) :=
      Finset.sum_range_sub (fun l ↦ f (l + d)) N
    have h₂ : ∑ l ∈ range N, (f (l + (d + 1)) - f l) =
        ∑ l ∈ range N, (f (l + 1 + d) - f (l + d)) + ∑ l ∈ range N, (f (l + d) - f l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show l + (d + 1) = l + 1 + d by omega]
      ring
    have h₃ : f (N + d) = f (0 + d) + 1 := by
      rw [add_comm N d, hf, zero_add]
    rw [h₂, h₁, ih, h₃, Nat.cast_succ]
    ring

/-- **The integral along the shift, summed over the starts.** -/
theorem sum_along_start_le (G : Rule) (L : List ℤ) {c N : ℕ} (hN : 0 < N) {ψ : ℤ → ℝ}
    (hψ : Monotone ψ) (h₀ : ∀ x, 0 ≤ ψ x) {i j m n : ℤ} (hij : i ≤ j) (hmn : m ≤ n) :
    ∑ l ∈ range N, along G L ψ i j m n (start c N l) ≤ ((c : ℝ) / N + 1) *
      ∑ l ∈ range N,
        ψ (G.rings L (start c N l) j - G.rings L (start c N l) i + 3) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℤ → ℤ, Q = fun l ↦ G.rings L (start c N l) := ⟨_, rfl⟩
  have q₀ : ∀ l, G.rings L (start c N l) = Q l := fun l ↦ (congrFun hQ l).symm
  have q₁ : ∀ {l l' : ℕ} (p : ℤ), l ≤ l' → Q l p ≤ Q l' p := fun p hl ↦ by
    rw [hQ]
    exact G.rings_mono L (start_mono hN hl) p
  have q₂ : ∀ (l : ℕ) (p : ℤ), Q (l + N) p = Q l p + 1 := fun l p ↦ by
    have e₁ : start c N (l + N) = fun q ↦ start c N l q + 1 := funext (start_period hN l)
    rw [hQ]
    exact (congrFun (congrArg (G.rings L) e₁) p).trans
      (congrFun (G.rings_add_const L 1 (start c N l)) p)
  have q₃ : ∀ (l : ℕ) (p : ℤ), G.rings L (fun q ↦ start c N l (q + 1) + 1) p =
      Q (l + (c + N)) p := fun l p ↦ by
    have e₁ : start c N (l + (c + N)) = fun q ↦ start c N l (q + 1) + 1 := funext fun q ↦ by
      rw [← add_assoc, start_period hN, start_shift]
    rw [hQ]
    exact (congrFun (congrArg (G.rings L) e₁) p).symm
  -- the distances for different starts differ by at most one
  have x₁ : ∀ l ∈ range N, Q l j - Q l i ≤ Q 0 j - Q 0 i + 1 ∧
      Q 0 j - Q 0 i ≤ Q l j - Q l i + 1 := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    have a₁ : Q 0 j ≤ Q l j := q₁ j (Nat.zero_le l)
    have a₂ : Q 0 i ≤ Q l i := q₁ i (Nat.zero_le l)
    have a₃ : Q l j ≤ Q (0 + N) j := q₁ j (by omega)
    have a₄ : Q l i ≤ Q (0 + N) i := q₁ i (by omega)
    rw [q₂] at a₃ a₄
    omega
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ψ (Q 0 j - Q 0 i + 2) := ⟨_, rfl⟩
  have hP₀ : 0 ≤ P := by
    rw [hP]
    exact h₀ _
  have y₁ : ∀ l ∈ range N, along G L ψ i j m n (start c N l) ≤
      P * ((Q (l + (c + N)) j - Q l j : ℤ) : ℝ) := by
    intro l hl
    have d₀ : (0 : ℤ) ≤ (c : ℤ) / N :=
      Int.ediv_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg N)
    have hm : Monotone (start c N l) := monotone_int_of_le_succ fun q ↦
      (le_add_of_nonneg_right d₀).trans (start_step (c := c) hN l q).1
    have b : ∀ r x, start c N l r ≤ x → x ≤ start c N l (r + 1) →
        ψ (G.rings L (shift (start c N l) r x) j - G.rings L (shift (start c N l) r x) i) ≤ P := by
      intro r x hx hx'
      have b₁ := rings_shift_sub_le G L (fun q ↦ (start_step (c := c) hN l q).1)
        (fun q ↦ (start_step (c := c) hN l q).2) hx hx' hij
      have b₂ := (x₁ l hl).1
      rw [q₀] at b₁
      rw [hP]
      exact hψ (by linarith)
    have b₃ := along_le_translate (ψ := ψ) G L hmn hm hP₀ b
    rwa [q₃, q₀] at b₃
  have z₁ : ∑ l ∈ range N, ((Q (l + (c + N)) j - Q l j : ℤ) : ℝ) = (c : ℝ) + N := by
    have z₀ : ∑ l ∈ range N, (Q (l + (c + N)) j - Q l j) = ((c + N : ℕ) : ℤ) :=
      sum_range_shift (f := fun l ↦ Q l j) (fun l ↦ q₂ l j) (c + N)
    rw [← Int.cast_sum, z₀, Int.cast_natCast, Nat.cast_add]
  have w₁ : (N : ℝ) * P ≤ ∑ l ∈ range N, ψ (Q l j - Q l i + 3) := by
    have w₂ : ∑ _l ∈ range N, P ≤ ∑ l ∈ range N, ψ (Q l j - Q l i + 3) :=
      Finset.sum_le_sum fun l hl ↦ by
        have := (x₁ l hl).2
        rw [hP]
        exact hψ (by linarith)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at w₂
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  calc ∑ l ∈ range N, along G L ψ i j m n (start c N l)
      ≤ ∑ l ∈ range N, P * ((Q (l + (c + N)) j - Q l j : ℤ) : ℝ) := Finset.sum_le_sum y₁
    _ = P * ((c : ℝ) + N) := by rw [← Finset.mul_sum, z₁]
    _ = ((c : ℝ) / N + 1) * (N * P) := by
        have h₁ : (c : ℝ) / N * N = c := div_mul_cancel₀ _ hN'
        linear_combination (-P) * h₁
    _ ≤ ((c : ℝ) / N + 1) * ∑ l ∈ range N, ψ (Q l j - Q l i + 3) :=
        mul_le_mul_of_nonneg_left w₁ (by positivity)
    _ = ((c : ℝ) / N + 1) * ∑ l ∈ range N,
          ψ (G.rings L (start c N l) j - G.rings L (start c N l) i + 3) := by simp only [q₀]

/-! ### The exponential function as a weight -/

theorem IsRow.sub_mem {K : ℕ} {h : ℤ → ℤ} (hh : IsRow K h) (a : ℤ) (k : ℕ) :
    0 ≤ h (a + k) - h a ∧ h (a + k) - h a ≤ K * k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero, sub_self, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have e : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by
      push_cast
      ring
    have h₁ : h (a + k) ≤ h (a + k + 1) := hh.up (show a + (k : ℤ) ≤ a + k + 1 by omega)
    have h₂ := hh.room (a + k)
    rw [e]
    push_cast
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

theorem exp_dist_le {K : ℕ} {h : ℤ → ℤ} (hh : IsRow K h) {s : ℝ} (hs : 0 ≤ s) (a : ℤ) (k : ℕ) :
    Real.exp (s * ((h (a + k) - h a : ℤ) : ℝ)) ≤ Real.exp (s * (K * k)) := by
  have h₁ : ((h (a + k) - h a : ℤ) : ℝ) ≤ (K : ℝ) * k := by exact_mod_cast (hh.sub_mem a k).2
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h₁ hs)

/-- The means of these exponentials converge, for every rule on rows. -/
theorem tame_exp_dist {K : ℕ} {I : Type*} (R : Rings {h : ℤ → ℤ // IsRow K h} I) {s : ℝ}
    (hs : 0 ≤ s) (a : ℤ) (k : ℕ) :
    R.Tame fun g ↦ Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ)) :=
  tame_of_bounded fun g ↦ by
    rw [Real.abs_exp]
    exact exp_dist_le g.2 hs a k

theorem sum_Ico_sub (F : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ x ∈ Ico a b, (F (x + 1) - F x) = F b - F a := by
  induction b, h using Int.leInduction with
  | base => rw [sum_Ico_self, sub_self]
  | succ b hb ih =>
    rw [sum_Ico_succ _ hb, ih]
    ring

/-- The weight: the difference of the exponential function, constant beyond `A`. -/
noncomputable def expWeight (s : ℝ) (A x : ℤ) : ℝ :=
  (Real.exp s - 1) * Real.exp (s * ((min x A : ℤ) : ℝ))

section Weight

variable {s : ℝ}

theorem exp_sub_one_nonneg (hs : 0 ≤ s) : 0 ≤ Real.exp s - 1 :=
  sub_nonneg.2 (Real.one_le_exp hs)

theorem expWeight_nonneg (hs : 0 ≤ s) (A x : ℤ) : 0 ≤ expWeight s A x :=
  mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le

theorem expWeight_mono (hs : 0 ≤ s) (A : ℤ) : Monotone (expWeight s A) := fun x y hxy ↦ by
  have h₁ : ((min x A : ℤ) : ℝ) ≤ ((min y A : ℤ) : ℝ) :=
    Int.cast_le.2 (min_le_min hxy le_rfl)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h₁ hs))
    (exp_sub_one_nonneg hs)

theorem expWeight_le (hs : 0 ≤ s) (A x : ℤ) :
    expWeight s A x ≤ (Real.exp s - 1) * Real.exp (s * (A : ℝ)) := by
  have h₁ : ((min x A : ℤ) : ℝ) ≤ (A : ℝ) := Int.cast_le.2 (min_le_right x A)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h₁ hs))
    (exp_sub_one_nonneg hs)

theorem expWeight_add_le (hs : 0 ≤ s) (A x : ℤ) : expWeight s A (x + 3) ≤
    (Real.exp s - 1) * Real.exp (3 * s) * Real.exp (s * (x : ℝ)) := by
  have h₂ : ((x + 3 : ℤ) : ℝ) = (x : ℝ) + 3 := by norm_num
  have h₁ : ((min (x + 3) A : ℤ) : ℝ) ≤ (x : ℝ) + 3 :=
    (Int.cast_le.2 (min_le_left (x + 3) A)).trans_eq h₂
  have h₃ : Real.exp (s * ((min (x + 3) A : ℤ) : ℝ)) ≤
      Real.exp (3 * s) * Real.exp (s * (x : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left h₁ hs).trans (le_of_eq ?_))
    ring
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (exp_sub_one_nonneg hs)

/-- **At the end only one stage counts, and there the sum telescopes.** -/
theorem along_expWeight (G : Rule) {i j m n : ℤ} (hij : i < j) (hmj : m ≤ j) (hjn : j < n)
    {h : ℤ → ℤ} (hh : Monotone h) {A : ℤ} (hA : h (j + 1) - h (i + 1) ≤ A) (s : ℝ) :
    along G [] (expWeight s A) i j m n h = Real.exp (s * ((h (j + 1) - h (i + 1) : ℤ) : ℝ)) -
      Real.exp (-s) * Real.exp (s * ((h j - h (i + 1) : ℤ) : ℝ)) := by
  have h₁ : h j ≤ h (j + 1) := hh (show j ≤ j + 1 by omega)
  have h₂ : ∑ x ∈ Ico (h j) (h (j + 1) + 1), expWeight s A (x - (h (i + 1) + 1)) =
      ∑ x ∈ Ico (h j) (h (j + 1) + 1),
        (Real.exp (s * ((x + 1 : ℤ) - (h (i + 1) : ℝ) - 1)) -
          Real.exp (s * ((x : ℝ) - h (i + 1) - 1))) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := (Finset.mem_Ico.1 hx).2
    rw [expWeight, min_eq_left (show x - (h (i + 1) + 1) ≤ A by omega), sub_mul, one_mul,
      ← Real.exp_add]
    exact congrArg₂ (fun u v : ℝ ↦ u - v) (congrArg Real.exp (by push_cast; ring))
      (congrArg Real.exp (by push_cast; ring))
  refine ((along_nil G hij hmj hjn).trans (h₂.trans
    (sum_Ico_sub (fun x ↦ Real.exp (s * ((x : ℝ) - h (i + 1) - 1)))
      (show h j ≤ h (j + 1) + 1 by omega)))).trans ?_
  rw [← Real.exp_add]
  exact congrArg₂ (fun u v : ℝ ↦ u - v) (congrArg Real.exp (by push_cast; ring))
    (congrArg Real.exp (by push_cast; ring))

end Weight

/-! ### The recursion -/

/-- The mean over the starts and over the rings up to the time `T` of the exponential function of
`s` times the distance from `a` to `a + k`. -/
noncomputable def expo {K c N : ℕ} (hN : 0 < N) (hc : c ≤ K * N) (S : Finset ℤ) (T s : ℝ) (k : ℕ)
    (a : ℤ) : ℝ :=
  (∑ l ∈ range N, (row K S).semi T
    (fun g ↦ Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ))) (startRow hN hc l)) / N

section Recursion

variable {K c N : ℕ} {S : Finset ℤ} {m n a : ℤ} {T s : ℝ}

/-- A bound from the largest possible distance. -/
theorem expo_le_exp (hN : 0 < N) (hc : c ≤ K * N) (S : Finset ℤ) (hT : 0 ≤ T) (hs : 0 ≤ s) (k : ℕ)
    (a : ℤ) : expo hN hc S T s k a ≤ Real.exp (s * (K * k)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [expo, div_le_iff₀ hN']
  have h₀ : ∀ g : {h : ℤ → ℤ // IsRow K h},
      0 ≤ Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ)) ∧
        Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ)) ≤ Real.exp (s * (K * k)) := fun g ↦
    ⟨(Real.exp_pos _).le, exp_dist_le g.2 hs a k⟩
  have h₁ : ∀ l ∈ range N, (row K S).semi T
      (fun g ↦ Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ))) (startRow hN hc l) ≤
        Real.exp (s * (K * k)) := fun l _ ↦
    (semi_mem (row_nonneg K S) hT h₀ (startRow hN hc l)).2
  have h₂ := Finset.sum_le_sum h₁
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₂
  exact h₂.trans_eq (mul_comm _ _)

theorem expo_zero (hN : 0 < N) (hc : c ≤ K * N) (S : Finset ℤ) (T s : ℝ) (a : ℤ) :
    expo hN hc S T s 0 a = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h₁ : ∀ l ∈ range N, (row K S).semi T
      (fun g ↦ Real.exp (s * ((g.1 (a + (0 : ℕ)) - g.1 a : ℤ) : ℝ))) (startRow hN hc l) = 1 := by
    intro l _
    have e : (fun g : {h : ℤ → ℤ // IsRow K h} ↦
        Real.exp (s * ((g.1 (a + (0 : ℕ)) - g.1 a : ℤ) : ℝ))) = fun _ ↦ 1 := funext fun g ↦ by
      rw [Nat.cast_zero, add_zero, sub_self, Int.cast_zero, mul_zero, Real.exp_zero]
    rw [e, semi_const]
  rw [expo, Finset.sum_congr rfl h₁, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    div_self hN']

/-- **The recursion.** -/
theorem expo_step (hN : 0 < N) (hc : c ≤ K * N) (hS : S = Ico (m + 1) n) (hT : 0 ≤ T) (hs : 0 ≤ s)
    {k : ℕ} (hma : m < a) (han : a + 1 + ((k + 1 : ℕ) : ℤ) ≤ n) :
    expo hN hc S T s (k + 1) (a + 1) ≤ Real.exp (-s) * expo hN hc S T s k (a + 1) +
      ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) * expo hN hc S T s (k + 1) a +
        (Real.exp s - 1) * Real.exp (s * (K * ((k + 1 : ℕ) : ℝ))) * (K + 1) * T ^ 2 /
          ((a - m : ℤ) : ℝ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = a + ((k + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  have haj : a < j := by omega
  have hmn : m < n := by omega
  have hmj : m ≤ j := by omega
  have hjn : j < n := by omega
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = K * ((k + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hA' : (A : ℝ) = K * ((k + 1 : ℕ) : ℝ) := by
    rw [hA, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (Real.exp s - 1) * Real.exp (s * (A : ℝ)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = B * (K + 1) / ((a - m : ℤ) : ℝ) * T * T := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (Real.exp s - 1) * Real.exp (3 * s) := ⟨_, rfl⟩
  -- the three functions of the row at the end
  obtain ⟨f₁, hf₁⟩ : ∃ f : {h : ℤ → ℤ // IsRow K h} → ℝ,
      f = fun g ↦ Real.exp (s * ((g.1 (j + 1) - g.1 (a + 1) : ℤ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : {h : ℤ → ℤ // IsRow K h} → ℝ,
      f = fun g ↦ Real.exp (s * ((g.1 j - g.1 (a + 1) : ℤ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨f₃, hf₃⟩ : ∃ f : {h : ℤ → ℤ // IsRow K h} → ℝ,
      f = fun g ↦ Real.exp (s * ((g.1 j - g.1 a : ℤ) : ℝ)) := ⟨_, rfl⟩
  have e₁ : a + 1 + ((k + 1 : ℕ) : ℤ) = j + 1 := by omega
  have e₂ : a + 1 + (k : ℤ) = j := by omega
  have p₁ : ∀ g, f₁ g = Real.exp (s * ((g.1 (j + 1) - g.1 (a + 1) : ℤ) : ℝ)) := congrFun hf₁
  have p₂ : ∀ g, f₂ g = Real.exp (s * ((g.1 j - g.1 (a + 1) : ℤ) : ℝ)) := congrFun hf₂
  have p₃ : ∀ g, f₃ g = Real.exp (s * ((g.1 j - g.1 a : ℤ) : ℝ)) := congrFun hf₃
  have t₁ : (row K S).Tame f₁ := by
    have := tame_exp_dist (row K S) hs (a + 1) (k + 1)
    rw [e₁] at this
    rwa [hf₁]
  have t₂ : (row K S).Tame f₂ := by
    have := tame_exp_dist (row K S) hs (a + 1) k
    rw [e₂] at this
    rwa [hf₂]
  have x₁ : expo hN hc S T s (k + 1) (a + 1) =
      (∑ l ∈ range N, (row K S).semi T f₁ (startRow hN hc l)) / N := by
    rw [expo, e₁, hf₁]
  have x₂ : expo hN hc S T s k (a + 1) =
      (∑ l ∈ range N, (row K S).semi T f₂ (startRow hN hc l)) / N := by
    rw [expo, e₂, hf₂]
  have x₃ : expo hN hc S T s (k + 1) a =
      (∑ l ∈ range N, (row K S).semi T f₃ (startRow hN hc l)) / N := by
    rw [expo, ← hj, hf₃]
  -- the inequality in time, for every start
  have h₁ : ∀ l ∈ range N, (row K S).semi T f₁ (startRow hN hc l) -
      Real.exp (-s) * (row K S).semi T f₂ (startRow hN hc l) ≤
        (row K S).listMean T (fun L ↦ along (Rule.exclusion K) (L.map Subtype.val)
          (expWeight s A) a j m n (start c N l)) + E := by
    intro l _
    have h₂ := semi_along_le K (expWeight_mono hs A) (expWeight_nonneg hs A) (expWeight_le hs A)
      hma haj hmn hS hT (startRow hN hc l)
    have h₃ : (fun g : {h : ℤ → ℤ // IsRow K h} ↦
        along (Rule.exclusion K) [] (expWeight s A) a j m n g.1) =
          fun g ↦ f₁ g + -Real.exp (-s) * f₂ g := funext fun g ↦ by
      have h₄ : g.1 (j + 1) - g.1 (a + 1) ≤ A := by
        have h₅ := (g.2.sub_mem (a + 1) (k + 1)).2
        rwa [e₁, ← hA] at h₅
      rw [along_expWeight (Rule.exclusion K) haj hmj hjn g.2.up h₄ s, p₁, p₂]
      ring
    rw [h₃, Variance.semi_add_fun t₁ (Variance.tame_mul_left t₂ _), Variance.semi_mul_left,
      ← hB, ← hE] at h₂
    have h₄ : ((startRow hN hc l : {h : ℤ → ℤ // IsRow K h}) : ℤ → ℤ) = start c N l := rfl
    rw [h₄] at h₂
    linarith
  -- the mean at the start, summed over the starts
  have h₂ : ∑ l ∈ range N, (row K S).listMean T (fun L ↦ along (Rule.exclusion K)
      (L.map Subtype.val) (expWeight s A) a j m n (start c N l)) ≤
        ((c : ℝ) / N + 1) * κ * ∑ l ∈ range N, (row K S).semi T f₃ (startRow hN hc l) := by
    have h₃ : ∀ l, (row K S).semi T f₃ (startRow hN hc l) = (row K S).listMean T fun L ↦
        Real.exp (s * (((Rule.exclusion K).rings (L.map Subtype.val) (start c N l) j -
          (Rule.exclusion K).rings (L.map Subtype.val) (start c N l) a : ℤ) : ℝ)) := fun l ↦
      tsum_congr fun L ↦ congrArg (fun x ↦ (row K S).weight T L * x) ((p₃ _).trans
        (congrArg (fun h : ℤ → ℤ ↦ Real.exp (s * ((h j - h a : ℤ) : ℝ)))
          (coe_run_row K S L (startRow hN hc l))))
    have h₄ : ∀ l, (row K S).record.Tame fun L ↦ along (Rule.exclusion K) (L.map Subtype.val)
        (expWeight s A) a j m n (start c N l) := fun l ↦ tame_of_bounded
          (M := (Real.exp s - 1) * Real.exp (s * (A : ℝ)) * (K + 1)) fun L ↦ by
      rw [abs_of_nonneg (along_nonneg _ _ (expWeight_nonneg hs A))]
      exact along_le_const _ _ hmn.le (start_isRow hN hc l)
        (mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le) (expWeight_le hs A)
    have h₅ : ∀ l, (row K S).record.Tame fun L ↦
        Real.exp (s * (((Rule.exclusion K).rings (L.map Subtype.val) (start c N l) j -
          (Rule.exclusion K).rings (L.map Subtype.val) (start c N l) a : ℤ) : ℝ)) := fun l ↦
      tame_of_bounded (M := Real.exp (s * (K * ((k + 1 : ℕ) : ℝ)))) fun L ↦ by
        have h₆ := exp_dist_le ((row K S).run (startRow hN hc l) L).2 hs a (k + 1)
        rw [coe_run_row, ← hj] at h₆
        rw [Real.abs_exp]
        exact h₆
    simp only [h₃]
    refine sum_listMean_le (row_nonneg K S) hT (range N) h₄ h₅ fun L ↦ ?_
    refine (sum_along_start_le (Rule.exclusion K) (L.map Subtype.val) hN (expWeight_mono hs A)
      (expWeight_nonneg hs A) haj.le hmn.le).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum, hκ]
    exact Finset.sum_le_sum fun l _ ↦ expWeight_add_le hs A _
  have h₃ := Finset.sum_le_sum h₁
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h₃
  have h₄ : (Real.exp s - 1) * Real.exp (s * (K * ((k + 1 : ℕ) : ℝ))) * (K + 1) * T ^ 2 /
      ((a - m : ℤ) : ℝ) = E := by
    rw [hE, hB, hA']
    ring
  rw [h₄, x₁, x₂, x₃, ← hκ]
  have hν : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'.ne'
  have h₅ : ∑ l ∈ range N, (row K S).semi T f₁ (startRow hN hc l) ≤
      Real.exp (-s) * ∑ l ∈ range N, (row K S).semi T f₂ (startRow hN hc l) +
        ((c : ℝ) / N + 1) * κ * ∑ l ∈ range N, (row K S).semi T f₃ (startRow hN hc l) +
          N * E := by
    linarith
  refine (div_le_div_of_nonneg_right h₅ hN'.le).trans (le_of_eq ?_)
  linear_combination E * hν

/-- **Exponential moments of distances.**  For a small exponent `s ≥ 0` the mean for the distance
`k` is at most the `k`-th power of one number, plus an error that gets small far from the left end
of the places with clocks.  The error is the same for all times up to `T`. -/
theorem expo_le (T : ℝ) (hs : 0 ≤ s)
    (hsK : ((K : ℝ) + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) ≤ 1 / 4) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 ≤ t → t ≤ T → ∀ {c N : ℕ} (hN : 0 < N) (hc : c ≤ K * N)
      {S : Finset ℤ} {m n a : ℤ},
      S = Ico (m + 1) n → m < a → a + (k : ℤ) ≤ n → expo hN hc S t s k a ≤
        (Real.exp (-s) / (1 - ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)))) ^ k +
          C / ((a - m : ℤ) : ℝ) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intros
    rw [expo_zero, pow_zero, zero_div, add_zero]
  | succ k ih =>
    obtain ⟨C, hC, h₁⟩ := ih
    obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (Real.exp s - 1) *
      Real.exp (s * (K * ((k + 1 : ℕ) : ℝ))) * (K + 1) * T ^ 2 := ⟨_, rfl⟩
    have hC₁' : 0 ≤ C₁ := by
      rw [hC₁]
      exact mul_nonneg (mul_nonneg (mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le)
        (by positivity)) (sq_nonneg T)
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (s * (K * ((k + 1 : ℕ) : ℝ))) := ⟨_, rfl⟩
    have hX₀ : 0 < X := by
      rw [hX]
      exact Real.exp_pos _
    obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = X + 2 * C + 4 * C₁ := ⟨_, rfl⟩
    have hC'₀ : 0 ≤ C' := by
      rw [hC']
      linarith
    refine ⟨C', hC'₀, ?_⟩
    intro t ht htT c N hN hc S m n a hS hma han
    have htC : (Real.exp s - 1) * Real.exp (s * (K * ((k + 1 : ℕ) : ℝ))) * (K + 1) * t ^ 2 ≤
        C₁ := by
      rw [hC₁]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htT 2)
        (mul_nonneg (mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le) (by positivity))
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) :=
      ⟨_, rfl⟩
    have hκ : 0 ≤ (Real.exp s - 1) * Real.exp (3 * s) :=
      mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le
    have hθ₀ : 0 ≤ θ := by
      rw [hθ]
      exact mul_nonneg (by positivity) hκ
    have hθ₁ : θ ≤ 1 / 4 := by
      rw [hθ]
      refine (mul_le_mul_of_nonneg_right ?_ hκ).trans hsK
      have h₂ : (c : ℝ) / N ≤ K := by
        rw [div_le_iff₀ hN']
        exact_mod_cast hc
      linarith
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Real.exp (-s) / (1 - θ) := ⟨_, rfl⟩
    have hβ₀ : 0 ≤ β := by
      rw [hβ]
      exact div_nonneg (Real.exp_pos _).le (by linarith)
    have hβ₁ : β * (1 - θ) = Real.exp (-s) := by
      rw [hβ]
      exact div_mul_cancel₀ _ (show (0 : ℝ) < 1 - θ by linarith).ne'
    have hβ₂ : Real.exp (-s) * β ^ k + θ * β ^ (k + 1) = β ^ (k + 1) := by
      rw [pow_succ]
      linear_combination (-(β ^ k)) * hβ₁
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [← hθ, ← hβ]
    -- from the left end to the right
    have key : ∀ b : ℤ, m + 1 ≤ b → b + ((k + 1 : ℕ) : ℤ) ≤ n →
        expo hN hc S t s (k + 1) b ≤ β ^ (k + 1) + C' / ((b - m : ℤ) : ℝ) := by
      intro b hb
      induction b, hb using Int.leInduction with
      | base =>
        intro _
        have h₂ := expo_le_exp hN hc S ht hs (k + 1) (m + 1)
        rw [← hX] at h₂
        have h₃ : ((m + 1 - m : ℤ) : ℝ) = 1 := by
          rw [add_sub_cancel_left, Int.cast_one]
        have h₄ := pow_nonneg hβ₀ (k + 1)
        rw [h₃, div_one]
        linarith
      | succ b hb ih₂ =>
        intro hbn
        have h₂ := ih₂ (by omega)
        have hbm : (0 : ℝ) ≤ ((b - m : ℤ) : ℝ) := by
          exact_mod_cast (show (0 : ℤ) ≤ b - m by omega)
        have h₃ := (expo_step hN hc hS ht hs (k := k) (show m < b by omega) hbn).trans
          (add_le_add le_rfl (div_le_div_of_nonneg_right htC hbm))
        have h₄ := h₁ ht htT hN hc hS (show m < b + 1 by omega)
          (show b + 1 + (k : ℤ) ≤ n by omega)
        rw [← hθ] at h₃
        rw [← hθ, ← hβ] at h₄
        obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((b - m : ℤ) : ℝ) := ⟨_, rfl⟩
        have hD₁ : 1 ≤ D := by
          rw [hD]
          exact_mod_cast (show (1 : ℤ) ≤ b - m by omega)
        have hD₂ : ((b + 1 - m : ℤ) : ℝ) = D + 1 := by
          rw [hD]
          push_cast
          ring
        rw [← hD] at h₂ h₃
        rw [hD₂] at h₄ ⊢
        obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (D + 1)⁻¹ := ⟨_, rfl⟩
        obtain ⟨v, hv⟩ : ∃ v : ℝ, v = D⁻¹ := ⟨_, rfl⟩
        have hu₀ : 0 ≤ u := by
          rw [hu]
          exact inv_nonneg.2 (by linarith)
        have hv₀ : 0 ≤ v := by
          rw [hv]
          exact inv_nonneg.2 (by linarith)
        have hD₃ : 0 < D := by linarith
        have hD₄ : 0 < D + 1 := by linarith
        have huv : v ≤ 2 * u := by
          rw [hu, hv, ← div_eq_mul_inv, le_div_iff₀ hD₄, mul_add, mul_one,
            inv_mul_cancel₀ hD₃.ne']
          have h₅ : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD₁
          linarith
        rw [div_eq_mul_inv, ← hv] at h₂ h₃
        rw [div_eq_mul_inv, ← hu] at h₄ ⊢
        have k₁ := mul_le_mul_of_nonneg_left h₄ (Real.exp_pos (-s)).le
        have k₂ := mul_le_mul_of_nonneg_left h₂ hθ₀
        have k₃ : Real.exp (-s) * (C * u) ≤ C * u :=
          mul_le_of_le_one_left (mul_nonneg hC hu₀) he
        have k₄ : θ * (C' * v) ≤ 1 / 4 * (C' * (2 * u)) :=
          mul_le_mul hθ₁ (mul_le_mul_of_nonneg_left huv hC'₀) (mul_nonneg hC'₀ hv₀) (by norm_num)
        have k₅ : C₁ * v ≤ C₁ * (2 * u) := mul_le_mul_of_nonneg_left huv hC₁'
        have k₆ : (C + C' / 2 + 2 * C₁) * u ≤ C' * u :=
          mul_le_mul_of_nonneg_right (by linarith) hu₀
        rw [mul_add] at k₁ k₂
        linarith
    exact key a (by omega) han

end Recursion

end KExclusionFlux.KExclusion.Numbers
