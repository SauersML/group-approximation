/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Numbers.Fronts
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The integral along the shift of a row

`along G L ψ i j m n h` is the sum of the weights along the shift of the profile `h`, while the
places `m ≤ r < n` move one after the other, and after the later rings `L`.

* `along_le`: the height at `j` goes up by unit steps along the shift.  So if `ψ` is at most `c` at
  all distances that occur, then the integral is at most `c` times the whole raise at `j`.  The last
  profile is nowhere higher than the translate `h (q + 1) + 1` (`along_le_translate`).
* `sum_along_sub_le`: what the integral gains when one ring passes from the later rings to the
  earlier ones, summed over the places of the ring.  It is at most a constant times the way that the
  front from the left end has made after the rings `L`, divided by its distance from `i`.
* `rings_shift_sub_le`: if all steps of `h` are `d` or `d + 1`, then on the shift of `h` the
  distance between two places, after any rings, is at most one more than for `h` itself.

For the last one a rule needs one more property, which every rule has: if `h - e` is nondecreasing
in the place, it stays so (`Rule.rings_sub_mono`).

`IsRow K h` says that `h` is a row with at most `K` particles at a place; K-exclusion keeps this.
-/

@[expose] public section

set_option autoImplicit false

open Finset (Ico)

namespace KExclusionFlux.KExclusion.Numbers

/-! ### What rings keep -/

namespace Rule

variable (G : Rule)

theorem rings_mono (L : List ℤ) :
    ∀ {p p' : ℤ → ℤ}, (∀ l, p l ≤ p' l) → ∀ l, G.rings L p l ≤ G.rings L p' l := by
  induction L with
  | nil => exact fun h ↦ h
  | cons k L ih => exact fun h ↦ ih (G.ring_mono h k)

theorem ringAt_add_const (k : ℤ) (h : ℤ → ℤ) (t : ℤ) :
    G.ringAt k (fun q ↦ h q + t) = fun q ↦ G.ringAt k h q + t := by
  funext q
  by_cases hq : q = k
  · rw [hq, G.ring_self, G.ring_self]
    exact G.add _ _ _ _
  · rw [G.ring_ne hq, G.ring_ne hq]

theorem rings_add_const (L : List ℤ) (t : ℤ) :
    ∀ h : ℤ → ℤ, G.rings L (fun q ↦ h q + t) = fun q ↦ G.rings L h q + t := by
  induction L with
  | nil => exact fun _ ↦ rfl
  | cons k L ih =>
    exact fun h ↦ (congrArg (G.rings L) (G.ringAt_add_const k h t)).trans (ih (G.ringAt k h))

theorem g_sub_le {a b c a' b' c' t : ℤ} (h₁ : a - a' ≤ t) (h₂ : b - b' ≤ t) (h₃ : c - c' ≤ t) :
    G.g a b c - G.g a' b' c' ≤ t := by
  have h₄ : G.g a b c ≤ G.g (a' + t) (b' + t) (c' + t) :=
    G.mono (by omega) (by omega) (by omega)
  rw [G.add] at h₄
  omega

/-- **The order of the steps is kept**, for one ring. -/
theorem ringAt_sub_mono {h e : ℤ → ℤ} (hd : Monotone fun q ↦ h q - e q) (k : ℤ) :
    Monotone fun q ↦ G.ringAt k h q - G.ringAt k e q := by
  refine monotone_int_of_le_succ fun q ↦ (?_ : G.ringAt k h q - G.ringAt k e q ≤
    G.ringAt k h (q + 1) - G.ringAt k e (q + 1))
  have h₁ : h (q - 1) - e (q - 1) ≤ h q - e q := hd (show q - 1 ≤ q by omega)
  have h₂ : h q - e q ≤ h (q + 1) - e (q + 1) := hd (show q ≤ q + 1 by omega)
  have h₃ : h (q + 1) - e (q + 1) ≤ h (q + 1 + 1) - e (q + 1 + 1) :=
    hd (show q + 1 ≤ q + 1 + 1 by omega)
  by_cases hq : q = k
  · have hq' : q + 1 ≠ k := by omega
    rw [G.ring_ne hq', G.ring_ne hq', ← hq, G.ring_self, G.ring_self]
    exact G.g_sub_le (by omega) h₂ le_rfl
  · by_cases hq' : q + 1 = k
    · rw [G.ring_ne hq, G.ring_ne hq, ← hq', G.ring_self, G.ring_self, add_sub_cancel_right]
      have h₄ : G.g (e q) (e (q + 1)) (e (q + 1 + 1)) - G.g (h q) (h (q + 1)) (h (q + 1 + 1)) ≤
          -(h q - e q) := G.g_sub_le (by omega) (by omega) (by omega)
      omega
    · rw [G.ring_ne hq, G.ring_ne hq, G.ring_ne hq', G.ring_ne hq']
      exact h₂

/-- **The order of the steps is kept.** If `h - e` is nondecreasing in the place, it stays so. -/
theorem rings_sub_mono (L : List ℤ) : ∀ {h e : ℤ → ℤ}, (Monotone fun q ↦ h q - e q) →
    Monotone fun q ↦ G.rings L h q - G.rings L e q := by
  induction L with
  | nil => exact fun hd ↦ hd
  | cons k L ih => exact fun hd ↦ ih (G.ringAt_sub_mono hd k)

end Rule

/-! ### Rows -/

/-- A row with at most `K` particles at every place: all steps of the heights lie between `0` and
`K`. -/
structure IsRow (K : ℕ) (h : ℤ → ℤ) : Prop where
  up : Monotone h
  room : ∀ q, h (q + 1) ≤ h q + K

/-- K-exclusion keeps rows. -/
theorem IsRow.ringAt {K : ℕ} {h : ℤ → ℤ} (hh : IsRow K h) (k : ℤ) :
    IsRow K ((Rule.exclusion K).ringAt k h) := by
  have a₀ : h (k - 1) ≤ h k := hh.up (show k - 1 ≤ k by omega)
  have a₁ : h k ≤ h (k + 1) := hh.up (show k ≤ k + 1 by omega)
  have a₂ := hh.room (k - 1)
  have a₃ := hh.room k
  rw [sub_add_cancel] at a₂
  have e : (Rule.exclusion K).ringAt k h k = exclusionStep K (h (k - 1)) (h k) (h (k + 1)) :=
    Rule.ring_self _ k h
  have b : h k ≤ exclusionStep K (h (k - 1)) (h k) (h (k + 1)) ∧
      exclusionStep K (h (k - 1)) (h k) (h (k + 1)) ≤ h (k + 1) ∧
      exclusionStep K (h (k - 1)) (h k) (h (k + 1)) ≤ h (k - 1) + K := by
    unfold exclusionStep
    omega
  obtain ⟨b₁, b₂, b₃⟩ := b
  have key : ∀ q, (Rule.exclusion K).ringAt k h q ≤ (Rule.exclusion K).ringAt k h (q + 1) ∧
      (Rule.exclusion K).ringAt k h (q + 1) ≤ (Rule.exclusion K).ringAt k h q + K := by
    intro q
    by_cases hq : q = k
    · rw [hq, Rule.ring_ne _ (show k + 1 ≠ k by omega), e]
      constructor <;> omega
    · by_cases hq' : q + 1 = k
      · have hq'' : q = k - 1 := by omega
        rw [Rule.ring_ne _ hq, hq', e, hq'']
        constructor <;> omega
      · rw [Rule.ring_ne _ hq, Rule.ring_ne _ hq']
        exact ⟨hh.up (show q ≤ q + 1 by omega), hh.room q⟩
  exact ⟨monotone_int_of_le_succ fun q ↦ (key q).1, fun q ↦ (key q).2⟩

/-! ### The heights on the shift -/

section Shift

variable {h : ℤ → ℤ}

/-- The end of one stage is the start of the next one. -/
theorem shift_next (h : ℤ → ℤ) (r : ℤ) :
    shift h r (h (r + 1) + 1) = shift h (r + 1) (h (r + 1)) := by
  funext q
  rcases lt_trichotomy q r with hq | hq | hq
  · rw [shift_lt hq, shift_lt (show q < r + 1 by omega)]
  · rw [hq, shift_self, shift_lt (show r < r + 1 by omega)]
  · rw [shift_gt hq]
    by_cases hq' : q = r + 1
    · rw [hq', shift_self]
    · rw [shift_gt (show r + 1 < q by omega)]

theorem shift_mono (h : ℤ → ℤ) (r : ℤ) {x y : ℤ} (hxy : x ≤ y) (q : ℤ) :
    shift h r x q ≤ shift h r y q := by
  by_cases hq : q = r
  · rw [hq, shift_self, shift_self]
    exact hxy
  · exact (shift_ne hq y).le

theorem le_shift (hh : Monotone h) {r x : ℤ} (hx : h r ≤ x) (q : ℤ) : h q ≤ shift h r x q := by
  rcases lt_trichotomy q r with hq | hq | hq
  · rw [shift_lt hq]
    have h₁ : h q ≤ h (q + 1) := hh (show q ≤ q + 1 by omega)
    omega
  · rw [hq, shift_self]
    exact hx
  · exact (shift_gt hq).ge

theorem shift_le (hh : Monotone h) {r x : ℤ} (hx : x ≤ h (r + 1) + 1) (q : ℤ) :
    shift h r x q ≤ h (q + 1) + 1 := by
  rcases lt_trichotomy q r with hq | hq | hq
  · exact (shift_lt hq).le
  · rw [hq, shift_self]
    exact hx
  · rw [shift_gt hq]
    have h₁ : h q ≤ h (q + 1) := hh (show q ≤ q + 1 by omega)
    omega

/-- **Distances on the shift.**  Let all steps of `h` be `d` or `d + 1`.  Then, after any rings, the
distance between two places on the shift of `h` is at most one more than for `h`. -/
theorem rings_shift_sub_le (G : Rule) (L : List ℤ) {d : ℤ}
    (h₁ : ∀ q, h q + d ≤ h (q + 1)) (h₂ : ∀ q, h (q + 1) ≤ h q + d + 1) {r x : ℤ} (hx : h r ≤ x)
    (hx' : x ≤ h (r + 1)) {i j : ℤ} (hij : i ≤ j) :
    G.rings L (shift h r x) j - G.rings L (shift h r x) i ≤
      G.rings L h j - G.rings L h i + 1 := by
  -- the shifted profile is, up to one, `h` plus something nonincreasing in the place
  obtain ⟨e, he⟩ : ∃ e : ℤ → ℤ,
      e = fun q ↦ if q < r then h q + (d + 1) else if q = r then x else h q := ⟨_, rfl⟩
  have e₁ : ∀ q, q < r → e q = h q + (d + 1) := fun q hq ↦ by
    rw [he]
    exact if_pos hq
  have e₂ : e r = x := by
    rw [he]
    exact (if_neg (lt_irrefl r)).trans (if_pos rfl)
  have e₃ : ∀ q, r < q → e q = h q := fun q hq ↦ by
    rw [he]
    exact (if_neg (show ¬ q < r by omega)).trans (if_neg (show ¬ q = r by omega))
  have m : Monotone fun q ↦ h q - e q := by
    refine monotone_int_of_le_succ fun q ↦ (?_ : h q - e q ≤ h (q + 1) - e (q + 1))
    have a := h₂ r
    rcases lt_trichotomy q r with hq | hq | hq
    · rw [e₁ q hq]
      by_cases hq' : q + 1 = r
      · rw [hq', e₂]
        omega
      · rw [e₁ (q + 1) (by omega)]
        omega
    · rw [hq, e₂, e₃ (r + 1) (by omega)]
      omega
    · rw [e₃ q hq, e₃ (q + 1) (by omega)]
      omega
  have low : ∀ q, e q ≤ shift h r x q := fun q ↦ by
    have b := h₁ q
    rcases lt_trichotomy q r with hq | hq | hq
    · rw [e₁ q hq, shift_lt hq]
      omega
    · exact le_of_eq (by rw [hq, e₂, shift_self])
    · exact le_of_eq (by rw [e₃ q hq, shift_gt hq])
  have high : ∀ q, shift h r x q ≤ e q + 1 := fun q ↦ by
    have a := h₂ q
    rcases lt_trichotomy q r with hq | hq | hq
    · rw [e₁ q hq, shift_lt hq]
      omega
    · rw [hq, e₂, shift_self]
      omega
    · rw [e₃ q hq, shift_gt hq]
      omega
  have k₁ : G.rings L h i - G.rings L e i ≤ G.rings L h j - G.rings L e j :=
    G.rings_sub_mono L m hij
  have k₂ : G.rings L e i ≤ G.rings L (shift h r x) i := G.rings_mono L low i
  have k₃ : G.rings L (shift h r x) j ≤ G.rings L (fun q ↦ e q + 1) j := G.rings_mono L high j
  have k₄ : G.rings L (fun q ↦ e q + 1) j = G.rings L e j + 1 :=
    congrFun (G.rings_add_const L 1 e) j
  omega

end Shift

/-! ### The integral along the shift -/

theorem sum_Ico_telescope (f : ℤ → ℤ) {a b : ℤ} (h : a ≤ b) :
    ∑ x ∈ Ico a b, ((f (x + 1) - f x : ℤ) : ℝ) = ((f b - f a : ℤ) : ℝ) := by
  induction b, h using Int.leInduction with
  | base => rw [sum_Ico_self, sub_self, Int.cast_zero]
  | succ b hb ih =>
    rw [sum_Ico_succ _ hb, ih]
    push_cast
    ring

/-- The sum of the weights along the shift of `h`, after the later rings `L`, while the places
`m ≤ r < n` move. -/
def along (G : Rule) (L : List ℤ) (ψ : ℤ → ℝ) (i j m n : ℤ) (h : ℤ → ℤ) : ℝ :=
  ∑ r ∈ Ico m n, stage (weightAfter G L ψ i j) h r

section Along

variable (G : Rule) (L : List ℤ) {ψ : ℤ → ℝ} {i j m n : ℤ} {h : ℤ → ℤ}

/-- Every step raises the height at every place, after any rings, by a number that is not
negative. -/
theorem cast_raise_nonneg (h : ℤ → ℤ) (r x j : ℤ) :
    (0 : ℝ) ≤ ((G.rings L (shift h r (x + 1)) j - G.rings L (shift h r x) j : ℤ) : ℝ) := by
  have h₁ := G.rings_mono L (shift_mono h r (show x ≤ x + 1 by omega)) j
  exact_mod_cast sub_nonneg.2 h₁

theorem stage_nonneg (h₀ : ∀ x, 0 ≤ ψ x) (i j : ℤ) (h : ℤ → ℤ) (r : ℤ) :
    0 ≤ stage (weightAfter G L ψ i j) h r :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (cast_raise_nonneg G L h r x j) (h₀ _)

theorem stage_le_mul {r : ℤ} (hr : h r ≤ h (r + 1)) {c : ℝ}
    (hc : ∀ x, h r ≤ x → x ≤ h (r + 1) →
      ψ (G.rings L (shift h r x) j - G.rings L (shift h r x) i) ≤ c) :
    stage (weightAfter G L ψ i j) h r ≤ c *
      ((G.rings L (shift h (r + 1) (h (r + 1))) j - G.rings L (shift h r (h r)) j : ℤ) : ℝ) := by
  have e : ∑ x ∈ Ico (h r) (h (r + 1) + 1),
      ((G.rings L (shift h r (x + 1)) j - G.rings L (shift h r x) j : ℤ) : ℝ) =
        ((G.rings L (shift h (r + 1) (h (r + 1))) j - G.rings L (shift h r (h r)) j : ℤ) : ℝ) := by
    rw [← shift_next h r]
    exact sum_Ico_telescope (fun x ↦ G.rings L (shift h r x) j) (by omega)
  rw [← e, Finset.mul_sum, stage]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hx' := Finset.mem_Ico.1 hx
  exact (mul_le_mul_of_nonneg_left (hc x hx'.1 (by omega))
    (cast_raise_nonneg G L h r x j)).trans_eq (mul_comm _ _)

/-- **The integral is at most the largest value of `ψ` times the whole raise.** -/
theorem along_le (hmn : m ≤ n) (hh : Monotone h) {c : ℝ}
    (hc : ∀ r x, h r ≤ x → x ≤ h (r + 1) →
      ψ (G.rings L (shift h r x) j - G.rings L (shift h r x) i) ≤ c) :
    along G L ψ i j m n h ≤ c *
      ((G.rings L (shift h n (h n)) j - G.rings L (shift h m (h m)) j : ℤ) : ℝ) := by
  induction n, hmn using Int.leInduction with
  | base =>
    refine le_of_eq ?_
    rw [along, sum_Ico_self, sub_self, Int.cast_zero, mul_zero]
  | succ n hn ih =>
    rw [along, sum_Ico_succ _ hn]
    refine (add_le_add ih (stage_le_mul G L (hh (show n ≤ n + 1 by omega)) (hc n))).trans_eq ?_
    push_cast
    ring

/-- The same, with the translate of `h` in place of the end of the path. -/
theorem along_le_translate (hmn : m ≤ n) (hh : Monotone h) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : ∀ r x, h r ≤ x → x ≤ h (r + 1) →
      ψ (G.rings L (shift h r x) j - G.rings L (shift h r x) i) ≤ c) :
    along G L ψ i j m n h ≤
      c * ((G.rings L (fun q ↦ h (q + 1) + 1) j - G.rings L h j : ℤ) : ℝ) := by
  refine (along_le G L hmn hh hc).trans (mul_le_mul_of_nonneg_left ?_ hc₀)
  have h₁ := G.rings_mono L (shift_le hh (show h n ≤ h (n + 1) + 1 by
    have := hh (show n ≤ n + 1 by omega)
    omega)) j
  have h₂ := G.rings_mono L (le_shift hh (le_refl (h m))) j
  exact_mod_cast sub_le_sub h₁ h₂

/-- For a row and `ψ ≤ B` the integral is at most `B * (K + 1)`. -/
theorem along_le_const {K : ℕ} (hmn : m ≤ n) (hh : IsRow K h) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ x, ψ x ≤ B) : along G L ψ i j m n h ≤ B * (K + 1) := by
  refine (along_le_translate G L hmn hh.up hB₀ fun _ _ _ _ ↦ hB _).trans
    (mul_le_mul_of_nonneg_left ?_ hB₀)
  have h₁ : G.rings L (fun q ↦ h (q + 1) + 1) j ≤ G.rings L (fun q ↦ h q + (K + 1)) j :=
    G.rings_mono L (fun q ↦ by
      have := hh.room q
      omega) j
  have h₃ : G.rings L (fun q ↦ h q + (K + 1)) j = G.rings L h j + (K + 1) :=
    congrFun (G.rings_add_const L (K + 1) h) j
  have h₂ : G.rings L (fun q ↦ h (q + 1) + 1) j - G.rings L h j ≤ K + 1 := by omega
  exact_mod_cast h₂

theorem along_nonneg (h₀ : ∀ x, 0 ≤ ψ x) : 0 ≤ along G L ψ i j m n h :=
  Finset.sum_nonneg fun r _ ↦ stage_nonneg G L h₀ i j h r

/-- **One ring passes from the later rings to the earlier ones**, summed over its place `k` with
`m < k < n`. -/
theorem sum_along_sub_le {K : ℕ} (hψ : Monotone ψ) (h₀ : ∀ x, 0 ≤ ψ x) {B : ℝ}
    (hB : ∀ x, ψ x ≤ B) (hmi : m < i) (hij : i < j) (hmn : m < n) (hh : IsRow K h) :
    ∑ k ∈ Ico (m + 1) n, (along G L ψ i j m n (G.ringAt k h) - along G (k :: L) ψ i j m n h) ≤
      B * (K + 1) / ((i - m : ℤ) : ℝ) * ((fronts L m - m : ℤ) : ℝ) := by
  have e : ∑ k ∈ Ico (m + 1) n,
      (along G L ψ i j m n (G.ringAt k h) - along G (k :: L) ψ i j m n h) =
        -∑ k ∈ Ico (m + 1) n, ∑ r ∈ Ico m n, gain G (weightAfter G L ψ i j) h k r := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [along, along, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (neg_sub _ _).symm
  have hD : (0 : ℝ) < ((i - m : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < i - m by omega)
  have hF : (0 : ℝ) ≤ ((fronts L m - m : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 (le_fronts L m)
  have hB₀ : 0 ≤ B := (h₀ 0).trans (hB 0)
  have hC : 0 ≤ B * ((K : ℝ) + 1) := mul_nonneg hB₀ (by positivity)
  rw [e]
  by_cases hi : fronts L m < i
  · have h₁ := sum_gain_nonneg G L hψ hij hmn hi hh.up
    have h₂ := mul_nonneg (div_nonneg hC hD.le) hF
    linarith
  · have h₁ := loops G (flow_weightAfter G L hψ hij) hh.up hmn
    have h₂ : -∑ r ∈ Ico (m + 1) n, (stage (weightAfter G L ψ i j) h r -
        stage (rung G m (weightAfter G L ψ i j)) h r) ≤ along G (m :: L) ψ i j m n h := by
      rw [along, sum_Ico_bot _ hmn, ← Finset.sum_neg_distrib]
      have h₃ : ∑ r ∈ Ico (m + 1) n, -(stage (weightAfter G L ψ i j) h r -
          stage (rung G m (weightAfter G L ψ i j)) h r) ≤
            ∑ r ∈ Ico (m + 1) n, stage (weightAfter G (m :: L) ψ i j) h r := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [rung_weightAfter, neg_sub]
        exact sub_le_self _ (stage_nonneg G L h₀ i j h r)
      have h₄ := stage_nonneg G (m :: L) h₀ i j h m
      linarith
    have h₃ : along G (m :: L) ψ i j m n h ≤ B * (K + 1) :=
      along_le_const G (m :: L) hmn.le hh hB₀ hB
    have h₄ : B * ((K : ℝ) + 1) ≤
        B * (K + 1) / ((i - m : ℤ) : ℝ) * ((fronts L m - m : ℤ) : ℝ) := by
      have h₅ : ((i - m : ℤ) : ℝ) ≤ ((fronts L m - m : ℤ) : ℝ) := by
        exact_mod_cast (show i - m ≤ fronts L m - m by omega)
      rw [div_mul_eq_mul_div, le_div_iff₀ hD]
      exact mul_le_mul_of_nonneg_left h₅ hC
    linarith

/-- **Without later rings only the place `j` counts.** -/
theorem along_nil (hij : i < j) (hmj : m ≤ j) (hjn : j < n) :
    along G [] ψ i j m n h = ∑ x ∈ Ico (h j) (h (j + 1) + 1), ψ (x - (h (i + 1) + 1)) := by
  have h₁ : ∀ r ∈ Ico m n, r ≠ j → stage (weightAfter G [] ψ i j) h r = 0 := fun r _ hr ↦
    Finset.sum_eq_zero fun x _ ↦ weight_of_eq (shift_ne hr.symm x)
  rw [along, Finset.sum_eq_single_of_mem j (Finset.mem_Ico.2 ⟨hmj, hjn⟩) h₁, stage]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h₂ : weight ψ i j (shift h j x) (shift h j (x + 1)) =
      ψ (shift h j x j - shift h j x i) := weight_of_succ (by rw [shift_self, shift_self])
  rw [shift_self, shift_lt hij] at h₂
  exact h₂

end Along

end KExclusionFlux.KExclusion.Numbers
