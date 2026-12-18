/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Renumber
public import KExclusionFlux.Growth.Rings.Rising
public import KExclusionFlux.KExclusion.Means

/-!
# K-exclusion: the prices of paths, ring by ring

A path runs through the places of `ℤ`.  It pays `1` for each ring at the place where it is, `a` for
a step to the right and `b` for a step to the left, and it may step at any moment.  Let `A z` be the
least price of a path that is at `z` now, if every start has a price of its own.  Such prices are
*fair*: a neighbour is dearer by at most the price of the step (`Fair`).  When the clock of the
place `i` rings, only the price at `i` changes, and it becomes the least of `A i + 1`,
`A (i - 1) + a` and `A (i + 1) + b` (`pay a b i A`).

This is the rule of K-exclusion with `K = a + b`, seen from a tilted frame: `A z + b * z` is a
height function (`tilt_pay`).  So the mean price is a mean height minus `b * z`
(`semi_prices_height`).

* `Fair.pay`, `Fair.le_pay`: prices stay fair, and they never fall.
* `pay_sub_mono`: if `A - B` is nondecreasing, it stays so.  In terms of paths: two best paths that
  meet can be exchanged.
* `pay_min`: rings commute with minima.

That heights of growth rules of this kind are least prices of paths is due to T. Seppäläinen
(Ann. Probab. 27 (1999), 361-415).
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {a b : ℝ} {i k z : ℤ} {A B : ℤ → ℝ}

/-! ### One ring -/

/-- The price at `i` after a ring at `i`: wait there, or come from a neighbour after the ring. -/
noncomputable def paid (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) : ℝ :=
  min (A i + 1) (min (A (i - 1) + a) (A (i + 1) + b))

/-- The prices after a ring at `i`. -/
noncomputable def pay (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) : ℤ → ℝ :=
  Function.update A i (paid a b i A)

theorem paid_le_wait (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) : paid a b i A ≤ A i + 1 :=
  min_le_left _ _

theorem paid_le_right (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) : paid a b i A ≤ A (i - 1) + a :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem paid_le_left (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) : paid a b i A ≤ A (i + 1) + b :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem le_paid {c : ℝ} (h1 : c ≤ A i + 1) (h2 : c ≤ A (i - 1) + a) (h3 : c ≤ A (i + 1) + b) :
    c ≤ paid a b i A :=
  le_min h1 (le_min h2 h3)

/-- One of the three ways is the cheapest. -/
theorem paid_cases (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) :
    paid a b i A = A i + 1 ∨ paid a b i A = A (i - 1) + a ∨ paid a b i A = A (i + 1) + b := by
  unfold paid
  rcases min_choice (A i + 1) (min (A (i - 1) + a) (A (i + 1) + b)) with h | h
  · exact Or.inl h
  · rw [h]
    exact Or.inr (min_choice _ _)

theorem pay_same (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) : pay a b i A i = paid a b i A :=
  Function.update_self _ _ _

theorem pay_of_ne (a b : ℝ) (hz : z ≠ i) (A : ℤ → ℝ) : pay a b i A z = A z :=
  Function.update_of_ne hz _ _

theorem pay_le_wait (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) (z : ℤ) : pay a b i A z ≤ A z + 1 := by
  rcases eq_or_ne z i with rfl | hz
  · rw [pay_same]
    exact paid_le_wait a b z A
  · rw [pay_of_ne a b hz]
    exact (lt_add_one _).le

theorem pay_mono (h : A ≤ B) (a b : ℝ) (i : ℤ) : pay a b i A ≤ pay a b i B := by
  intro z
  rcases eq_or_ne z i with rfl | hz
  · rw [pay_same, pay_same]
    exact le_paid (by linarith [paid_le_wait a b z A, h z])
      (by linarith [paid_le_right a b z A, h (z - 1)])
      (by linarith [paid_le_left a b z A, h (z + 1)])
  · rw [pay_of_ne a b hz, pay_of_ne a b hz]
    exact h z

/-! ### Fair prices -/

/-- A neighbour is dearer by at most the price of the step. -/
structure Fair (a b : ℝ) (A : ℤ → ℝ) : Prop where
  right : ∀ z, A z ≤ A (z - 1) + a
  left : ∀ z, A z ≤ A (z + 1) + b

theorem Fair.succ (hA : Fair a b A) (z : ℤ) : A (z + 1) ≤ A z + a := by
  have h1 := hA.right (z + 1)
  rwa [add_sub_cancel_right] at h1

theorem Fair.pred (hA : Fair a b A) (z : ℤ) : A (z - 1) ≤ A z + b := by
  have h1 := hA.left (z - 1)
  rwa [sub_add_cancel] at h1

theorem Fair.add_nat (hA : Fair a b A) (z : ℤ) (n : ℕ) : A (z + n) ≤ A z + a * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hA.succ (z + n)
    have h2 : z + ((n + 1 : ℕ) : ℤ) = z + n + 1 := by omega
    have h3 : a * ((n + 1 : ℕ) : ℝ) = a * n + a := by
      push_cast
      ring
    rw [h2, h3]
    linarith

theorem Fair.sub_nat (hA : Fair a b A) (z : ℤ) (n : ℕ) : A z ≤ A (z + n) + b * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hA.left (z + n)
    have h2 : z + ((n + 1 : ℕ) : ℤ) = z + n + 1 := by omega
    have h3 : b * ((n + 1 : ℕ) : ℝ) = b * n + b := by
      push_cast
      ring
    rw [h2, h3]
    linarith

/-- The price of a way to the right. -/
theorem Fair.le_right (hA : Fair a b A) {y z : ℤ} (h : y ≤ z) :
    A z ≤ A y + a * ((z : ℝ) - y) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = y + n := ⟨(z - y).toNat, by omega⟩
  rw [Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
  exact hA.add_nat y n

/-- The price of a way to the left. -/
theorem Fair.le_left (hA : Fair a b A) {y z : ℤ} (h : y ≤ z) :
    A y ≤ A z + b * ((z : ℝ) - y) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = y + n := ⟨(z - y).toNat, by omega⟩
  rw [Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
  exact hA.sub_nat y n

theorem Fair.add_const (hA : Fair a b A) (c : ℝ) : Fair a b fun z ↦ A z + c := by
  constructor
  · intro z
    have h1 : A z + c ≤ A (z - 1) + c + a := by linarith [hA.right z]
    exact h1
  · intro z
    have h1 : A z + c ≤ A (z + 1) + c + b := by linarith [hA.left z]
    exact h1

theorem Fair.min (hA : Fair a b A) (hB : Fair a b B) : Fair a b (A ⊓ B) := by
  constructor
  · intro z
    rw [Pi.inf_apply, Pi.inf_apply, ← sub_le_iff_le_add]
    refine le_inf ?_ ?_
    · linarith [hA.right z, (inf_le_left : A z ⊓ B z ≤ A z)]
    · linarith [hB.right z, (inf_le_right : A z ⊓ B z ≤ B z)]
  · intro z
    rw [Pi.inf_apply, Pi.inf_apply, ← sub_le_iff_le_add]
    refine le_inf ?_ ?_
    · linarith [hA.left z, (inf_le_left : A z ⊓ B z ≤ A z)]
    · linarith [hB.left z, (inf_le_right : A z ⊓ B z ≤ B z)]

/-- Fair prices never fall. -/
theorem Fair.le_pay (hA : Fair a b A) (i : ℤ) : A ≤ pay a b i A := by
  intro z
  rcases eq_or_ne z i with rfl | hz
  · rw [pay_same]
    exact le_paid (lt_add_one _).le (hA.right z) (hA.left z)
  · rw [pay_of_ne a b hz]

/-- After a ring anywhere a place is still not dearer than the way from its left neighbour. -/
theorem Fair.pay_le_right (hA : Fair a b A) (i z : ℤ) : pay a b i A z ≤ A (z - 1) + a := by
  rcases eq_or_ne z i with rfl | hz
  · rw [pay_same]
    exact paid_le_right a b z A
  · rw [pay_of_ne a b hz]
    exact hA.right z

theorem Fair.pay_le_left (hA : Fair a b A) (i z : ℤ) : pay a b i A z ≤ A (z + 1) + b := by
  rcases eq_or_ne z i with rfl | hz
  · rw [pay_same]
    exact paid_le_left a b z A
  · rw [pay_of_ne a b hz]
    exact hA.left z

/-- **Prices stay fair.** -/
theorem Fair.pay (hA : Fair a b A) (i : ℤ) : Fair a b (pay a b i A) := by
  have h1 := hA.le_pay i
  exact ⟨fun z ↦ by linarith [hA.pay_le_right i z, h1 (z - 1)],
    fun z ↦ by linarith [hA.pay_le_left i z, h1 (z + 1)]⟩

/-! ### The tilted frame -/

/-- The price profile `A` as a height function. -/
def tilt (b : ℝ) (A : ℤ → ℝ) (z : ℤ) : ℝ := A z + b * (z : ℝ)

theorem raised_tilt (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) :
    raised (a + b) i (tilt b A) = paid a b i A + b * (i : ℝ) := by
  have e0 : tilt b A i + 1 = A i + 1 + b * (i : ℝ) := by
    unfold tilt
    ring
  have e1 : tilt b A (i + 1) = A (i + 1) + b + b * (i : ℝ) := by
    unfold tilt
    push_cast
    ring
  have e2 : tilt b A (i - 1) + (a + b) = A (i - 1) + a + b * (i : ℝ) := by
    unfold tilt
    push_cast
    ring
  refine le_antisymm ?_ (le_raised ?_ ?_ ?_)
  · have h1 : raised (a + b) i (tilt b A) - b * (i : ℝ) ≤ paid a b i A :=
      le_paid (by linarith [raised_le_self (a + b) i (tilt b A)])
        (by linarith [raised_le_left (a + b) i (tilt b A)])
        (by linarith [raised_le_right (a + b) i (tilt b A)])
    linarith
  · linarith [paid_le_wait a b i A]
  · linarith [paid_le_left a b i A]
  · linarith [paid_le_right a b i A]

/-- **In the tilted frame the rule for prices is the rule for heights**, with `K = a + b`. -/
theorem tilt_pay (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) :
    tilt b (pay a b i A) = ringAt (a + b) i (tilt b A) := by
  funext z
  have h1 : tilt b (pay a b i A) z = pay a b i A z + b * (z : ℝ) := rfl
  rcases eq_or_ne z i with rfl | hz
  · rw [h1, pay_same, ringAt_same, raised_tilt]
  · rw [h1, pay_of_ne a b hz, ringAt_of_ne (a + b) hz]
    rfl

/-- **The order of the increments is kept.** -/
theorem pay_sub_mono (h : Monotone fun z ↦ A z - B z) (a b : ℝ) (i : ℤ) :
    Monotone fun z ↦ pay a b i A z - pay a b i B z := by
  have e1 : (fun z ↦ tilt b A z - tilt b B z) = fun z ↦ A z - B z := by
    funext z
    change A z + b * (z : ℝ) - (B z + b * (z : ℝ)) = A z - B z
    ring
  have e2 : (fun z ↦ pay a b i A z - pay a b i B z) =
      fun z ↦ ringAt (a + b) i (tilt b A) z - ringAt (a + b) i (tilt b B) z := by
    funext z
    rw [← tilt_pay, ← tilt_pay]
    change _ = pay a b i A z + b * (z : ℝ) - (pay a b i B z + b * (z : ℝ))
    ring
  rw [e2]
  exact ringAt_sub_mono (h := tilt b A) (e := tilt b B) (by rw [e1]; exact h) (a + b) i

theorem pay_add_const (a b : ℝ) (i : ℤ) (A : ℤ → ℝ) (c : ℝ) :
    pay a b i (fun z ↦ A z + c) = fun z ↦ pay a b i A z + c := by
  have e1 : tilt b (fun z ↦ A z + c) = fun z ↦ tilt b A z + c := by
    funext z
    change A z + c + b * (z : ℝ) = A z + b * (z : ℝ) + c
    ring
  have h1 := tilt_pay a b i fun z ↦ A z + c
  rw [e1, ringAt_add_const, ← tilt_pay] at h1
  funext z
  have h2 : pay a b i (fun z ↦ A z + c) z + b * (z : ℝ) = pay a b i A z + b * (z : ℝ) + c :=
    congrFun h1 z
  linarith

/-- **Rings commute with minima.** -/
theorem pay_min (a b : ℝ) (i : ℤ) (A B : ℤ → ℝ) :
    pay a b i (A ⊓ B) = pay a b i A ⊓ pay a b i B := by
  have e1 : ∀ A B : ℤ → ℝ, tilt b (A ⊓ B) = tilt b A ⊓ tilt b B := by
    intro A B
    funext z
    exact (min_add_add_right (A z) (B z) (b * (z : ℝ))).symm
  have h1 : tilt b (pay a b i (A ⊓ B)) = tilt b (pay a b i A ⊓ pay a b i B) := by
    rw [tilt_pay, e1, ringAt_min, e1, tilt_pay, tilt_pay]
  funext z
  have h2 : pay a b i (A ⊓ B) z + b * (z : ℝ) =
      (pay a b i A ⊓ pay a b i B) z + b * (z : ℝ) := congrFun h1 z
  exact add_right_cancel h2

/-! ### Clocks at finitely many places -/

/-- The places in `s` have clocks that ring at rate one. -/
noncomputable def prices (a b : ℝ) (s : Finset ℤ) : Rings (ℤ → ℝ) s where
  rate _ := 1
  move i A := pay a b i A

theorem prices_nonneg (a b : ℝ) (s : Finset ℤ) : (prices a b s).Nonneg := fun _ ↦ zero_le_one

theorem Fair.run (hA : Fair a b A) {s : Finset ℤ} (l : List s) :
    Fair a b ((prices a b s).run A l) := by
  induction l generalizing A with
  | nil => exact hA
  | cons i l ih => exact ih (hA.pay i)

theorem Fair.le_run (hA : Fair a b A) {s : Finset ℤ} (l : List s) :
    A ≤ (prices a b s).run A l := by
  induction l generalizing A with
  | nil => exact le_rfl
  | cons i l ih => exact (hA.le_pay i).trans (ih (hA.pay i))

theorem move_tilt (a b : ℝ) (s : Finset ℤ) (A : ℤ → ℝ) (i : s) :
    (box (a + b) s).move (Equiv.refl s i) (tilt b A) = tilt b ((prices a b s).move i A) :=
  (tilt_pay a b i A).symm

theorem semi_prices {s : Finset ℤ} {f : (ℤ → ℝ) → ℝ} (hf : (box (a + b) s).Tame f) (t : ℝ)
    (A : ℤ → ℝ) :
    (prices a b s).semi t (fun A ↦ f (tilt b A)) A = (box (a + b) s).semi t f (tilt b A) :=
  semi_renumber (R := prices a b s) (R' := box (a + b) s) (σ := tilt b)
    (e := fun _ ↦ Equiv.refl s) (fun _ _ ↦ rfl) (move_tilt a b s) hf t A

/-- **The price at a place is a tame function of the state.** -/
theorem tame_price (a b : ℝ) (s : Finset ℤ) (z : ℤ) : (prices a b s).Tame fun A ↦ A z := by
  have h1 : (prices a b s).Tame fun A ↦ tilt b A z :=
    (tame_height (a + b) s z).renumber (R := prices a b s) (σ := tilt b)
      (e := fun _ ↦ Equiv.refl s) (move_tilt a b s)
  have h2 : (prices a b s).Tame fun A ↦ -(b * (z : ℝ)) + 1 * tilt b A z := h1.affine _ 1
  have h3 : (fun A : ℤ → ℝ ↦ -(b * (z : ℝ)) + 1 * tilt b A z) = fun A ↦ A z := by
    funext A
    change -(b * (z : ℝ)) + 1 * (A z + b * (z : ℝ)) = A z
    ring
  rwa [h3] at h2

/-- **The mean price is a mean height, seen from the tilted frame.** -/
theorem semi_prices_height (a b : ℝ) (s : Finset ℤ) (t : ℝ) (z : ℤ) (A : ℤ → ℝ) :
    (prices a b s).semi t (fun A ↦ A z) A =
      meanHeight (a + b) s t z (tilt b A) - b * (z : ℝ) := by
  have h1 : (prices a b s).semi t (fun A ↦ A z + b * (z : ℝ)) A =
      meanHeight (a + b) s t z (tilt b A) := semi_prices (tame_height (a + b) s z) t A
  have h2 : (prices a b s).semi t (fun A ↦ A z + b * (z : ℝ)) A =
      (prices a b s).semi t (fun A ↦ A z) A + (prices a b s).semi t (fun _ ↦ b * (z : ℝ)) A :=
    Variance.semi_add_fun (tame_price a b s z) (tame_const _) t A
  rw [semi_const] at h2
  linarith

end KExclusionFlux.KExclusion
