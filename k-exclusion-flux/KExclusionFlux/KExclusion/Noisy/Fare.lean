/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noisy.Gain

/-!
# Best ways go through some place at each moment

A list of rings is cut into two parts.  `fare a b l z y` is the least price of a way that is at the
place `z` before the rings of the list `l` and at `y` after them.

* `oldRun_le_fare`, `exists_fare`: the least price after the rings `l` is the least value, over all
  places `z`, of the price of `z` before them plus the fare from `z`.
* `Meets A B l z y`: two families start with the prices `A` and `B`.  Both have a best way to `y`
  that is at `z` before the rings `l`.
* `Meets.second_lt`, `Meets.first_lt`: suppose that the two families meet at `z` before the rings
  `l₂`, but nowhere before the rings `l₁ ++ l₂`.  Then before `l₁` the best way of the second family
  to `z` is at places where `A - B` is larger than at `z` later, and that of the first family at
  places where it is smaller.
* `Meets.last_ring`: if they meet nowhere before a ring, but somewhere after it, then the place
  where they meet is the place that rings, and `A - B` is larger to its right and smaller to its
  left.  So this place is the border between the two families.

*Credits.*  See `KExclusion/Noisy/Strip` and `KExclusion/Noisy/Fresh`.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion.Noisy

open Growth Growth.Rings

variable {a b : ℝ} {s : Finset ℤ} {m : ℕ} {A B : ℤ → ℝ} {l l₁ l₂ : List (↥s ⊕ Fin m)} {y z : ℤ}

/-! ### Rings, and prices before them -/

theorem oldMove_mono (h : A ≤ B) (a b : ℝ) (k : ↥s ⊕ Fin m) :
    oldMove a b k A ≤ oldMove a b k B := by
  rcases k with i | j
  · exact pay_mono h a b i
  · exact h

theorem oldMove_add_const (a b : ℝ) (k : ↥s ⊕ Fin m) (A : ℤ → ℝ) (c : ℝ) :
    oldMove a b k (fun z ↦ A z + c) = fun z ↦ oldMove a b k A z + c := by
  rcases k with i | j
  · exact pay_add_const a b i A c
  · rfl

theorem oldRun_cons (a b : ℝ) (k : ↥s ⊕ Fin m) (l : List (↥s ⊕ Fin m)) (A : ℤ → ℝ) :
    oldRun a b (k :: l) A = oldRun a b l (oldMove a b k A) :=
  rfl

theorem oldRun_append (a b : ℝ) (l₁ l₂ : List (↥s ⊕ Fin m)) (A : ℤ → ℝ) :
    oldRun a b (l₁ ++ l₂) A = oldRun a b l₂ (oldRun a b l₁ A) :=
  List.foldl_append

theorem oldRun_mono (a b : ℝ) (l : List (↥s ⊕ Fin m)) :
    ∀ {A B : ℤ → ℝ}, A ≤ B → oldRun a b l A ≤ oldRun a b l B := by
  induction l with
  | nil => exact fun h ↦ h
  | cons k l ih => exact fun h ↦ ih (oldMove_mono h a b k)

theorem oldRun_add_const (a b : ℝ) (l : List (↥s ⊕ Fin m)) (c : ℝ) :
    ∀ A : ℤ → ℝ, oldRun a b l (fun z ↦ A z + c) = fun z ↦ oldRun a b l A z + c := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons k l ih =>
    intro A
    rw [oldRun_cons, oldMove_add_const, ih]
    rfl

theorem Fair.oldMove (hA : Fair a b A) (k : ↥s ⊕ Fin m) : Fair a b (oldMove a b k A) := by
  rcases k with i | j
  · exact hA.pay i
  · exact hA

theorem Fair.oldRun (hA : Fair a b A) (l : List (↥s ⊕ Fin m)) : Fair a b (oldRun a b l A) := by
  induction l generalizing A with
  | nil => exact hA
  | cons k l ih => exact ih (Fair.oldMove hA k)

theorem le_oldRun (hA : Fair a b A) (l : List (↥s ⊕ Fin m)) : A ≤ oldRun a b l A := by
  induction l generalizing A with
  | nil => exact le_rfl
  | cons k l ih =>
    have h1 : A ≤ Noisy.oldMove a b k A := by
      rcases k with i | j
      · exact hA.le_pay i
      · exact le_rfl
    exact h1.trans (ih (Fair.oldMove hA k))

/-! ### The price from one place to another -/

theorem startAt_add (a b : ℝ) (z : ℤ) (p : ℝ) :
    startAt a b z p = fun y ↦ startAt a b z 0 y + p := by
  funext y
  unfold startAt
  rw [zero_add, add_comm]

/-- A ring elsewhere doesn't matter for ways that begin at `z`. -/
theorem pay_startAt_of_ne (hab : 0 ≤ a + b) {i z : ℤ} (h : i ≠ z) (p : ℝ) :
    pay a b i (startAt a b z p) = startAt a b z p := by
  refine le_antisymm (fun y ↦ ?_) ((fair_startAt hab z p).le_pay i)
  rcases eq_or_ne y i with rfl | hy
  · rw [pay_same]
    rcases lt_or_gt_of_ne h with h1 | h1
    · refine (paid_le_left a b y _).trans (le_of_eq ?_)
      rw [startAt_left hab (by omega : y + 1 ≤ z), startAt_left hab h1.le, Int.cast_add,
        Int.cast_one]
      ring
    · refine (paid_le_right a b y _).trans (le_of_eq ?_)
      rw [startAt_right hab (by omega : z ≤ y - 1), startAt_right hab h1.le, Int.cast_sub,
        Int.cast_one]
      ring
  · rw [pay_of_ne a b hy]

/-- The least price of a way that is at `z` before the rings `l` and at `y` after them. -/
noncomputable def fare (a b : ℝ) (l : List (↥s ⊕ Fin m)) (z y : ℤ) : ℝ :=
  oldRun a b l (startAt a b z 0) y

theorem oldRun_startAt (a b : ℝ) (l : List (↥s ⊕ Fin m)) (z : ℤ) (p : ℝ) (y : ℤ) :
    oldRun a b l (startAt a b z p) y = fare a b l z y + p := by
  rw [startAt_add, oldRun_add_const]
  rfl

theorem fare_nil_self (a b : ℝ) (z : ℤ) : fare a b ([] : List (↥s ⊕ Fin m)) z z = 0 :=
  startAt_self a b z 0

theorem fair_fare (hab : 0 ≤ a + b) (l : List (↥s ⊕ Fin m)) (z : ℤ) : Fair a b (fare a b l z) :=
  Fair.oldRun (fair_startAt hab z 0) l

/-- Steps alone cost at most as much as a way. -/
theorem startAt_le_fare (hab : 0 ≤ a + b) (l : List (↥s ⊕ Fin m)) (z y : ℤ) :
    startAt a b z 0 y ≤ fare a b l z y :=
  le_oldRun (fair_startAt hab z 0) l y

/-- **Every way is allowed.** -/
theorem oldRun_le_fare (hab : 0 ≤ a + b) (hA : Fair a b A) (l : List (↥s ⊕ Fin m)) (z y : ℤ) :
    oldRun a b l A y ≤ A z + fare a b l z y := by
  have h1 := oldRun_mono a b l (le_startAt hab hA z) y
  rwa [oldRun_startAt, add_comm] at h1

theorem fare_append_le (hab : 0 ≤ a + b) (l₁ l₂ : List (↥s ⊕ Fin m)) (z q y : ℤ) :
    fare a b (l₁ ++ l₂) z y ≤ fare a b l₁ z q + fare a b l₂ q y := by
  have h1 : fare a b (l₁ ++ l₂) z y = oldRun a b l₂ (fare a b l₁ z) y :=
    congrFun (oldRun_append a b l₁ l₂ (startAt a b z 0)) y
  rw [h1]
  exact oldRun_le_fare hab (fair_fare hab l₁ z) l₂ q y

/-- A ring at `z` costs at most one if the way waits, and nothing if it steps away. -/
theorem fare_cons_le (hab : 0 ≤ a + b) (k : ↥s ⊕ Fin m) (l : List (↥s ⊕ Fin m)) (q z y : ℤ) :
    fare a b (k :: l) q y ≤ oldMove a b k (startAt a b q 0) z + fare a b l z y :=
  oldRun_le_fare hab (Fair.oldMove (fair_startAt hab q 0) k) l z y

/-- **There is a best way.** -/
theorem exists_fare (hab : 0 ≤ a + b) (l : List (↥s ⊕ Fin m)) (y : ℤ) :
    ∀ {A : ℤ → ℝ}, Fair a b A → ∃ z, A z + fare a b l z y = oldRun a b l A y := by
  induction l with
  | nil => exact fun _ ↦ ⟨y, by rw [fare_nil_self, add_zero]; rfl⟩
  | cons k l ih =>
    intro A hA
    obtain ⟨z, hz⟩ := ih (Fair.oldMove hA k)
    -- a place from which one gets to `z` through the ring `k` at the least price
    obtain ⟨q, hq⟩ : ∃ q, A q + oldMove a b k (startAt a b q 0) z ≤ oldMove a b k A z := by
      rcases k with i | j
      · change ∃ q, A q + pay a b i (startAt a b q 0) z ≤ pay a b i A z
        rcases eq_or_ne z i with hzi | hzi
        · rw [hzi, pay_same]
          rcases paid_cases a b i A with h | h | h
          · refine ⟨i, ?_⟩
            rw [h, pay_same]
            have h1 := paid_le_wait a b i (startAt a b i 0)
            rw [startAt_self] at h1
            linarith
          · refine ⟨(i : ℤ) - 1, ?_⟩
            rw [h, pay_same]
            have h1 := paid_le_right a b i (startAt a b ((i : ℤ) - 1) 0)
            rw [startAt_self] at h1
            linarith
          · refine ⟨(i : ℤ) + 1, ?_⟩
            rw [h, pay_same]
            have h1 := paid_le_left a b i (startAt a b ((i : ℤ) + 1) 0)
            rw [startAt_self] at h1
            linarith
        · refine ⟨z, ?_⟩
          rw [pay_of_ne a b hzi, pay_of_ne a b hzi, startAt_self, add_zero]
      · refine ⟨z, ?_⟩
        change A z + startAt a b z 0 z ≤ A z
        rw [startAt_self, add_zero]
    refine ⟨q, le_antisymm ?_ (oldRun_le_fare hab hA (k :: l) q y)⟩
    rw [oldRun_cons, ← hz]
    linarith [fare_cons_le hab k l q z y]

/-! ### Two families meet -/

/-- Both families, with the prices `A` and `B` before the rings `l`, have a best way to `y` that is
at `z` before these rings. -/
def Meets (a b : ℝ) (A B : ℤ → ℝ) (l : List (↥s ⊕ Fin m)) (z y : ℤ) : Prop :=
  A z + fare a b l z y = oldRun a b l A y ∧ B z + fare a b l z y = oldRun a b l B y

theorem Meets.symm (h : Meets a b A B l z y) : Meets a b B A l z y :=
  ⟨h.2, h.1⟩

/-- Where both families have a best way, the difference of their prices is that at the end. -/
theorem Meets.sub_eq (h : Meets a b A B l z y) :
    A z - B z = oldRun a b l A y - oldRun a b l B y := by
  linarith [h.1, h.2]

/-- **The best way of the second family.**  If the families meet at `z` after the rings `l₁`, but
nowhere before them, then the second one comes from places where the first one is dearer. -/
theorem Meets.second_lt (hab : 0 ≤ a + b) (hA : Fair a b A) (hB : Fair a b B)
    (h : Meets a b (oldRun a b l₁ A) (oldRun a b l₁ B) l₂ z y)
    (hn : ∀ q, ¬ Meets a b A B (l₁ ++ l₂) q y) {q : ℤ}
    (hq : B q + fare a b l₁ q z = oldRun a b l₁ B z) :
    oldRun a b l₁ A z - oldRun a b l₁ B z < A q - B q := by
  have h1 := oldRun_le_fare hab hA l₁ q z
  refine lt_of_le_of_ne (by linarith) fun h2 ↦ hn q ?_
  have h3 := fare_append_le hab l₁ l₂ q z y
  have h4 := oldRun_le_fare hab hA (l₁ ++ l₂) q y
  have h5 := oldRun_le_fare hab hB (l₁ ++ l₂) q y
  have h6 := h.1
  have h7 := h.2
  rw [← oldRun_append] at h6 h7
  exact ⟨le_antisymm (by linarith) h4, le_antisymm (by linarith) h5⟩

/-- **The best way of the first family.** -/
theorem Meets.first_lt (hab : 0 ≤ a + b) (hA : Fair a b A) (hB : Fair a b B)
    (h : Meets a b (oldRun a b l₁ A) (oldRun a b l₁ B) l₂ z y)
    (hn : ∀ q, ¬ Meets a b A B (l₁ ++ l₂) q y) {q : ℤ}
    (hq : A q + fare a b l₁ q z = oldRun a b l₁ A z) :
    A q - B q < oldRun a b l₁ A z - oldRun a b l₁ B z := by
  have h1 := h.symm.second_lt hab hB hA (fun q h2 ↦ hn q h2.symm) hq
  linarith

/-- The way through one ring at `z` comes from `z` or from a neighbour of `z`. -/
theorem exists_fare_near (hab : 0 ≤ a + b) (hB : Fair a b B) (i : ↥s) :
    ∃ q : ℤ, (i : ℤ) - 1 ≤ q ∧ q ≤ i + 1 ∧
      B q + fare a b [(Sum.inl i : ↥s ⊕ Fin m)] q i = pay a b i B i := by
  have h0 : ∀ q : ℤ, pay a b i B i ≤ B q + fare a b [(Sum.inl i : ↥s ⊕ Fin m)] q i := fun q ↦
    oldRun_le_fare hab hB [(Sum.inl i : ↥s ⊕ Fin m)] q i
  have h1 : ∀ q : ℤ, fare a b [(Sum.inl i : ↥s ⊕ Fin m)] q i = paid a b i (startAt a b q 0) :=
    fun q ↦ pay_same a b i (startAt a b q 0)
  rcases paid_cases a b i B with h | h | h
  · refine ⟨i, by omega, by omega, le_antisymm ?_ (h0 i)⟩
    have h2 := paid_le_wait a b i (startAt a b i 0)
    rw [startAt_self] at h2
    rw [h1, pay_same, h]
    linarith
  · refine ⟨(i : ℤ) - 1, by omega, by omega, le_antisymm ?_ (h0 ((i : ℤ) - 1))⟩
    have h2 := paid_le_right a b i (startAt a b ((i : ℤ) - 1) 0)
    rw [startAt_self] at h2
    rw [h1, pay_same, h]
    linarith
  · refine ⟨(i : ℤ) + 1, by omega, by omega, le_antisymm ?_ (h0 ((i : ℤ) + 1))⟩
    have h2 := paid_le_left a b i (startAt a b ((i : ℤ) + 1) 0)
    rw [startAt_self] at h2
    rw [h1, pay_same, h]
    linarith

/-- **The place where the families meet first is the border between them.**  It is the place that
rings at this moment, to its right the second family is cheaper, and to its left the first one. -/
theorem Meets.last_ring (hab : 0 ≤ a + b) (hA : Fair a b A) (hB : Fair a b B)
    (hAB : Monotone fun q ↦ A q - B q) {k : ↥s ⊕ Fin m}
    (h : Meets a b (oldMove a b k A) (oldMove a b k B) l z y)
    (hn : ∀ q, ¬ Meets a b A B (k :: l) q y) :
    (∃ i : ↥s, k = Sum.inl i ∧ (i : ℤ) = z) ∧
      oldMove a b k A z - oldMove a b k B z <
        oldMove a b k A (z + 1) - oldMove a b k B (z + 1) ∧
      oldMove a b k A (z - 1) - oldMove a b k B (z - 1) <
        oldMove a b k A z - oldMove a b k B z := by
  -- otherwise they would have met at `z` before this ring
  have hz : ∃ i : ↥s, k = Sum.inl i ∧ (i : ℤ) = z := by
    by_contra h1
    have h2 : ∀ C : ℤ → ℝ, oldMove a b k C z = C z := by
      intro C
      rcases k with i | j
      · have h3 : z ≠ i := fun h3 ↦ h1 ⟨i, rfl, h3.symm⟩
        exact pay_of_ne a b h3 C
      · rfl
    have h3 : fare a b (k :: l) z y ≤ fare a b l z y := by
      have h4 := fare_cons_le hab k l z z y
      rwa [h2, startAt_self, zero_add] at h4
    have h4 := oldRun_le_fare hab hA (k :: l) z y
    have h5 := oldRun_le_fare hab hB (k :: l) z y
    have h6 : A z + fare a b l z y = oldRun a b (k :: l) A y := by
      have h7 := h.1
      rwa [h2] at h7
    have h7 : B z + fare a b l z y = oldRun a b (k :: l) B y := by
      have h8 := h.2
      rwa [h2] at h8
    exact hn z ⟨le_antisymm (by linarith) h4, le_antisymm (by linarith) h5⟩
  refine ⟨hz, ?_⟩
  obtain ⟨i, rfl, rfl⟩ := hz
  have e1 : ∀ C : ℤ → ℝ, oldMove a b (Sum.inl i : ↥s ⊕ Fin m) C ((i : ℤ) + 1) = C ((i : ℤ) + 1) :=
    fun C ↦ pay_of_ne a b (by omega : (i : ℤ) + 1 ≠ i) C
  have e2 : ∀ C : ℤ → ℝ, oldMove a b (Sum.inl i : ↥s ⊕ Fin m) C ((i : ℤ) - 1) = C ((i : ℤ) - 1) :=
    fun C ↦ pay_of_ne a b (by omega : (i : ℤ) - 1 ≠ i) C
  have hm : Meets a b (oldRun a b [(Sum.inl i : ↥s ⊕ Fin m)] A)
      (oldRun a b [(Sum.inl i : ↥s ⊕ Fin m)] B) l i y := h
  rw [e1, e1, e2, e2]
  constructor
  · obtain ⟨q, _, hq, h1⟩ := exists_fare_near (m := m) hab hB i
    have h2 := hm.second_lt hab hA hB hn h1
    have h3 : A q - B q ≤ A ((i : ℤ) + 1) - B ((i : ℤ) + 1) := hAB hq
    exact lt_of_lt_of_le h2 h3
  · obtain ⟨q, hq, _, h1⟩ := exists_fare_near (m := m) hab hA i
    have h2 := hm.first_lt hab hA hB hn h1
    have h3 : A ((i : ℤ) - 1) - B ((i : ℤ) - 1) ≤ A q - B q := hAB hq
    exact lt_of_le_of_lt h3 h2

end KExclusionFlux.KExclusion.Noisy
