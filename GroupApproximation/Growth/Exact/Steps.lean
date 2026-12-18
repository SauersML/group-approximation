import GroupApproximation.Growth.Exact.StepsStatement
import GroupApproximation.Growth.Rings.Semigroup

/-!
# The mean height as a function of the steps of the start: proofs

It is enough to look at one ring of the two clocks at one site (`Bent.step`). A move commutes with
the union and the intersection of two sets, except if the two starts are crossed there: down, up
in one and up, down in the other. Then the union and the intersection do not move at all.
Submodularity before the ring, used once for the two starts and once for the two starts with the
steps exchanged, covers the rate `c` of both clocks, and the remaining rate one is covered by
order.
-/

set_option autoImplicit false

open Finset
open scoped Nat

namespace GroupApproximation.Growth.Exact

variable {A B : Finset ℕ} {j x : ℕ}

/-! ### The two moves -/

theorem mem_rise_left : j ∈ rise j A ↔ j ∈ A ∨ j + 1 ∈ A := by
  unfold rise
  split_ifs with h
  · exact iff_of_true (mem_insert_self _ _) (Or.inr h.2)
  · refine ⟨Or.inl, fun h1 ↦ h1.elim id fun h2 ↦ ?_⟩
    by_contra h3
    exact h ⟨h3, h2⟩

theorem mem_rise_right : j + 1 ∈ rise j A ↔ j ∈ A ∧ j + 1 ∈ A := by
  unfold rise
  split_ifs with h
  · refine iff_of_false (fun h1 ↦ ?_) fun h1 ↦ h.1 h1.1
    rcases mem_insert.1 h1 with h2 | h2
    · exact (Nat.lt_add_one j).ne' h2
    · exact (mem_erase.1 h2).1 rfl
  · refine ⟨fun h2 ↦ ⟨?_, h2⟩, fun h1 ↦ h1.2⟩
    by_contra h3
    exact h ⟨h3, h2⟩

theorem mem_rise_of_ne (h1 : x ≠ j) (h2 : x ≠ j + 1) : x ∈ rise j A ↔ x ∈ A := by
  unfold rise
  split_ifs with h
  · rw [mem_insert, mem_erase]
    exact ⟨fun e ↦ e.elim (fun e ↦ absurd e h1) fun e ↦ e.2, fun e ↦ Or.inr ⟨h2, e⟩⟩
  · exact Iff.rfl

theorem mem_fall_left : j ∈ fall j A ↔ j ∈ A ∧ j + 1 ∈ A := by
  unfold fall
  split_ifs with h
  · refine iff_of_false (fun h1 ↦ ?_) fun h1 ↦ h.2 h1.2
    rcases mem_insert.1 h1 with h2 | h2
    · exact (Nat.lt_add_one j).ne h2
    · exact (mem_erase.1 h2).1 rfl
  · refine ⟨fun h2 ↦ ⟨h2, ?_⟩, fun h1 ↦ h1.1⟩
    by_contra h3
    exact h ⟨h2, h3⟩

theorem mem_fall_right : j + 1 ∈ fall j A ↔ j ∈ A ∨ j + 1 ∈ A := by
  unfold fall
  split_ifs with h
  · exact iff_of_true (mem_insert_self _ _) (Or.inl h.1)
  · refine ⟨Or.inr, fun h1 ↦ h1.elim (fun h2 ↦ ?_) id⟩
    by_contra h3
    exact h ⟨h2, h3⟩

theorem mem_fall_of_ne (h1 : x ≠ j) (h2 : x ≠ j + 1) : x ∈ fall j A ↔ x ∈ A := by
  unfold fall
  split_ifs with h
  · rw [mem_insert, mem_erase]
    exact ⟨fun e ↦ e.elim (fun e ↦ absurd e h2) fun e ↦ e.2, fun e ↦ Or.inr ⟨h1, e⟩⟩
  · exact Iff.rfl

/-- Two sets are equal if they agree at `j`, at `j + 1` and everywhere else. -/
theorem ext_pair (j : ℕ) (h1 : j ∈ A ↔ j ∈ B) (h2 : j + 1 ∈ A ↔ j + 1 ∈ B)
    (h3 : ∀ x, x ≠ j → x ≠ j + 1 → (x ∈ A ↔ x ∈ B)) : A = B := by
  ext x
  rcases eq_or_ne x j with e | e
  · rw [e]
    exact h1
  · rcases eq_or_ne x (j + 1) with e' | e'
    · rw [e']
      exact h2
    · exact h3 x e e'

/-! ### Heights -/

theorem ahead_zero (A : Finset ℕ) : ahead A 0 = 0 :=
  sum_range_zero _

theorem ahead_succ (A : Finset ℕ) (x : ℕ) :
    ahead A (x + 1) = ahead A x + if x ∈ A then 1 else 0 :=
  sum_range_succ _ _

theorem ahead_le (A : Finset ℕ) (x : ℕ) : ahead A x ≤ x := by
  induction x with
  | zero => exact (ahead_zero A).le
  | succ x ih =>
    rw [ahead_succ]
    split_ifs <;> omega

theorem ahead_rise (j : ℕ) (A : Finset ℕ) (x : ℕ) : ahead (rise j A) x =
    if x = j + 1 then min (ahead A j + 1) (ahead A (j + 1 + 1)) else ahead A x := by
  have h1 := ahead_succ A j
  have h2 := ahead_succ A (j + 1)
  induction x with
  | zero => rw [ahead_zero, ahead_zero, if_neg (Nat.succ_ne_zero j).symm]
  | succ x ih =>
    rw [ahead_succ (rise j A) x, ih]
    by_cases hx : x = j
    · rw [hx, if_neg (Nat.lt_add_one j).ne, if_pos rfl]
      by_cases ha : j ∈ A
      · rw [if_pos (mem_rise_left.2 (Or.inl ha))]
        rw [if_pos ha] at h1
        omega
      · rw [if_neg ha] at h1
        by_cases hb : j + 1 ∈ A
        · rw [if_pos (mem_rise_left.2 (Or.inr hb))]
          rw [if_pos hb] at h2
          omega
        · rw [if_neg fun h ↦ (mem_rise_left.1 h).elim ha hb]
          rw [if_neg hb] at h2
          omega
    · have hx1 : ¬ x + 1 = j + 1 := fun h ↦ hx (Nat.add_right_cancel h)
      by_cases hx2 : x = j + 1
      · rw [if_neg hx1, hx2, if_pos rfl]
        by_cases ha : j ∈ A
        · rw [if_pos ha] at h1
          by_cases hb : j + 1 ∈ A
          · rw [if_pos (mem_rise_right.2 ⟨ha, hb⟩)]
            rw [if_pos hb] at h2
            omega
          · rw [if_neg fun h ↦ hb (mem_rise_right.1 h).2]
            rw [if_neg hb] at h2
            omega
        · rw [if_neg fun h ↦ ha (mem_rise_right.1 h).1]
          rw [if_neg ha] at h1
          split_ifs at h2 <;> omega
      · rw [if_neg hx2, if_neg hx1, ahead_succ A x]
        simp only [mem_rise_of_ne hx hx2]

theorem ahead_fall (j : ℕ) (A : Finset ℕ) (x : ℕ) : ahead (fall j A) x =
    if x = j + 1 then max (ahead A j) (ahead A (j + 1 + 1) - 1) else ahead A x := by
  have h1 := ahead_succ A j
  have h2 := ahead_succ A (j + 1)
  induction x with
  | zero => rw [ahead_zero, ahead_zero, if_neg (Nat.succ_ne_zero j).symm]
  | succ x ih =>
    rw [ahead_succ (fall j A) x, ih]
    by_cases hx : x = j
    · rw [hx, if_neg (Nat.lt_add_one j).ne, if_pos rfl]
      by_cases ha : j ∈ A
      · rw [if_pos ha] at h1
        by_cases hb : j + 1 ∈ A
        · rw [if_pos (mem_fall_left.2 ⟨ha, hb⟩)]
          rw [if_pos hb] at h2
          omega
        · rw [if_neg fun h ↦ hb (mem_fall_left.1 h).2]
          rw [if_neg hb] at h2
          omega
      · rw [if_neg fun h ↦ ha (mem_fall_left.1 h).1]
        rw [if_neg ha] at h1
        split_ifs at h2 <;> omega
    · have hx1 : ¬ x + 1 = j + 1 := fun h ↦ hx (Nat.add_right_cancel h)
      by_cases hx2 : x = j + 1
      · rw [if_neg hx1, hx2, if_pos rfl]
        by_cases ha : j ∈ A
        · rw [if_pos (mem_fall_right.2 (Or.inl ha))]
          rw [if_pos ha] at h1
          split_ifs at h2 <;> omega
        · rw [if_neg ha] at h1
          by_cases hb : j + 1 ∈ A
          · rw [if_pos (mem_fall_right.2 (Or.inr hb))]
            rw [if_pos hb] at h2
            omega
          · rw [if_neg fun h ↦ (mem_fall_right.1 h).elim ha hb]
            rw [if_neg hb] at h2
            omega
      · rw [if_neg hx2, if_neg hx1, ahead_succ A x]
        simp only [mem_fall_of_ne hx hx2]

theorem ahead_rise_mono (h : ∀ x, ahead A x ≤ ahead B x) (j x : ℕ) :
    ahead (rise j A) x ≤ ahead (rise j B) x := by
  rw [ahead_rise, ahead_rise]
  split_ifs
  · exact min_le_min (Nat.add_le_add_right (h j) 1) (h _)
  · exact h x

theorem ahead_fall_mono (h : ∀ x, ahead A x ≤ ahead B x) (j x : ℕ) :
    ahead (fall j A) x ≤ ahead (fall j B) x := by
  rw [ahead_fall, ahead_fall]
  split_ifs
  · exact max_le_max (h j) (Nat.sub_le_sub_right (h _) 1)
  · exact h x

theorem ahead_le_rise (j : ℕ) (A : Finset ℕ) (x : ℕ) : ahead A x ≤ ahead (rise j A) x := by
  have h1 := ahead_succ A j
  have h2 := ahead_succ A (j + 1)
  rw [ahead_rise]
  by_cases hx : x = j + 1
  · rw [if_pos hx, hx]
    split_ifs at h1 h2 <;> omega
  · rw [if_neg hx]

/-! ### One ring -/

/-- At the sites `j`, `j + 1`, `j + 2` the start `A` goes up and down, and `B` goes down and up. -/
def Crossed (j : ℕ) (A B : Finset ℕ) : Prop :=
  j ∈ A ∧ j + 1 ∉ A ∧ j ∉ B ∧ j + 1 ∈ B

theorem rise_union (h1 : ¬ Crossed j A B) (h2 : ¬ Crossed j B A) :
    rise j (A ∪ B) = rise j A ∪ rise j B := by
  unfold Crossed at h1 h2
  refine ext_pair j ?_ ?_ fun x hx hx' ↦ ?_
  · simp only [mem_union, mem_rise_left]
    tauto
  · simp only [mem_union, mem_rise_right]
    tauto
  · simp only [mem_union, mem_rise_of_ne hx hx']

theorem rise_inter (h1 : ¬ Crossed j A B) (h2 : ¬ Crossed j B A) :
    rise j (A ∩ B) = rise j A ∩ rise j B := by
  unfold Crossed at h1 h2
  refine ext_pair j ?_ ?_ fun x hx hx' ↦ ?_
  · simp only [mem_inter, mem_rise_left]
    tauto
  · simp only [mem_inter, mem_rise_right]
    tauto
  · simp only [mem_inter, mem_rise_of_ne hx hx']

theorem fall_union (h1 : ¬ Crossed j A B) (h2 : ¬ Crossed j B A) :
    fall j (A ∪ B) = fall j A ∪ fall j B := by
  unfold Crossed at h1 h2
  refine ext_pair j ?_ ?_ fun x hx hx' ↦ ?_
  · simp only [mem_union, mem_fall_left]
    tauto
  · simp only [mem_union, mem_fall_right]
    tauto
  · simp only [mem_union, mem_fall_of_ne hx hx']

theorem fall_inter (h1 : ¬ Crossed j A B) (h2 : ¬ Crossed j B A) :
    fall j (A ∩ B) = fall j A ∩ fall j B := by
  unfold Crossed at h1 h2
  refine ext_pair j ?_ ?_ fun x hx hx' ↦ ?_
  · simp only [mem_inter, mem_fall_left]
    tauto
  · simp only [mem_inter, mem_fall_right]
    tauto
  · simp only [mem_inter, mem_fall_of_ne hx hx']

variable {w : Finset ℕ → ℝ} {c : ℝ}

/-- The case of two crossed starts. -/
theorem Bent.crossed (hw : Bent w) (hc : 0 ≤ c) (h : Crossed j A B) :
    (1 + c) * w (rise j (A ∪ B)) + c * w (fall j (A ∪ B)) +
        ((1 + c) * w (rise j (A ∩ B)) + c * w (fall j (A ∩ B))) ≤
      (1 + c) * w (rise j A) + c * w (fall j A) + ((1 + c) * w (rise j B) + c * w (fall j B)) := by
  obtain ⟨a1, a2, b1, b2⟩ := h
  have u1 : rise j (A ∪ B) = A ∪ B := if_neg fun h ↦ h.1 (mem_union_left _ a1)
  have u2 : fall j (A ∪ B) = A ∪ B := if_neg fun h ↦ h.2 (mem_union_right _ b2)
  have i1 : rise j (A ∩ B) = A ∩ B := if_neg fun h ↦ a2 (mem_inter.1 h.2).1
  have i2 : fall j (A ∩ B) = A ∩ B := if_neg fun h ↦ b1 (mem_inter.1 h.1).2
  have r1 : rise j A = A := if_neg fun h ↦ h.1 a1
  have r2 : fall j B = B := if_neg fun h ↦ b1 h.1
  have s1 : fall j A ∪ rise j B = A ∪ B := by
    refine ext_pair j ?_ ?_ fun x hx hx' ↦ ?_
    · simp only [mem_union, mem_fall_left, mem_rise_left]
      tauto
    · simp only [mem_union, mem_fall_right, mem_rise_right]
      tauto
    · simp only [mem_union, mem_fall_of_ne hx hx', mem_rise_of_ne hx hx']
  have s2 : fall j A ∩ rise j B = A ∩ B := by
    refine ext_pair j ?_ ?_ fun x hx hx' ↦ ?_
    · simp only [mem_inter, mem_fall_left, mem_rise_left]
      tauto
    · simp only [mem_inter, mem_fall_right, mem_rise_right]
      tauto
    · simp only [mem_inter, mem_fall_of_ne hx hx', mem_rise_of_ne hx hx']
  have k1 := hw.sub A B
  have k2 := hw.sub (fall j A) (rise j B)
  have k3 := hw.mono B (rise j B) (ahead_le_rise j B)
  rw [s1, s2] at k2
  rw [u1, u2, i1, i2, r1, r2]
  have k4 := mul_le_mul_of_nonneg_left k1 hc
  have k5 := mul_le_mul_of_nonneg_left k2 hc
  linarith

theorem Bent.step_sub (hw : Bent w) (hc : 0 ≤ c) (j : ℕ) (A B : Finset ℕ) :
    (1 + c) * w (rise j (A ∪ B)) + c * w (fall j (A ∪ B)) +
        ((1 + c) * w (rise j (A ∩ B)) + c * w (fall j (A ∩ B))) ≤
      (1 + c) * w (rise j A) + c * w (fall j A) + ((1 + c) * w (rise j B) + c * w (fall j B)) := by
  have hc' : 0 ≤ 1 + c := by linarith
  by_cases h1 : Crossed j A B
  · exact hw.crossed hc h1
  by_cases h2 : Crossed j B A
  · have h := hw.crossed hc h2
    rw [union_comm B A, inter_comm B A] at h
    linarith
  have a := mul_le_mul_of_nonneg_left (hw.sub (rise j A) (rise j B)) hc'
  have b := mul_le_mul_of_nonneg_left (hw.sub (fall j A) (fall j B)) hc
  rw [rise_union h1 h2, rise_inter h1 h2, fall_union h1 h2, fall_inter h1 h2]
  linarith

/-- One ring of the two clocks at the site `j + 1` keeps the class. -/
theorem Bent.step (hw : Bent w) (hc : 0 ≤ c) (j : ℕ) :
    Bent fun A ↦ (1 + c) * w (rise j A) + c * w (fall j A) where
  mono A B h := add_le_add
    (mul_le_mul_of_nonneg_left (hw.mono _ _ (ahead_rise_mono h j)) (by linarith))
    (mul_le_mul_of_nonneg_left (hw.mono _ _ (ahead_fall_mono h j)) hc)
  sub A B := hw.step_sub hc j A B

/-! ### All rings -/

variable {J : Type} [Fintype J] {site : J → ℕ}

theorem once_exclusion (site : J → ℕ) (c : ℝ) (w : Finset ℕ → ℝ) (A : Finset ℕ) :
    (exclusion site c).once w A =
      ∑ i, ((1 + c) * w (rise (site i) A) + c * w (fall (site i) A)) := by
  rw [Rings.once_apply, Fintype.sum_sum_type, sum_add_distrib]
  rfl

theorem Bent.once (hw : Bent w) (hc : 0 ≤ c) : Bent ((exclusion site c).once w) where
  mono A B h := by
    rw [once_exclusion, once_exclusion]
    exact sum_le_sum fun i _ ↦ (hw.step hc (site i)).mono A B h
  sub A B := by
    rw [once_exclusion, once_exclusion, once_exclusion, once_exclusion, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ hw.step_sub hc (site i) A B

theorem Bent.once_pow (hw : Bent w) (hc : 0 ≤ c) (n : ℕ) :
    Bent (((exclusion site c).once ^ n) w) := by
  induction n with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ih.once hc

/-- See `StaysBent`. -/
theorem staysBent : StaysBent := by
  intro J _ site c t w hc ht hw hb
  have s := fun A ↦ Rings.hasSum_semi_once hw t A
  have p : 0 ≤ Real.exp (-(t * (exclusion site c).total)) := (Real.exp_pos _).le
  have q : ∀ n : ℕ, 0 ≤ t ^ n / (n ! : ℝ) := fun n ↦ by positivity
  refine ⟨fun A B h ↦ hasSum_le (fun n ↦ ?_) (s A) (s B), fun A B ↦
    hasSum_le (fun n ↦ ?_) ((s (A ∪ B)).add (s (A ∩ B))) ((s A).add (s B))⟩
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hb.once_pow hc n).mono A B h) (q n)) p
  · have k := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hb.once_pow (site := site) hc n).sub A B) (q n)) p
    simp only [mul_add] at k
    exact k

/-! ### The height -/

theorem ahead_union_add_inter (A B : Finset ℕ) (x : ℕ) :
    ahead (A ∪ B) x + ahead (A ∩ B) x = ahead A x + ahead B x := by
  unfold ahead
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [ha, hb]

theorem bent_height (x : ℕ) : Bent (height · x) where
  mono A B h := by
    have h1 : (ahead A x : ℝ) ≤ ahead B x := Nat.cast_le.2 (h x)
    unfold height
    linarith
  sub A B := by
    have h1 : (ahead (A ∪ B) x : ℝ) + ahead (A ∩ B) x = ahead A x + ahead B x := by
      exact_mod_cast ahead_union_add_inter A B x
    unfold height
    linarith

theorem abs_height_le (A : Finset ℕ) (x : ℕ) : |height A x| ≤ x := by
  have h1 : (ahead A x : ℝ) ≤ x := Nat.cast_le.2 (ahead_le A x)
  have h2 : (0 : ℝ) ≤ ahead A x := Nat.cast_nonneg _
  unfold height
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- See `MeanHeightBends`. -/
theorem meanHeightBends : MeanHeightBends := by
  intro J _ site c t x A B hc ht
  exact (staysBent site hc ht (Rings.tame_of_bounded fun A ↦ abs_height_le A x)
    (bent_height x)).sub A B

theorem mix_union (m : ℕ) (h : B ⊆ A) : mix m A B ∪ mix m B A = A := by
  ext k
  have h1 := @h k
  unfold mix
  simp only [mem_union, mem_filter]
  rcases lt_or_ge k m with hk | hk
  · have h2 := not_le.2 hk
    tauto
  · tauto

theorem mix_inter (m : ℕ) (h : B ⊆ A) : mix m A B ∩ mix m B A = B := by
  ext k
  have h1 := @h k
  unfold mix
  simp only [mem_inter, mem_union, mem_filter]
  rcases lt_or_ge k m with hk | hk
  · have h2 := not_le.2 hk
    tauto
  · have h2 := not_lt.2 hk
    tauto

/-- See `FourCorners`. -/
theorem fourCorners : FourCorners := by
  intro J _ site c t m x A B h hc ht
  have k := meanHeightBends site x (mix m A B) (mix m B A) hc ht
  rwa [mix_union m h, mix_inter m h] at k

end GroupApproximation.Growth.Exact
