/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Tilt
public import ColdIsingBox.Words.Lemma

/-!
# The true weight of a word

Section 6 of the paper on surfaces.  The words of duration `T` and displacement `Y` have the true
law, proportional to their weight times a density `rho`.

* `Kinds.variance_free`: `wordVar`, the variance of Lemma 5, is the variance under the law of the
  words with quiet ends, each with its weight.
* `Kinds.sum_replace_le` (estimate (10)): replacing the two ends of a word whose ends are slow by
  uniformly random words in signs hardly increases the true law.
* `Kinds.variance_true_le` (estimate (8) before the moves of the true step): the variance under the
  true law is bounded by the energy of the replacement of the ends, the energy of the local moves of
  Lemma 5, and the masses of the words which are not typical.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

attribute [local instance 2000] sumBEq optionBEq

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] {K : Kinds A}

/-! ## 1. Words and the numbers of their letters -/

theorem sum_count_mul (f : Bool ⊕ A → ℕ) (w : List (Bool ⊕ A)) :
    ∑ x, w.count x * f x = (w.map f).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, add_mul, sum_add_distrib, ih, List.map_cons, List.sum_cons,
      beq_iff_eq, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    exact add_comm _ _

theorem sum_count_mul_int (f : Bool ⊕ A → ℤ) (w : List (Bool ⊕ A)) :
    ∑ x, (w.count x : ℤ) * f x = (w.map f).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
      sum_add_distrib, ih, List.map_cons, List.sum_cons, beq_iff_eq, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true]
    exact add_comm _ _

theorem prod_pow_count (f : Bool ⊕ A → ℝ) (w : List (Bool ⊕ A)) :
    ∏ x, f x ^ w.count x = (w.map f).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, pow_add, prod_mul_distrib, ih, List.map_cons, List.prod_cons,
      beq_iff_eq, pow_ite, pow_one, pow_zero, prod_ite_eq, mem_univ, if_true]
    exact mul_comm _ _

theorem wdur_eq (w : List (Bool ⊕ A)) :
    K.wdur w = w.count (.inl true) + w.count (.inl false) + ∑ a, w.count (.inr a) * K.t a := by
  unfold wdur
  rw [← sum_count_mul, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [dur, mul_one]

theorem wdisp_eq (w : List (Bool ⊕ A)) :
    K.wdisp w = (w.count (.inl true) : ℤ) - w.count (.inl false)
      + ∑ a, (w.count (.inr a) : ℤ) * K.s a := by
  unfold wdisp
  rw [← sum_count_mul_int, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [disp, mul_one, mul_neg, ← sub_eq_add_neg]

theorem wwt_eq (w : List (Bool ⊕ A)) :
    K.wwt w = K.P ^ w.count (.inl true) * K.P ^ w.count (.inl false)
      * ∏ a, K.p a ^ w.count (.inr a) := by
  unfold wwt
  rw [← prod_pow_count, Fintype.prod_sum_type, Fintype.prod_bool]
  simp only [wt]

theorem wdur_append (v w : List (Bool ⊕ A)) : K.wdur (v ++ w) = K.wdur v + K.wdur w := by
  simp [wdur]

theorem wdisp_append (v w : List (Bool ⊕ A)) : K.wdisp (v ++ w) = K.wdisp v + K.wdisp w := by
  simp [wdisp]

theorem wwt_append (v w : List (Bool ⊕ A)) : K.wwt (v ++ w) = K.wwt v * K.wwt w := by
  simp [wwt]

theorem wdur_reverse (w : List (Bool ⊕ A)) : K.wdur w.reverse = K.wdur w := by
  simp [wdur, List.sum_reverse]

variable (h : K.Good)
include h

theorem length_le_wdur (w : List (Bool ⊕ A)) : w.length ≤ K.wdur w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have e : K.wdur (a :: w) = K.dur a + K.wdur w := by simp [wdur]
    have := dur_pos h a
    rw [e, List.length_cons]
    omega

theorem even_disp (x : Bool ⊕ A) : Even ((K.dur x : ℤ) + K.disp x) := by
  rcases x with b | a
  · cases b
    · exact ⟨0, by simp [disp, dur]⟩
    · exact ⟨1, by simp [disp, dur]⟩
  · exact h.even_ts a

theorem even_wdisp (w : List (Bool ⊕ A)) : Even ((K.wdur w : ℤ) + K.wdisp w) := by
  induction w with
  | nil => simp [wdur, wdisp]
  | cons a w ih =>
    have e : K.wdur (a :: w) = K.dur a + K.wdur w := by simp [wdur]
    have f : K.wdisp (a :: w) = K.disp a + K.wdisp w := by simp [wdisp]
    rw [e, f, Nat.cast_add, add_add_add_comm]
    exact (even_disp h a).add ih

omit h [DecidableEq A] in
/-- A slow word has `|disp| ≤ dur`. -/
theorem abs_le_of_slow {v : List (Bool ⊕ A)} (hv : 4 * |K.wdisp v| ≤ 3 * (K.wdur v : ℤ)) :
    |K.wdisp v| ≤ (K.wdur v : ℤ) := by
  linarith [abs_nonneg (K.wdisp v)]

theorem dur_le (x : Bool ⊕ A) : K.dur x ≤ 2 * K.l + 1 := by
  rcases x with b | a
  · exact Nat.le_add_left 1 _
  · have h1 := h.t_le a
    have h2 := h.w_le a
    change K.t a ≤ 2 * K.l + 1
    omega

/-! ## 2. The words of duration `T` -/

omit h in
/-- The words of duration `T` and displacement `Y`. -/
noncomputable def full (K : Kinds A) : Finset (List (Bool ⊕ A)) :=
  ((range (K.T + 1)).biUnion fun n ↦
    (univ : Finset (Fin n → Bool ⊕ A)).image List.ofFn).filter fun w ↦
      K.wdur w = K.T ∧ K.wdisp w = K.Y

theorem mem_full {w : List (Bool ⊕ A)} : w ∈ K.full ↔ K.wdur w = K.T ∧ K.wdisp w = K.Y := by
  unfold full
  rw [mem_filter, mem_biUnion]
  refine ⟨fun x ↦ x.2, fun x ↦ ⟨⟨w.length, mem_range.2 ?_, mem_image.2 ⟨fun i ↦ w[(i : ℕ)],
    mem_univ _, ?_⟩⟩, x⟩⟩
  · have := length_le_wdur h w
    omega
  · exact List.ofFn_getElem

/-- A word of the words with the numbers `n` has duration `T`, displacement `Y`, and weight given
by the numbers. -/
theorem of_mem_words {n : A → Fin (K.T + 1)} {w : List (Bool ⊕ A)} (hw : w ∈ K.words n) :
    K.wdur w = K.T ∧ K.wdisp w = K.Y ∧
      K.wwt w = (∏ a, K.p a ^ (n a : ℕ)) * K.P ^ (K.T - K.k₂ n).toNat := by
  obtain ⟨hf, hc, -⟩ := mem_words.1 hw
  have c1 : w.count (.inl true) = ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat := hc _
  have c2 : w.count (.inl false) = ((K.T - K.Y - K.k₂ n + K.k₃ n) / 2).toNat := hc _
  have c3 : ∀ a, w.count (.inr a) = (n a : ℕ) := fun a ↦ hc _
  have s := fits_signs h hf
  have k2 : (∑ a, (n a : ℕ) * K.t a : ℤ) = K.k₂ n := rfl
  have k3 : (∑ a, ((n a : ℕ) : ℤ) * K.s a) = K.k₃ n := rfl
  refine ⟨?_, ?_, ?_⟩
  · have e : (K.wdur w : ℤ) = K.T := by
      rw [wdur_eq, c1, c2]
      simp only [c3]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum]
      simp only [Nat.cast_mul]
      rw [k2, s]
      ring
    exact_mod_cast e
  · obtain ⟨-, h2, h3⟩ := hf
    obtain ⟨i, hi⟩ := h.even_TY
    obtain ⟨r, hr⟩ := even_k h n
    rw [wdisp_eq, c1, c2]
    simp only [c3]
    rw [k3, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3]
    omega
  · rw [wwt_eq, c1, c2]
    simp only [c3]
    rw [← pow_add, mul_comm]
    congr 2
    omega

/-- The words with quiet ends of duration `T` are those with some numbers of defects. -/
theorem mem_words_of_quiet {w : List (Bool ⊕ A)} (hd : K.wdur w = K.T) (hs : K.wdisp w = K.Y)
    (hq : K.Quiet w) : ∃ n : A → Fin (K.T + 1), w ∈ K.words n := by
  have len := length_le_wdur h w
  have lt : ∀ a : A, w.count (.inr a) < K.T + 1 := fun a ↦ by
    have := List.count_le_length (a := (Sum.inr a : Bool ⊕ A)) (l := w)
    omega
  set n : A → Fin (K.T + 1) := fun a ↦ ⟨w.count (.inr a), lt a⟩ with hn
  have k2 : K.k₂ n = ((∑ a, w.count (.inr a) * K.t a : ℕ) : ℤ) := by
    unfold k₂
    rw [Nat.cast_sum]
    exact sum_congr rfl fun a _ ↦ by rw [Nat.cast_mul]
  have k3 : K.k₃ n = ∑ a, (w.count (.inr a) : ℤ) * K.s a := rfl
  have d := wdur_eq (K := K) w
  have e := wdisp_eq (K := K) w
  rw [hd] at d
  rw [hs, ← k3] at e
  have u : (w.count (.inl true) : ℤ) = (K.T + K.Y - K.k₂ n - K.k₃ n) / 2 := by omega
  have v : (w.count (.inl false) : ℤ) = (K.T - K.Y - K.k₂ n + K.k₃ n) / 2 := by omega
  refine ⟨n, mem_words.2 ⟨⟨?_, ?_, ?_⟩, fun x ↦ ?_, hq⟩⟩
  · have key : K.k₂ n + 2 * K.l₁ ≤ K.T := by
      by_cases c : ∀ a, w.count (.inr a) = 0
      · have z : K.k₂ n = 0 := by
          rw [k2]
          simp [c]
        have := h.l₁_le
        omega
      · rw [not_forall] at c
        obtain ⟨a, ha⟩ := c
        have mem : (Sum.inr a : Bool ⊕ A) ∈ w := List.count_pos_iff.1 (Nat.pos_of_ne_zero ha)
        obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.1 mem
        have q := hq i a (by rw [List.getElem?_eq_getElem hi, ei])
        -- the signs of the two ends
        have ends : 2 * K.l₁ ≤ w.count (.inl true) + w.count (.inl false) := by
          have signs : ∀ z : List (Bool ⊕ A), (∀ x ∈ z, ∃ b, x = .inl b) →
              z.count (.inl true) + z.count (.inl false) = z.length := by
            intro z hz
            induction z with
            | nil => simp
            | cons x z ih =>
              obtain ⟨b, rfl⟩ := hz x List.mem_cons_self
              have := ih fun y hy ↦ hz y (List.mem_cons_of_mem _ hy)
              cases b <;> simp [List.count_cons] <;> omega
          have first : ∀ x ∈ w.take K.l₁, ∃ b, x = .inl b := by
            intro x hx
            obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hx
            rw [List.length_take] at hj
            rw [List.getElem_take] at ej
            cases x with
            | inl b => exact ⟨b, rfl⟩
            | inr a' =>
              have := hq j a' (by rw [List.getElem?_eq_getElem (by omega), ej])
              omega
          have last : ∀ x ∈ w.drop (w.length - K.l₁), ∃ b, x = .inl b := by
            intro x hx
            obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hx
            rw [List.length_drop] at hj
            rw [List.getElem_drop] at ej
            cases x with
            | inl b => exact ⟨b, rfl⟩
            | inr a' =>
              have := hq (w.length - K.l₁ + j) a'
                (by rw [List.getElem?_eq_getElem (by omega), ej])
              omega
          have split : w = w.take K.l₁ ++ (w.take (w.length - K.l₁)).drop K.l₁
              ++ w.drop (w.length - K.l₁) := by
            have a1 : (w.take (w.length - K.l₁)).take K.l₁ = w.take K.l₁ := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [← a1, List.take_append_drop, List.take_append_drop]
          have c1 := signs _ first
          have c2 := signs _ last
          rw [List.length_take] at c1
          rw [List.length_drop] at c2
          have t := congrArg (List.count (Sum.inl true : Bool ⊕ A)) split
          have f := congrArg (List.count (Sum.inl false : Bool ⊕ A)) split
          rw [List.count_append, List.count_append] at t f
          omega
        rw [k2]
        omega
    exact key
  · omega
  · omega
  · rcases x with b | a
    · cases b
      · rw [cnt_false]
        omega
      · rw [cnt_true]
        omega
    · rfl

/-! ## 3. The law of the words with quiet ends -/

omit h in
/-- The words with quiet ends and duration `T`. -/
noncomputable def free (K : Kinds A) : Finset (List (Bool ⊕ A)) := univ.biUnion K.words

theorem mem_free {w : List (Bool ⊕ A)} : w ∈ K.free ↔ w ∈ K.full ∧ K.Quiet w := by
  unfold free
  rw [mem_biUnion, mem_full h]
  constructor
  · rintro ⟨n, -, hw⟩
    have a := of_mem_words h hw
    exact ⟨⟨a.1, a.2.1⟩, (mem_words.1 hw).2.2⟩
  · rintro ⟨⟨a, b⟩, c⟩
    obtain ⟨n, hn⟩ := mem_words_of_quiet h a b c
    exact ⟨n, mem_univ _, hn⟩

/-- A sum over the words with quiet ends, by the numbers of defects. -/
theorem sum_free (f : List (Bool ⊕ A) → ℝ) :
    ∑ w ∈ K.free, K.wwt w * f w =
      ∑ n, K.exact n * ((∑ w ∈ K.words n, f w) / (K.words n).card) := by
  unfold free
  rw [sum_biUnion]
  · refine sum_congr rfl fun n _ ↦ ?_
    rw [sum_congr rfl fun w hw ↦ by rw [(of_mem_words h hw).2.2], ← mul_sum, exact_eq_card h n]
    rcases (K.words n).eq_empty_or_nonempty with e | e
    · simp [e]
    · have c : ((K.words n).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 e).ne'
      field_simp
  · intro n _ m _ nm
    rw [Function.onFun, disjoint_left]
    intro w hn hm
    refine nm (funext fun a ↦ Fin.ext ?_)
    have x : w.count (.inr a) = (n a : ℕ) := (mem_words.1 hn).2.1 _
    have y : w.count (.inr a) = (m a : ℕ) := (mem_words.1 hm).2.1 _
    omega

theorem sum_free_wwt : ∑ w ∈ K.free, K.wwt w = ∑ n, K.exact n := by
  have a := sum_free h fun _ ↦ 1
  simp only [mul_one, sum_const, nsmul_eq_mul] at a
  rw [a]
  refine sum_congr rfl fun n _ ↦ ?_
  rcases (K.words n).eq_empty_or_nonempty with e | e
  · rw [exact_eq_card h n, e]
    simp
  · have c : ((K.words n).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 e).ne'
    rw [div_self c, mul_one]

theorem sum_free_pos : 0 < ∑ w ∈ K.free, K.wwt w := by
  rw [sum_free_wwt h]
  exact (exact_none0_pos h).trans_le
    (single_le_sum (fun n _ ↦ exact_nonneg h n) (mem_univ K.none0))

/-- **The variance of Lemma 5** is the variance under the law of the words with quiet ends. -/
theorem variance_free (g : List (Bool ⊕ A) → ℝ) :
    K.wordVar g = ∑ w ∈ K.free, (K.wwt w / ∑ v ∈ K.free, K.wwt v) *
      (g w - ∑ v ∈ K.free, (K.wwt v / ∑ u ∈ K.free, K.wwt u) * g v) ^ 2 := by
  have Z := sum_free_wwt h
  have m : K.wordMean g = ∑ v ∈ K.free, (K.wwt v / ∑ u ∈ K.free, K.wwt u) * g v := by
    unfold wordMean law F
    simp only [div_mul_eq_mul_div]
    rw [← sum_div, ← sum_div, sum_free h g, Z]
  rw [← m]
  unfold wordVar law
  simp only [div_mul_eq_mul_div]
  rw [← sum_div, ← sum_div, sum_free h fun w ↦ (g w - K.wordMean g) ^ 2, Z]

/-! ## 4. Words in signs -/

omit h in
/-- The words with `k` signs up and `m` signs down. -/
def signWords (k m : ℕ) : Finset (List (Bool ⊕ A)) :=
  lists fun x ↦ Sum.elim (fun b ↦ cond b k m) (fun _ ↦ 0) x

omit h in
theorem signWords_spec {k m : ℕ} {w : List (Bool ⊕ A)} (hw : w ∈ signWords (A := A) k m) :
    K.wdur w = k + m ∧ K.wdisp w = (k : ℤ) - m ∧ K.wwt w = K.P ^ (k + m) ∧ w.length = k + m ∧
      ∀ x ∈ w, ∃ b, x = .inl b := by
  have c := mem_lists.1 hw
  have c1 : w.count (.inl true) = k := c _
  have c2 : w.count (.inl false) = m := c _
  have c3 : ∀ a, w.count (.inr a) = 0 := fun a ↦ c _
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [wdur_eq, c1, c2]
    simp [c3]
  · rw [wdisp_eq, c1, c2]
    simp [c3]
  · rw [wwt_eq, c1, c2, pow_add]
    simp [c3]
  · rw [length_of_mem_lists hw, Fintype.sum_sum_type, Fintype.sum_bool]
    simp
  · cases x with
    | inl b => exact ⟨b, rfl⟩
    | inr a => exact absurd (List.count_pos_iff.2 hx) (by rw [c3 a]; exact lt_irrefl 0)

omit h in
theorem card_signWords (k m : ℕ) : (signWords (A := A) k m).card = (k + m).choose k := by
  have a := card_lists_mul fun x : Bool ⊕ A ↦ Sum.elim (fun b ↦ cond b k m) (fun _ ↦ 0) x
  have s : ∑ x : Bool ⊕ A, Sum.elim (fun b ↦ cond b k m) (fun _ ↦ 0) x = k + m := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp
  have p : ∏ x : Bool ⊕ A, (Sum.elim (fun b ↦ cond b k m) (fun _ ↦ 0) x).factorial =
      k.factorial * m.factorial := by
    rw [Fintype.prod_sum_type, Fintype.prod_bool]
    simp
  rw [s, p] at a
  have b := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
  rw [Nat.add_sub_cancel_left, mul_assoc] at b
  exact Nat.eq_of_mul_eq_mul_right (mul_pos k.factorial_pos m.factorial_pos) (a.trans b.symm)

omit h in
/-- The words in signs with the duration and the displacement of `v`. -/
def block (K : Kinds A) (v : List (Bool ⊕ A)) : Finset (List (Bool ⊕ A)) :=
  signWords (((K.wdur v : ℤ) + K.wdisp v) / 2).toNat (((K.wdur v : ℤ) - K.wdisp v) / 2).toNat

theorem block_numbers (v : List (Bool ⊕ A)) (hv : |K.wdisp v| ≤ (K.wdur v : ℤ)) :
    (((((K.wdur v : ℤ) + K.wdisp v) / 2).toNat : ℕ) : ℤ) =
        ((K.wdur v : ℤ) + K.wdisp v) / 2 ∧
      (((((K.wdur v : ℤ) - K.wdisp v) / 2).toNat : ℕ) : ℤ) =
        ((K.wdur v : ℤ) - K.wdisp v) / 2 ∧
      (((K.wdur v : ℤ) + K.wdisp v) / 2).toNat + (((K.wdur v : ℤ) - K.wdisp v) / 2).toNat =
        K.wdur v := by
  obtain ⟨r, hr⟩ := even_wdisp h v
  have b := abs_le.1 hv
  have e1 : (((((K.wdur v : ℤ) + K.wdisp v) / 2).toNat : ℕ) : ℤ) =
      ((K.wdur v : ℤ) + K.wdisp v) / 2 := Int.toNat_of_nonneg (by omega)
  have e2 : (((((K.wdur v : ℤ) - K.wdisp v) / 2).toNat : ℕ) : ℤ) =
      ((K.wdur v : ℤ) - K.wdisp v) / 2 := Int.toNat_of_nonneg (by omega)
  exact ⟨e1, e2, by omega⟩

theorem block_spec {v w : List (Bool ⊕ A)} (hv : |K.wdisp v| ≤ (K.wdur v : ℤ))
    (hw : w ∈ K.block v) :
    K.wdur w = K.wdur v ∧ K.wdisp w = K.wdisp v ∧ K.wwt w = K.P ^ K.wdur v ∧
      w.length = K.wdur v ∧ ∀ x ∈ w, ∃ b, x = .inl b := by
  obtain ⟨e1, e2, e3⟩ := block_numbers h v hv
  obtain ⟨a, b, c, d, e⟩ := signWords_spec (K := K) hw
  rw [e3] at a c d
  refine ⟨a, ?_, c, d, e⟩
  obtain ⟨r, hr⟩ := even_wdisp h v
  rw [b, e1, e2]
  omega

theorem block_nonempty (v : List (Bool ⊕ A)) : (K.block v).Nonempty := by
  unfold block
  rw [← card_pos, card_signWords]
  exact Nat.choose_pos (Nat.le_add_right _ _)

/-! ## 5. The two ends of a word -/

omit h in
/-- The number of letters of the first part: it ends at the first time `≥ l₁`. -/
noncomputable def cut (K : Kinds A) (x : List (Bool ⊕ A)) : ℕ :=
  open Classical in
  if c : ∃ i, K.l₁ ≤ K.wdur (x.take i) then Nat.find c else 0

theorem cut_spec {x : List (Bool ⊕ A)} (hx : K.l₁ ≤ K.wdur x) :
    K.l₁ ≤ K.wdur (x.take (K.cut x)) ∧ K.wdur (x.take (K.cut x)) ≤ K.l₁ + 2 * K.l := by
  classical
  have c : ∃ i, K.l₁ ≤ K.wdur (x.take i) := ⟨x.length, by rwa [List.take_length]⟩
  have e : K.cut x = Nat.find c := dif_pos c
  rw [e]
  refine ⟨Nat.find_spec c, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find c) with z | z
  · rw [z]
    simp [wdur]
  obtain ⟨j, hj⟩ : ∃ j, Nat.find c = j + 1 := ⟨Nat.find c - 1, by omega⟩
  have low := Nat.find_min c (show j < Nat.find c by omega)
  rw [hj]
  rcases lt_or_ge j x.length with l | l
  · rw [List.take_succ_eq_append_getElem l, wdur_append]
    have d : K.wdur [x[j]] = K.dur x[j] := by simp [wdur]
    have := dur_le h x[j]
    omega
  · rw [List.take_of_length_le (by omega)]
    rw [List.take_of_length_le l] at low
    exact absurd hx low

omit h in
/-- The first part of a word. -/
noncomputable def pre (K : Kinds A) (x : List (Bool ⊕ A)) : List (Bool ⊕ A) := x.take (K.cut x)

omit h in
/-- The last part: it begins at the last time `≤ T - l₁`, among the letters after the first
part. -/
noncomputable def suf (K : Kinds A) (x : List (Bool ⊕ A)) : List (Bool ⊕ A) :=
  ((x.drop (K.cut x)).reverse.take (K.cut (x.drop (K.cut x)).reverse)).reverse

omit h in
/-- The part between them. -/
noncomputable def mid (K : Kinds A) (x : List (Bool ⊕ A)) : List (Bool ⊕ A) :=
  ((x.drop (K.cut x)).reverse.drop (K.cut (x.drop (K.cut x)).reverse)).reverse

omit h in
theorem pre_mid_suf (x : List (Bool ⊕ A)) : K.pre x ++ K.mid x ++ K.suf x = x := by
  unfold pre mid suf
  rw [List.append_assoc, ← List.reverse_append, List.take_append_drop, List.reverse_reverse,
    List.take_append_drop]

theorem ends_spec {x : List (Bool ⊕ A)} (hx : K.wdur x = K.T) :
    (K.l₁ ≤ K.wdur (K.pre x) ∧ K.wdur (K.pre x) ≤ K.l₁ + 2 * K.l) ∧
      K.l₁ ≤ K.wdur (K.suf x) ∧ K.wdur (K.suf x) ≤ K.l₁ + 2 * K.l := by
  have T := h.T_large
  have l := h.l_le
  have l1 := h.l₁_le
  have a := cut_spec h (x := x) (by omega)
  refine ⟨a, ?_⟩
  have split := wdur_append (K := K) (x.take (K.cut x)) (x.drop (K.cut x))
  rw [List.take_append_drop, hx] at split
  have b := cut_spec h (x := (x.drop (K.cut x)).reverse) (by rw [wdur_reverse]; omega)
  unfold suf
  rw [wdur_reverse]
  exact b

omit h in
/-- The ends are **slow**: their displacements are at most `3 / 4` of their durations. -/
def Slow (K : Kinds A) (x : List (Bool ⊕ A)) : Prop :=
  4 * |K.wdisp (K.pre x)| ≤ 3 * (K.wdur (K.pre x) : ℤ) ∧
    4 * |K.wdisp (K.suf x)| ≤ 3 * (K.wdur (K.suf x) : ℤ)

noncomputable instance (x : List (Bool ⊕ A)) : Decidable (K.Slow x) := inferInstanceAs (Decidable (_ ∧ _))

omit h in
/-- The pairs of words in signs which may replace the two ends of `x`. -/
noncomputable def pairs (K : Kinds A) (x : List (Bool ⊕ A)) :
    Finset (List (Bool ⊕ A) × List (Bool ⊕ A)) := K.block (K.pre x) ×ˢ K.block (K.suf x)

omit h in
/-- **Replace the two ends** of `x` by uniformly random words in signs. -/
noncomputable def ker (K : Kinds A) (x y : List (Bool ⊕ A)) : ℝ :=
  (((K.pairs x).filter fun p ↦ p.1 ++ K.mid x ++ p.2 = y).card : ℝ) / (K.pairs x).card

omit h in
theorem ker_nonneg (x y : List (Bool ⊕ A)) : 0 ≤ K.ker x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit h in
theorem of_ker_ne_zero {x y : List (Bool ⊕ A)} (hk : K.ker x y ≠ 0) :
    ∃ p ∈ K.pairs x, p.1 ++ K.mid x ++ p.2 = y := by
  unfold ker at hk
  by_contra c
  apply hk
  rw [filter_eq_empty_iff.2 fun p hp e ↦ c ⟨p, hp, e⟩]
  simp

/-- The new word has the same duration and displacement, and quiet ends. -/
theorem mem_free_of_ker {x y : List (Bool ⊕ A)} (hx : x ∈ K.full) (hsl : K.Slow x)
    (hk : K.ker x y ≠ 0) :
    y ∈ K.free := by
  obtain ⟨p, hp, rfl⟩ := of_ker_ne_zero hk
  obtain ⟨p1, p2⟩ := mem_product.1 hp
  obtain ⟨d1, s1, -, n1, g1⟩ := block_spec h (abs_le_of_slow hsl.1) p1
  obtain ⟨d2, s2, -, n2, g2⟩ := block_spec h (abs_le_of_slow hsl.2) p2
  obtain ⟨hd, hs⟩ := (mem_full h).1 hx
  obtain ⟨⟨a, -⟩, b, -⟩ := ends_spec h hd
  have x3 := pre_mid_suf (K := K) x
  refine (mem_free h).2 ⟨(mem_full h).2 ⟨?_, ?_⟩, fun i c hi ↦ ?_⟩
  · rw [← hd]
    conv_rhs => rw [← x3]
    simp only [wdur_append, d1, d2]
  · rw [← hs]
    conv_rhs => rw [← x3]
    simp only [wdisp_append, s1, s2]
  · have l1 : K.l₁ ≤ p.1.length := by omega
    have l2 : K.l₁ ≤ p.2.length := by omega
    have len : (p.1 ++ K.mid x ++ p.2).length = p.1.length + (K.mid x).length + p.2.length := by
      simp [List.length_append, Nat.add_assoc]
    have inner : p.1.length ≤ i ∧ i < p.1.length + (K.mid x).length := by
      constructor
      · by_contra c1
        rw [List.append_assoc, List.getElem?_append_left (by omega)] at hi
        obtain ⟨b', e⟩ := g1 _ (List.mem_of_getElem? hi)
        exact Sum.inr_ne_inl e
      · by_contra c2
        rw [List.getElem?_append_right (by rw [List.length_append]; omega)] at hi
        obtain ⟨b', e⟩ := g2 _ (List.mem_of_getElem? hi)
        exact Sum.inr_ne_inl e
    rw [len]
    omega

theorem sum_ker {x : List (Bool ⊕ A)} (hx : x ∈ K.full) (hsl : K.Slow x) : ∑ y ∈ K.free, K.ker x y = 1 := by
  have ne : (K.pairs x).Nonempty := (block_nonempty h _).product (block_nonempty h _)
  have c : ((K.pairs x).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ne).ne'
  have maps : ∀ p ∈ K.pairs x, p.1 ++ K.mid x ++ p.2 ∈ K.free := by
    intro p hp
    refine mem_free_of_ker h hx hsl ?_
    unfold ker
    refine div_ne_zero ?_ c
    rw [Ne, Nat.cast_eq_zero]
    have m : p ∈ (K.pairs x).filter (fun q ↦ q.1 ++ K.mid x ++ q.2 = p.1 ++ K.mid x ++ p.2) :=
      mem_filter.2 ⟨hp, rfl⟩
    exact (card_pos.2 ⟨p, m⟩).ne'
  unfold ker
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise maps, div_self c]

/-! ## 6. Estimate (10) -/

/-- The words which become `y` and have given durations of their ends weigh hardly more than
`y`, times the number of replacements. -/
theorem sum_glue_le {y : List (Bool ⊕ A)} {τ₁ τ₂ : ℕ} (X : Finset (List (Bool ⊕ A)))
    (hX : ∀ x ∈ X, K.Slow x ∧ K.ker x y ≠ 0 ∧ K.wdur (K.pre x) = τ₁ ∧ K.wdur (K.suf x) = τ₂) :
    ∑ x ∈ X, K.wwt x * K.ker x y ≤
      (τ₁ + 1) * Real.exp (τ₁ / 500) * ((τ₂ + 1) * Real.exp (τ₂ / 500)) * K.wwt y := by
  have R0 : 0 ≤ (τ₁ + 1 : ℝ) * Real.exp (τ₁ / 500) * ((τ₂ + 1) * Real.exp (τ₂ / 500)) * K.wwt y :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (Real.exp_pos _).le)) (wwt_nonneg h y)
  rcases X.eq_empty_or_nonempty with e | ⟨x₀, hx₀⟩
  · rw [e, sum_empty]
    exact R0
  -- the parts of `y`
  set y1 := y.take τ₁ with hy1
  set y2 := y.drop (y.length - τ₂) with hy2
  set z := (y.drop τ₁).take (y.length - τ₁ - τ₂) with hz
  have parts : ∀ x ∈ X, ∀ p ∈ K.pairs x, p.1 ++ K.mid x ++ p.2 = y →
      p.1 = y1 ∧ K.mid x = z ∧ p.2 = y2 := by
    intro x hx p hp e
    obtain ⟨-, -, t1, t2⟩ := hX x hx
    obtain ⟨p1, p2⟩ := mem_product.1 hp
    have sl := (hX x hx).1
    have n1 : p.1.length = τ₁ := (block_spec h (abs_le_of_slow sl.1) p1).2.2.2.1.trans t1
    have n2 : p.2.length = τ₂ := (block_spec h (abs_le_of_slow sl.2) p2).2.2.2.1.trans t2
    have len : y.length = τ₁ + (K.mid x).length + τ₂ := by
      rw [← e, List.length_append, List.length_append, n1, n2]
    have a : y1 = p.1 := by
      rw [hy1, ← e, List.append_assoc, List.take_append_of_le_length n1.ge,
        List.take_of_length_le n1.le]
    have b : y2 = p.2 := by
      have l : (p.1 ++ K.mid x).length = y.length - τ₂ := by
        rw [List.length_append, n1]
        omega
      rw [hy2, ← l, ← e, List.drop_left]
    have c : z = K.mid x := by
      have l : y.length - τ₁ - τ₂ = (K.mid x).length := by omega
      rw [hz, l, ← e, List.append_assoc, ← n1, List.drop_left, List.take_left]
    exact ⟨a.symm, c.symm, b.symm⟩
  have data : ∀ x ∈ X, ∃ p ∈ K.pairs x, p.1 ++ K.mid x ++ p.2 = y :=
    fun x hx ↦ of_ker_ne_zero (hX x hx).2.1
  obtain ⟨q, hq, eq⟩ := data x₀ hx₀
  obtain ⟨a1, -, a2⟩ := parts x₀ hx₀ q hq eq
  obtain ⟨s0, -, t10, t20⟩ := hX x₀ hx₀
  obtain ⟨q1, q2⟩ := mem_product.1 hq
  rw [a1] at q1
  rw [a2] at q2
  obtain ⟨d1, m1, w1, -, -⟩ := block_spec h (abs_le_of_slow s0.1) q1
  obtain ⟨d2, m2, w2, -, -⟩ := block_spec h (abs_le_of_slow s0.2) q2
  rw [t10] at d1 w1
  rw [t20] at d2 w2
  set k1 := (((K.wdur y1 : ℤ) + K.wdisp y1) / 2).toNat with hk1
  set j1 := (((K.wdur y1 : ℤ) - K.wdisp y1) / 2).toNat with hj1
  set k2 := (((K.wdur y2 : ℤ) + K.wdisp y2) / 2).toNat with hk2
  set j2 := (((K.wdur y2 : ℤ) - K.wdisp y2) / 2).toNat with hj2
  -- the numbers of signs are within a factor `7`
  have bal : ∀ v : List (Bool ⊕ A), 4 * |K.wdisp v| ≤ 3 * (K.wdur v : ℤ) →
      (((K.wdur v : ℤ) + K.wdisp v) / 2).toNat ≤
          7 * (((K.wdur v : ℤ) - K.wdisp v) / 2).toNat ∧
        (((K.wdur v : ℤ) - K.wdisp v) / 2).toNat ≤
          7 * (((K.wdur v : ℤ) + K.wdisp v) / 2).toNat := by
    intro v hv
    obtain ⟨e1, e2, e3⟩ := block_numbers h v (abs_le_of_slow hv)
    obtain ⟨r, hr⟩ := even_wdisp h v
    have l := le_abs_self (K.wdisp v)
    have l' := neg_le_abs (K.wdisp v)
    omega
  have slow1 : 4 * |K.wdisp y1| ≤ 3 * (K.wdur y1 : ℤ) := by
    rw [m1, d1, ← t10]
    exact s0.1
  have slow2 : 4 * |K.wdisp y2| ≤ 3 * (K.wdur y2 : ℤ) := by
    rw [m2, d2, ← t20]
    exact s0.2
  have v1 := abs_le_of_slow slow1
  have v2 := abs_le_of_slow slow2
  have n1 : k1 + j1 = τ₁ := (block_numbers h y1 v1).2.2.trans d1
  have n2 : k2 + j2 = τ₂ := (block_numbers h y2 v2).2.2.trans d2
  -- the words which may be the ends of the old word
  set V := X.image K.pre with hV
  set W := X.image K.suf with hW
  have boundV : ∑ v ∈ V, K.wwt v ≤
      (τ₁ + 1) * Real.exp (τ₁ / 500) * ((τ₁.choose k1 : ℝ) * K.P ^ τ₁) := by
    have key := sum_weight_le_binomial h (bal y1 slow1).1 (bal y1 slow1).2 V (fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      obtain ⟨p, hp, e⟩ := data x hx
      rw [(hX x hx).2.2.1]
      exact n1.symm) (fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      obtain ⟨p, hp, e⟩ := data x hx
      have b := block_spec h (abs_le_of_slow (hX x hx).1.1) (mem_product.1 hp).1
      rw [← b.2.1, (parts x hx p hp e).1]
      obtain ⟨e1, e2, -⟩ := block_numbers h y1 v1
      obtain ⟨r, hr⟩ := even_wdisp h y1
      omega)
    rw [n1] at key
    exact key
  have boundW : ∑ v ∈ W, K.wwt v ≤
      (τ₂ + 1) * Real.exp (τ₂ / 500) * ((τ₂.choose k2 : ℝ) * K.P ^ τ₂) := by
    have key := sum_weight_le_binomial h (bal y2 slow2).1 (bal y2 slow2).2 W (fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      rw [(hX x hx).2.2.2]
      exact n2.symm) (fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      obtain ⟨p, hp, e⟩ := data x hx
      have b := block_spec h (abs_le_of_slow (hX x hx).1.2) (mem_product.1 hp).2
      rw [← b.2.1, (parts x hx p hp e).2.2]
      obtain ⟨e1, e2, -⟩ := block_numbers h y2 v2
      obtain ⟨r, hr⟩ := even_wdisp h y2
      omega)
    rw [n2] at key
    exact key
  -- the number of replacements
  set N : ℝ := (τ₁.choose k1 : ℝ) * (τ₂.choose k2 : ℝ) with hN
  have c1 : (K.block y1).card = τ₁.choose k1 := by
    unfold block
    rw [← hk1, ← hj1, card_signWords, n1]
  have c2 : (K.block y2).card = τ₂.choose k2 := by
    unfold block
    rw [← hk2, ← hj2, card_signWords, n2]
  have Npos : 0 < N := by
    refine mul_pos ?_ ?_
    · exact_mod_cast c1 ▸ card_pos.2 (block_nonempty h y1)
    · exact_mod_cast c2 ▸ card_pos.2 (block_nonempty h y2)
  have each : ∀ x ∈ X, K.wwt x * K.ker x y ≤
      K.wwt (K.pre x) * K.wwt (K.suf x) * (K.wwt z / N) := by
    intro x hx
    obtain ⟨p, hp, e⟩ := data x hx
    obtain ⟨b1, b2, b3⟩ := parts x hx p hp e
    obtain ⟨p1, p2⟩ := mem_product.1 hp
    have card : ((K.pairs x).card : ℝ) = N := by
      have u1 : K.block (K.pre x) = K.block y1 := by
        have b := block_spec h (abs_le_of_slow (hX x hx).1.1) p1
        unfold block
        rw [← b.1, ← b.2.1, b1]
      have u2 : K.block (K.suf x) = K.block y2 := by
        have b := block_spec h (abs_le_of_slow (hX x hx).1.2) p2
        unfold block
        rw [← b.1, ← b.2.1, b3]
      unfold pairs
      rw [card_product, u1, u2, c1, c2, hN, Nat.cast_mul]
    have one : ((K.pairs x).filter fun p ↦ p.1 ++ K.mid x ++ p.2 = y).card ≤ 1 := by
      refine card_le_one.2 fun u hu v hv ↦ ?_
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      obtain ⟨x1, -, x2⟩ := parts x hx u hu1 hu2
      obtain ⟨y1', -, y2'⟩ := parts x hx v hv1 hv2
      exact Prod.ext (x1.trans y1'.symm) (x2.trans y2'.symm)
    have k : K.ker x y ≤ 1 / N := by
      unfold ker
      rw [card]
      exact div_le_div_of_nonneg_right (by exact_mod_cast one) Npos.le
    have wx : K.wwt x = K.wwt (K.pre x) * K.wwt (K.suf x) * K.wwt z := by
      conv_lhs => rw [← pre_mid_suf (K := K) x]
      rw [wwt_append, wwt_append, b2]
      ring
    refine (mul_le_mul_of_nonneg_left k (wwt_nonneg h x)).trans_eq ?_
    rw [wx]
    ring
  have inj : ∑ x ∈ X, K.wwt (K.pre x) * K.wwt (K.suf x) ≤
      (∑ v ∈ V, K.wwt v) * ∑ v ∈ W, K.wwt v := by
    rw [sum_mul_sum, ← sum_product']
    have i : Set.InjOn (fun x ↦ (K.pre x, K.suf x)) X := by
      intro a ha b hb e
      obtain ⟨p, hp, ep⟩ := data a ha
      obtain ⟨r, hr, er⟩ := data b hb
      have m : K.mid a = K.mid b := (parts a ha p hp ep).2.1.trans (parts b hb r hr er).2.1.symm
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← pre_mid_suf (K := K) a, ← pre_mid_suf (K := K) b, e1, e2, m]
    rw [← sum_image (f := fun q : List (Bool ⊕ A) × List (Bool ⊕ A) ↦ K.wwt q.1 * K.wwt q.2) i]
    refine sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun q _ _ ↦
      mul_nonneg (wwt_nonneg h _) (wwt_nonneg h _)
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
    exact mem_product.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  have wy : K.wwt y = K.P ^ τ₁ * K.wwt z * K.P ^ τ₂ := by
    conv_lhs => rw [← eq, a1, a2, (parts x₀ hx₀ q hq eq).2.1]
    rw [wwt_append, wwt_append, w1, w2]
  have z0 : 0 ≤ K.wwt z / N := div_nonneg (wwt_nonneg h z) Npos.le
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul]
  have prod := mul_le_mul boundV boundW (sum_nonneg fun v _ ↦ wwt_nonneg h v)
    (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (P_pos h).le _)))
  refine (mul_le_mul_of_nonneg_right (inj.trans prod) z0).trans_eq ?_
  have n0 := Npos.ne'
  have c10 : (τ₁.choose k1 : ℝ) ≠ 0 := left_ne_zero_of_mul n0
  have c20 : (τ₂.choose k2 : ℝ) ≠ 0 := right_ne_zero_of_mul n0
  rw [wy, hN]
  field_simp

/-- The constant of estimate (10). -/
noncomputable def B10 (K : Kinds A) : ℝ :=
  (2 * K.l + 1) ^ 2 * ((K.l₁ + 2 * K.l + 1) * Real.exp ((K.l₁ + 2 * K.l : ℕ) / 500)) ^ 2

/-- **Estimate (10)**: replacing slow ends by random signs hardly increases the weight. -/
theorem sum_replace_le (X : Finset (List (Bool ⊕ A))) {y : List (Bool ⊕ A)}
    (hX : ∀ x ∈ X, x ∈ K.full ∧ K.Slow x) :
    ∑ x ∈ X, K.wwt x * K.ker x y ≤ K.B10 * K.wwt y := by
  set Y := X.filter fun x ↦ K.ker x y ≠ 0 with hY
  have drop : ∑ x ∈ X, K.wwt x * K.ker x y = ∑ x ∈ Y, K.wwt x * K.ker x y := by
    rw [hY, sum_filter_of_ne fun x _ c ↦ right_ne_zero_of_mul c]
  set I := Icc K.l₁ (K.l₁ + 2 * K.l) with hI
  set f : List (Bool ⊕ A) → ℕ × ℕ := fun x ↦ (K.wdur (K.pre x), K.wdur (K.suf x)) with hf
  have maps : ∀ x ∈ Y, f x ∈ I ×ˢ I := by
    intro x hx
    have a := (hX x (mem_filter.1 hx).1).1
    have e := ends_spec h ((mem_full h).1 a).1
    exact mem_product.2 ⟨mem_Icc.2 e.1, mem_Icc.2 e.2⟩
  set C : ℝ := (K.l₁ + 2 * K.l + 1) * Real.exp ((K.l₁ + 2 * K.l : ℕ) / 500) with hC
  have C0 : 0 ≤ C := mul_nonneg (by positivity) (Real.exp_pos _).le
  have each : ∀ t ∈ I ×ˢ I, ∑ x ∈ Y with f x = t, K.wwt x * K.ker x y ≤ C ^ 2 * K.wwt y := by
    intro t ht
    obtain ⟨t1, t2⟩ := mem_product.1 ht
    have g := sum_glue_le h (y := y) (τ₁ := t.1) (τ₂ := t.2) (Y.filter fun x ↦ f x = t) (by
      intro x hx
      obtain ⟨a, b⟩ := mem_filter.1 hx
      obtain ⟨c, d⟩ := mem_filter.1 a
      exact ⟨(hX x c).2, d, congrArg Prod.fst b, congrArg Prod.snd b⟩)
    have mono : ∀ n ∈ I, (n + 1 : ℝ) * Real.exp (n / 500) ≤ C := by
      intro n hn
      have le : (n : ℝ) ≤ ((K.l₁ + 2 * K.l : ℕ) : ℝ) := by exact_mod_cast (mem_Icc.1 hn).2
      have le' : (n : ℝ) + 1 ≤ K.l₁ + 2 * K.l + 1 := by
        push_cast at le
        linarith
      exact mul_le_mul le' (Real.exp_le_exp.2 (div_le_div_of_nonneg_right le (by norm_num)))
        (Real.exp_pos _).le (by positivity)
    refine g.trans (mul_le_mul_of_nonneg_right ?_ (wwt_nonneg h y))
    rw [sq]
    exact mul_le_mul (mono _ t1) (mono _ t2) (mul_nonneg (by positivity) (Real.exp_pos _).le) C0
  rw [drop, ← sum_fiberwise_of_maps_to maps]
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul, card_product, hI, Nat.card_Icc]
  have e : K.l₁ + 2 * K.l + 1 - K.l₁ = 2 * K.l + 1 := by omega
  rw [e]
  unfold B10
  rw [← hC]
  push_cast
  exact le_of_eq (by ring)

/-! ## 7. The variance under the true law -/

omit h in
/-- The true law of the words of duration `T`, with the density `rho`. -/
noncomputable def trueLaw (K : Kinds A) (ρ : List (Bool ⊕ A) → ℝ) (x : ↥K.full) : ℝ :=
  K.wwt x.1 * ρ x.1 / ∑ y : ↥K.full, K.wwt y.1 * ρ y.1

omit h in
/-- The words with quiet ends, among all words of duration `T`. -/
noncomputable def quietSet (K : Kinds A) : Finset ↥K.full :=
  open Classical in univ.filter fun x ↦ K.Quiet x.1

theorem sum_full_free (f : List (Bool ⊕ A) → ℝ) :
    ∑ x : ↥K.full, (if x.1 ∈ K.free then f x.1 else 0) = ∑ w ∈ K.free, f w := by
  rw [sum_coe_sort K.full fun w ↦ if w ∈ K.free then f w else 0, sum_ite_mem,
    inter_eq_right.2 fun w hw ↦ ((mem_free h).1 hw).1]

theorem mem_quietSet {x : ↥K.full} : x ∈ K.quietSet ↔ x.1 ∈ K.free := by
  classical
  unfold quietSet
  rw [mem_filter, mem_free h]
  exact ⟨fun a ↦ ⟨x.2, a.2⟩, fun a ↦ ⟨mem_univ _, a.2⟩⟩

/-- **The true step** (section 6).  The variance under the true law is bounded by the energy of the
replacement of the ends, the energy of the local moves of Lemma 5 for the function cut off outside
the typical words `G`, and the masses of the words which are not typical.

The density `rho` is `e^b`-bounded on both sides on the typical words with quiet ends, it does not
decrease by more than `e^(-b)` when the slow ends of a typical word are replaced, the typical words
have slow ends, and they have at least half of the free mass. -/
theorem variance_true_le {ρ : List (Bool ⊕ A) → ℝ} (ρ0 : ∀ x ∈ K.full, 0 ≤ ρ x) {b : ℝ}
    (G : Finset (List (Bool ⊕ A))) (hslow : ∀ x ∈ G, K.Slow x)
    (hlo : ∀ x ∈ G, x ∈ K.free → Real.exp (-b) ≤ ρ x)
    (hhi : ∀ x ∈ G, x ∈ K.free → ρ x ≤ Real.exp b)
    (hrep : ∀ x ∈ G, x ∈ K.full → ∀ y, K.ker x y ≠ 0 → ρ x ≤ Real.exp b * ρ y)
    (hG : (∑ w ∈ K.free, K.wwt w) / 2 ≤ ∑ w ∈ K.free.filter (· ∈ G), K.wwt w)
    (h1 : Real.exp (1 - K.T / 250) ≤ 1 / 2)
    (h2 : (K.T + 1) ^ 2 * Real.exp (2 - 7 * K.T / 1000) ≤ 1 / 2)
    (g : List (Bool ⊕ A) → ℝ) (lo hi : ℝ) (hg : ∀ x, lo ≤ g x ∧ g x ≤ hi) :
    variance (K.trueLaw ρ) (fun x ↦ g x.1) ≤
      2 * (∑ x : ↥K.full, ∑ y : ↥K.full, K.trueLaw ρ x *
          (if x.1 ∈ G then K.ker x.1 y.1 else condLaw (K.trueLaw ρ) K.quietSet y) *
          (g x.1 - g y.1) ^ 2)
      + 2 * (K.B10 * Real.exp b + 1 / ∑ y ∈ K.quietSet, K.trueLaw ρ y)
        * (2 * Real.exp (2 * b) *
            (2000 * (K.T : ℝ) ^ 8 * 200 ^ K.l * K.wordEnergy (fun w ↦ if w ∈ G then g w else lo)
              + (4 * Real.exp (1 - K.T / 250)
                  + 2 * ((K.T + 1) ^ 2 * Real.exp (2 - 7 * K.T / 1000))) * (hi - lo) ^ 2)
          + (∑ x : ↥K.full with x.1 ∉ G, condLaw (K.trueLaw ρ) K.quietSet x) * (hi - lo) ^ 2) := by
  classical
  set π := K.trueLaw ρ with hπd
  set Q := K.quietSet with hQd
  set f : ↥K.full → ℝ := fun x ↦ g x.1 with hfd
  set Zf := ∑ w ∈ K.free, K.wwt w with hZf
  set Zt := ∑ y : ↥K.full, K.wwt y.1 * ρ y.1 with hZt
  have Zfpos : 0 < Zf := sum_free_pos h
  have wr0 : ∀ y : ↥K.full, 0 ≤ K.wwt y.1 * ρ y.1 := fun y ↦
    mul_nonneg (wwt_nonneg h _) (ρ0 _ y.2)
  -- a typical word with quiet ends
  have Gpos : 0 < ∑ w ∈ K.free.filter (· ∈ G), K.wwt w := lt_of_lt_of_le (by positivity) hG
  have typ : Real.exp (-b) * (∑ w ∈ K.free.filter (· ∈ G), K.wwt w) ≤
      ∑ y : ↥K.full, (if y.1 ∈ K.free then (if y.1 ∈ G then K.wwt y.1 * ρ y.1 else 0) else 0) := by
    rw [sum_full_free h fun w ↦ if w ∈ G then K.wwt w * ρ w else 0, ← sum_filter, mul_sum]
    refine sum_le_sum fun w hw ↦ ?_
    obtain ⟨a, c⟩ := mem_filter.1 hw
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hlo w c a) (wwt_nonneg h w)
  set ZQ := ∑ y ∈ Q, K.wwt y.1 * ρ y.1 with hZQ
  have typQ : Real.exp (-b) * (Zf / 2) ≤ ZQ := by
    refine (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le).trans (typ.trans ?_)
    have e : ZQ = ∑ y : ↥K.full, (if y ∈ Q then K.wwt y.1 * ρ y.1 else 0) := by
      rw [hZQ, sum_ite_mem, univ_inter]
    rw [e]
    refine sum_le_sum fun y _ ↦ ?_
    by_cases a : y.1 ∈ K.free
    · have m : y ∈ Q := (mem_quietSet h).2 a
      rw [if_pos a, if_pos m]
      split_ifs
      · exact le_rfl
      · exact wr0 y
    · have m : y ∉ Q := fun c ↦ a ((mem_quietSet h).1 c)
      rw [if_neg a, if_neg m]
  have ZQpos : 0 < ZQ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (by positivity)) typQ
  have Ztpos : 0 < Zt := ZQpos.trans_le
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ wr0 y)
  have πv : ∀ x, π x = K.wwt x.1 * ρ x.1 / Zt := fun x ↦ rfl
  have πP : IsProbability π := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [πv]
      exact div_nonneg (wr0 x) Ztpos.le
    · rw [sum_congr rfl fun x _ ↦ πv x, ← sum_div, div_self Ztpos.ne']
  have πQ : ∑ y ∈ Q, π y = ZQ / Zt := by
    rw [sum_congr rfl fun x _ ↦ πv x, ← sum_div]
  have πQpos : 0 < ∑ y ∈ Q, π y := by
    rw [πQ]
    exact div_pos ZQpos Ztpos
  have νP := condLaw_isProbability πP πQpos
  have νv : ∀ x ∈ Q, condLaw π Q x = K.wwt x.1 * ρ x.1 / ZQ := by
    intro x hx
    unfold condLaw
    rw [if_pos hx, πQ, πv]
    have a := Ztpos.ne'
    have c := ZQpos.ne'
    field_simp
  -- the kernel
  set M : ↥K.full → ↥K.full → ℝ := fun x y ↦
    if x.1 ∈ G then K.ker x.1 y.1 else condLaw π Q y with hM
  have M0 : ∀ x y, 0 ≤ M x y := by
    intro x y
    rw [hM]
    dsimp only
    split_ifs
    · exact ker_nonneg _ _
    · exact νP.nonneg y
  have M1 : ∀ x, ∑ y, M x y = 1 := by
    intro x
    rw [hM]
    dsimp only
    split_ifs with c
    · have a : ∀ y : ↥K.full, K.ker x.1 y.1 =
          if y.1 ∈ K.free then K.ker x.1 y.1 else 0 := by
        intro y
        split_ifs with d
        · rfl
        · by_contra e
          exact d (mem_free_of_ker h x.2 (hslow _ c) e)
      rw [sum_congr rfl fun y _ ↦ a y, sum_full_free h fun w ↦ K.ker x.1 w, sum_ker h x.2 (hslow _ c)]
    · exact νP.sum_eq_one
  have MQ : ∀ x y, y ∉ Q → M x y = 0 := by
    intro x y hy
    rw [hM]
    dsimp only
    split_ifs with c
    · by_contra e
      exact hy ((mem_quietSet h).2 (mem_free_of_ker h x.2 (hslow _ c) e))
    · exact if_neg hy
  have B0 : 0 ≤ K.B10 := by
    unfold B10
    positivity
  set B := K.B10 * Real.exp b + 1 / ∑ y ∈ Q, π y with hB
  have B0' : 0 ≤ B := add_nonneg (mul_nonneg B0 (Real.exp_pos _).le)
    (div_nonneg zero_le_one πQpos.le)
  have MB : ∀ y, ∑ x, π x * M x y ≤ B * π y := by
    intro y
    have split : ∑ x, π x * M x y =
        (∑ x with x.1 ∈ G, π x * K.ker x.1 y.1) +
          ∑ x with x.1 ∉ G, π x * condLaw π Q y := by
      rw [← sum_filter_add_sum_filter_not univ fun x : ↥K.full ↦ x.1 ∈ G]
      congr 1
      · refine sum_congr rfl fun x hx ↦ ?_
        rw [hM]
        dsimp only
        rw [if_pos (mem_filter.1 hx).2]
      · refine sum_congr rfl fun x hx ↦ ?_
        rw [hM]
        dsimp only
        rw [if_neg (mem_filter.1 hx).2]
    have second : ∑ x with x.1 ∉ G, π x * condLaw π Q y ≤ 1 / (∑ z ∈ Q, π z) * π y := by
      rw [← sum_mul]
      have le1 : ∑ x with x.1 ∉ G, π x ≤ 1 := by
        rw [← πP.sum_eq_one]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ ↦ πP.nonneg x
      refine (mul_le_of_le_one_left (νP.nonneg y) le1).trans ?_
      unfold condLaw
      split_ifs
      · rw [one_div_mul_eq_div]
      · exact mul_nonneg (div_nonneg zero_le_one πQpos.le) (πP.nonneg y)
    have first : ∑ x with x.1 ∈ G, π x * K.ker x.1 y.1 ≤ K.B10 * Real.exp b * π y := by
      set X : Finset (List (Bool ⊕ A)) := K.full.filter (· ∈ G) with hX
      have key := sum_replace_le h X (y := y.1) fun x hx ↦
        ⟨(mem_filter.1 hx).1, hslow x (mem_filter.1 hx).2⟩
      have pt : ∀ x : ↥K.full, x.1 ∈ G → π x * K.ker x.1 y.1 ≤
          Real.exp b * ρ y.1 / Zt * (K.wwt x.1 * K.ker x.1 y.1) := by
        intro x hx
        by_cases c : K.ker x.1 y.1 = 0
        · rw [c, mul_zero, mul_zero, mul_zero]
        have r := hrep x.1 hx x.2 y.1 c
        have w := mul_le_mul_of_nonneg_left r
          (mul_nonneg (wwt_nonneg h x.1) (ker_nonneg (K := K) x.1 y.1))
        have d := div_le_div_of_nonneg_right w Ztpos.le
        rw [πv]
        refine le_trans (le_of_eq ?_) (d.trans_eq ?_) <;> ring
      refine (sum_le_sum fun x hx ↦ pt x (mem_filter.1 hx).2).trans ?_
      rw [← mul_sum]
      have e : ∑ x : ↥K.full with x.1 ∈ G, K.wwt x.1 * K.ker x.1 y.1 =
          ∑ x ∈ X, K.wwt x * K.ker x y.1 := by
        rw [hX, sum_filter, sum_filter]
        exact sum_coe_sort K.full fun w ↦ if w ∈ G then K.wwt w * K.ker w y.1 else 0
      rw [e]
      have c0 : 0 ≤ Real.exp b * ρ y.1 / Zt :=
        div_nonneg (mul_nonneg (Real.exp_pos _).le (ρ0 _ y.2)) Ztpos.le
      refine (mul_le_mul_of_nonneg_left key c0).trans_eq ?_
      rw [πv]
      ring
    rw [split, hB, add_mul]
    exact add_le_add first second
  have step1 := variance_le_of_replace πP M0 M1 MQ πQpos B0' MB f
  -- the typical words
  set R : ↥K.full → ℝ := fun x ↦ if x.1 ∈ K.free then K.wwt x.1 / Zf else 0 with hR
  have RP : IsProbability R := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [hR]
      dsimp only
      split_ifs
      · exact div_nonneg (wwt_nonneg h _) Zfpos.le
      · exact le_rfl
    · rw [hR, sum_full_free h fun w ↦ K.wwt w / Zf, ← sum_div, ← hZf, div_self Zfpos.ne']
  set G' : Finset ↥K.full := univ.filter fun x ↦ x.1 ∈ G ∧ x.1 ∈ K.free with hG'
  have dens : ∀ x ∈ G', condLaw π Q x ≤ 2 * Real.exp (2 * b) * R x := by
    intro x hx
    obtain ⟨-, a, c⟩ := mem_filter.1 hx
    have e : R x = K.wwt x.1 / Zf := if_pos c
    rw [νv x ((mem_quietSet h).2 c), e]
    have up := mul_le_mul_of_nonneg_left (hhi x.1 a c) (wwt_nonneg h x.1)
    refine (div_le_div_of_nonneg_right up ZQpos.le).trans ?_
    refine (div_le_div_of_nonneg_left (mul_nonneg (wwt_nonneg h _) (Real.exp_pos _).le)
      (mul_pos (Real.exp_pos _) (by positivity)) typQ).trans_eq ?_
    have two : Real.exp (2 * b) = Real.exp b * Real.exp b := by
      rw [← Real.exp_add, two_mul]
    rw [Real.exp_neg, two]
    have z := Zfpos.ne'
    have ex := (Real.exp_pos b).ne'
    field_simp
  have step2 := variance_le_of_typical νP RP G' (B := 2 * Real.exp (2 * b))
    (mul_nonneg zero_le_two (Real.exp_pos _).le) dens f lo hi fun x ↦ hg x.1
  -- the free words
  set gc : List (Bool ⊕ A) → ℝ := fun w ↦ if w ∈ G then g w else lo with hgc
  have vfree : variance R (fun x ↦ if x ∈ G' then f x else lo) ≤ K.wordVar gc := by
    have m := variance_free h gc
    rw [← hZf] at m
    set μ := ∑ v ∈ K.free, K.wwt v / Zf * gc v with hμ
    refine (variance_le_sum RP _ μ).trans (le_of_eq ?_)
    rw [m, ← sum_full_free h fun w ↦ K.wwt w / Zf * (gc w - μ) ^ 2]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hR]
    dsimp only
    split_ifs with c d e
    · have a : x.1 ∈ G := (mem_filter.1 d).2.1
      rw [hgc]
      dsimp only
      rw [if_pos a]
    · have a : x.1 ∉ G := fun a ↦ d (mem_filter.2 ⟨mem_univ _, a, c⟩)
      rw [hgc]
      dsimp only
      rw [if_neg a]
    all_goals rw [zero_mul]
  have words := variance_words_le h h1 h2 gc lo hi fun x ↦ by
    rw [hgc]
    dsimp only
    split_ifs
    · exact hg x
    · exact ⟨le_rfl, (hg x).1.trans (hg x).2⟩
  have rest : ∑ x ∈ G'ᶜ, condLaw π Q x ≤ ∑ x : ↥K.full with x.1 ∉ G, condLaw π Q x := by
    rw [sum_filter]
    have e : ∑ x ∈ G'ᶜ, condLaw π Q x =
        ∑ x : ↥K.full, if x ∈ G'ᶜ then condLaw π Q x else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [e]
    refine sum_le_sum fun x _ ↦ ?_
    by_cases a : x.1 ∈ G
    · rw [if_neg (not_not_intro a)]
      split_ifs with c
      · have d : x ∉ Q := by
          intro q
          exact (mem_compl.1 c) (mem_filter.2 ⟨mem_univ _, a, (mem_quietSet h).1 q⟩)
        exact (if_neg d).le
      · exact le_rfl
    · rw [if_pos a]
      split_ifs
      · exact le_rfl
      · exact νP.nonneg x
  have step3 : variance (condLaw π Q) f ≤
      2 * Real.exp (2 * b) *
          (2000 * (K.T : ℝ) ^ 8 * 200 ^ K.l * K.wordEnergy gc
            + (4 * Real.exp (1 - K.T / 250)
                + 2 * ((K.T + 1) ^ 2 * Real.exp (2 - 7 * K.T / 1000))) * (hi - lo) ^ 2)
        + (∑ x : ↥K.full with x.1 ∉ G, condLaw π Q x) * (hi - lo) ^ 2 := by
    refine step2.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right rest (sq_nonneg _)))
    exact mul_le_mul_of_nonneg_left (vfree.trans words)
      (mul_nonneg zero_le_two (Real.exp_pos _).le)
  exact step1.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left step3 (mul_nonneg zero_le_two B0')))

end Kinds

end ColdIsing.Words
