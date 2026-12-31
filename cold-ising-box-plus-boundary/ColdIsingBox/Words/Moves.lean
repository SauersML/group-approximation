/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Lists
public import ColdIsingBox.Words.LawFinal
public import ColdIsingBox.Words.Coupling

/-!
# From the numbers of defects to the words

Part (c) of Lemma 5 of the paper on surfaces. `Kinds.words n` are the words with `n a` defects of
kind `a` and quiet ends; their total weight is `Kinds.exact n`. The move `Kinds.repl` applies to a
defect of size `w` which is followed by the `2 w` signs `+ - + - ...`; it replaces these `2 w + 1`
letters by `2 w + t` signs with the same displacement. The paper takes the next `8 w` signs, any
with at least `w` of each kind, and a random word; a fixed pattern and a fixed word suffice, since
the pattern has probability at least `200 ^ (-w)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

attribute [local instance 2000] sumBEq optionBEq

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] {K : Kinds A}

/-- The numbers of the letters of the words with the numbers `n` of defects. -/
def cnt (K : Kinds A) (n : A → Fin (K.T + 1)) : Bool ⊕ A → ℕ
  | .inl true => ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat
  | .inl false => ((K.T - K.Y - K.k₂ n + K.k₃ n) / 2).toNat
  | .inr a => n a

theorem cnt_true (n : A → Fin (K.T + 1)) :
    K.cnt n (.inl true) = ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat := by
  unfold cnt
  rfl

theorem cnt_false (n : A → Fin (K.T + 1)) :
    K.cnt n (.inl false) = ((K.T - K.Y - K.k₂ n + K.k₃ n) / 2).toNat := by
  unfold cnt
  rfl

theorem cnt_inr (n : A → Fin (K.T + 1)) (a : A) : K.cnt n (.inr a) = n a := by
  unfold cnt
  rfl

/-- No defect among the first and last `l₁` letters. -/
def Quiet (K : Kinds A) (w : List (Bool ⊕ A)) : Prop :=
  ∀ i a, w[i]? = some (.inr a) → K.l₁ ≤ i ∧ i + K.l₁ < w.length

/-- The numbers for which there are words. -/
def Fits (K : Kinds A) (n : A → Fin (K.T + 1)) : Prop :=
  K.k₂ n + 2 * K.l₁ ≤ K.T ∧ 0 ≤ (K.T + K.Y - K.k₂ n - K.k₃ n) / 2 ∧
    0 ≤ (K.T - K.Y - K.k₂ n + K.k₃ n) / 2

instance (n : A → Fin (K.T + 1)) : Decidable (K.Fits n) := inferInstanceAs (Decidable (_ ∧ _))

open scoped Classical in
/-- The words with the numbers `n` of defects. -/
noncomputable def words (K : Kinds A) (n : A → Fin (K.T + 1)) : Finset (List (Bool ⊕ A)) :=
  if K.Fits n then (lists (K.cnt n)).filter K.Quiet else ∅

theorem mem_words {n : A → Fin (K.T + 1)} {w : List (Bool ⊕ A)} :
    w ∈ K.words n ↔ K.Fits n ∧ (∀ x, w.count x = K.cnt n x) ∧ K.Quiet w := by
  classical
  unfold words
  split_ifs with h
  · rw [mem_filter, mem_lists]
    exact (and_iff_right h).symm
  · simp [h]

/-- The signs `+ - + - ...`, `n` of each kind. -/
def alt : ℕ → List (Bool ⊕ A)
  | 0 => []
  | n + 1 => .inl true :: .inl false :: alt n

omit [Fintype A] [DecidableEq A] in
theorem length_alt (n : ℕ) : (alt n : List (Bool ⊕ A)).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [alt, List.length_cons, ih]; omega

omit [Fintype A] in
theorem count_alt (n : ℕ) (x : Bool ⊕ A) : (alt n : List (Bool ⊕ A)).count x =
    match x with
    | .inl _ => n
    | .inr _ => 0 := by
  induction n with
  | zero => rcases x with b | a <;> simp [alt]
  | succ n ih =>
    rcases x with (_ | _) | a <;> simp only [alt, List.count_cons, ih] <;> simp

omit [Fintype A] [DecidableEq A] in
theorem of_mem_alt {n : ℕ} {x : Bool ⊕ A} (hx : x ∈ (alt n : List (Bool ⊕ A))) :
    ∃ b, x = .inl b := by
  induction n with
  | zero => simp [alt] at hx
  | succ n ih =>
    simp only [alt, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ih hx

/-- The signs that replace a defect and the `2 w` signs after it. -/
def signsBlock (K : Kinds A) (a : A) : List (Bool ⊕ A) :=
  List.replicate (((2 * K.w a + K.t a : ℤ) + K.s a) / 2).toNat (.inl true) ++
    List.replicate (((2 * K.w a + K.t a : ℤ) - K.s a) / 2).toNat (.inl false)

/-- The place `i` carries a defect of kind `a` which can be replaced. -/
def Open (K : Kinds A) (w : List (Bool ⊕ A)) (i : ℕ) (a : A) : Prop :=
  alt (K.w a) <+: w.drop (i + 1)

instance (w : List (Bool ⊕ A)) (i : ℕ) (a : A) : Decidable (K.Open w i a) :=
  inferInstanceAs (Decidable (_ <+: _))

/-- Replace the defect at the place `i`, if there is one which can be replaced, by signs. -/
def repl (K : Kinds A) (i : ℕ) (w : List (Bool ⊕ A)) : List (Bool ⊕ A) :=
  match w[i]? with
  | some (.inr a) =>
    if K.Open w i a then w.take i ++ K.signsBlock a ++ w.drop (i + 1 + 2 * K.w a) else w
  | _ => w

theorem k₁_eq_sum (n : A → Fin (K.T + 1)) : K.k₁ n = ((∑ a, (n a : ℕ) : ℕ) : ℤ) := by
  unfold k₁
  push_cast
  rfl

theorem sum_cnt (n : A → Fin (K.T + 1)) : ∑ x, K.cnt n x =
    ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat + ((K.T - K.Y - K.k₂ n + K.k₃ n) / 2).toNat
      + ∑ a, (n a : ℕ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  rfl

variable (h : K.Good)
include h

theorem fits_signs {n : A → Fin (K.T + 1)} (hf : K.Fits n) :
    (((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat + ((K.T - K.Y - K.k₂ n + K.k₃ n) / 2).toNat : ℤ)
      = K.T - K.k₂ n := by
  obtain ⟨h1, h2, h3⟩ := hf
  obtain ⟨i, hi⟩ := h.even_TY
  obtain ⟨r, hr⟩ := even_k h n
  rw [Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3]
  omega

theorem length_words {n : A → Fin (K.T + 1)} {w : List (Bool ⊕ A)} (hw : w ∈ K.words n) :
    (w.length : ℤ) = K.T - K.k₂ n + K.k₁ n := by
  obtain ⟨hf, hc, -⟩ := mem_words.1 hw
  have e : w.length = ∑ x, K.cnt n x := by
    rw [← sum_count_eq w]
    exact sum_congr rfl fun x _ ↦ hc x
  rw [e, sum_cnt, k₁_eq_sum, ← fits_signs h hf]
  push_cast
  ring

theorem length_words_le {n : A → Fin (K.T + 1)} {w : List (Bool ⊕ A)} (hw : w ∈ K.words n) :
    w.length ≤ K.T := by
  have h1 := length_words h hw
  have h2 : K.k₁ n ≤ K.k₂ n := by
    refine sum_le_sum fun a _ ↦ ?_
    have : (1 : ℤ) ≤ K.t a := by exact_mod_cast h.t_pos a
    nlinarith [Int.natCast_nonneg (n a : ℕ)]
  omega

omit h in
open scoped Classical in
/-- The number of arrangements with quiet ends of given letters. -/
theorem card_quiet (c : Bool ⊕ A → ℕ) (I : ℕ)
    (hI : I + 2 * K.l₁ = c (.inl true) + c (.inl false)) :
    ((lists c).filter K.Quiet).card *
        ((I.factorial * ∏ a, (c (.inr a)).factorial) *
          ((c (.inl true)).factorial * (c (.inl false)).factorial)) =
      (I + ∑ a, c (.inr a)).factorial *
        (c (.inl true) + c (.inl false)).factorial := by
  set u := c (.inl true) with hu
  set v := c (.inl false) with hv
  set k := ∑ a, c (.inr a) with hk
  set c₁ : Option A → ℕ := fun o ↦ o.elim I fun a ↦ c (.inr a) with hc₁
  set c₂ : Bool → ℕ := fun b ↦ cond b u v with hc₂
  have s1 : ∑ o, c₁ o = I + k := by
    rw [Fintype.sum_option]
    rfl
  have s2 : ∑ b, c₂ b = u + v := Fintype.sum_bool _
  have sc : ∑ x, c x = u + v + k := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
  set z : List (Option A) := List.replicate K.l₁ none with hz
  have bij : ((lists c).filter K.Quiet).card = ((lists c₁) ×ˢ (lists c₂)).card := by
    have key : ∀ m σ, m ∈ lists c₁ → σ ∈ lists c₂ →
        fill (z ++ m ++ z) σ ∈ (lists c).filter K.Quiet ∧
          shape (fill (z ++ m ++ z) σ) = z ++ m ++ z ∧ signs (fill (z ++ m ++ z) σ) = σ := by
      intro m σ hm hσ
      have lσ : σ.length = u + v := by rw [length_of_mem_lists hσ, s2]
      have lm : m.length = I + k := by rw [length_of_mem_lists hm, s1]
      have cz : ∀ o : Option A, z.count o = if o = none then K.l₁ else 0 := by
        intro o
        rw [hz, List.count_replicate]
        cases o <;> simp
      have cn : (z ++ m ++ z).count none = σ.length := by
        have e : c₁ none = I := rfl
        rw [List.count_append, List.count_append, cz, if_pos rfl, mem_lists.1 hm, e, lσ]
        omega
      obtain ⟨e1, e2⟩ := shape_fill _ _ cn
      refine ⟨mem_filter.2 ⟨mem_lists.2 fun x ↦ ?_, ?_⟩, e1, e2⟩
      · cases x with
        | inl b =>
          rw [count_inl, e2, mem_lists.1 hσ]
          cases b <;> rfl
        | inr a =>
          have e : c₁ (some a) = c (.inr a) := rfl
          rw [count_inr, e1, List.count_append, List.count_append, cz, if_neg (by simp),
            mem_lists.1 hm, e, zero_add, add_zero]
      · intro i a hi
        have len : (fill (z ++ m ++ z) σ).length = (z ++ m ++ z).length := by
          conv_rhs => rw [← e1]
          rw [shape, List.length_map]
        have hs : (z ++ m ++ z)[i]? = some (some a) := by
          rw [← e1, shape, List.getElem?_map, hi]
          rfl
        have zl : z.length = K.l₁ := List.length_replicate
        rw [len]
        simp only [List.length_append, zl]
        rcases lt_or_ge i K.l₁ with c | c
        · rw [List.append_assoc, List.getElem?_append_left (by omega), hz,
            List.getElem?_replicate, if_pos c] at hs
          simp at hs
        rcases lt_or_ge i (K.l₁ + m.length) with c' | c'
        · omega
        · rw [List.getElem?_append_right (by rw [List.length_append, zl]; omega), hz,
            List.getElem?_replicate] at hs
          split_ifs at hs
          simp at hs
    refine (card_bij (fun p _ ↦ fill (z ++ p.1 ++ z) p.2) (fun p hp ↦ ?_) (fun p hp q hq e ↦ ?_)
      (fun w hw ↦ ?_)).symm
    · rw [mem_product] at hp
      exact (key _ _ hp.1 hp.2).1
    · rw [mem_product] at hp hq
      have a1 := (key _ _ hp.1 hp.2).2
      have a2 := (key _ _ hq.1 hq.2).2
      have e1 : z ++ p.1 ++ z = z ++ q.1 ++ z := by rw [← a1.1, ← a2.1, e]
      have e2 : p.2 = q.2 := by rw [← a1.2, ← a2.2, e]
      exact Prod.ext (List.append_cancel_left (List.append_cancel_right e1)) e2
    · obtain ⟨hc', hq⟩ := mem_filter.1 hw
      have hc := mem_lists.1 hc'
      have lw : w.length = u + v + k := by
        rw [length_of_mem_lists hc', sc]
      have lsig : (signs w).length = u + v := by
        rw [← sum_count_eq (signs w), Fintype.sum_bool, ← count_inl, ← count_inl, hc, hc]
      have lsh : (shape w).length = u + v + k := by rw [shape, List.length_map, lw]
      have hk2 : 2 * K.l₁ + (I + k) = u + v + k := by omega
      -- the ends of the shape are empty
      have ends : ∀ i < w.length, (i < K.l₁ ∨ w.length ≤ i + K.l₁) →
          (shape w)[i]? = some none := by
        intro i hi he
        rw [shape, List.getElem?_map, List.getElem?_eq_getElem hi]
        rcases e : w[i] with b | a
        · rfl
        · have := hq i a (by rw [List.getElem?_eq_getElem hi, e])
          omega
      set m := ((shape w).drop K.l₁).take (I + k) with hm
      have lm : m.length = I + k := by
        rw [hm, List.length_take, List.length_drop, lsh]
        omega
      have split : shape w = z ++ m ++ z := by
        have zl : z.length = K.l₁ := List.length_replicate
        refine List.ext_getElem? fun i ↦ ?_
        rcases lt_or_ge i K.l₁ with c | c
        · rw [List.append_assoc, List.getElem?_append_left (by omega), ends i (by omega)
            (Or.inl c), hz, List.getElem?_replicate, if_pos c]
        rcases lt_or_ge i (K.l₁ + (I + k)) with c' | c'
        · rw [List.append_assoc, List.getElem?_append_right (by omega), zl,
            List.getElem?_append_left (by omega), hm, List.getElem?_take, if_pos (by omega),
            List.getElem?_drop, Nat.add_sub_cancel' c]
        rw [List.getElem?_append_right (by rw [List.length_append, zl, lm]; exact c'),
          List.length_append, zl, lm, hz, List.getElem?_replicate]
        split_ifs with c''
        · exact ends i (by omega) (Or.inr (by omega))
        · exact List.getElem?_eq_none (by omega)
      have cz : ∀ o : Option A, z.count o = if o = none then K.l₁ else 0 := by
        intro o
        rw [hz, List.count_replicate]
        cases o <;> simp
      have hm1 : m ∈ lists c₁ := by
        rw [mem_lists]
        intro o
        have h1 := congrArg (List.count o) split
        rw [List.count_append, List.count_append, cz] at h1
        cases o with
        | none =>
          rw [if_pos rfl, count_none, lsig] at h1
          have e : c₁ none = I := rfl
          rw [e]
          omega
        | some a =>
          rw [if_neg (by simp), ← count_inr, hc] at h1
          have e : c₁ (some a) = c (.inr a) := rfl
          rw [e]
          omega
      have hm2 : signs w ∈ lists c₂ := by
        rw [mem_lists]
        intro b
        rw [← count_inl, hc]
        cases b <;> rfl
      refine ⟨(m, signs w), mem_product.2 ⟨hm1, hm2⟩, ?_⟩
      change fill (z ++ m ++ z) (signs w) = w
      rw [← split, fill_shape]
  have m1 := card_lists_mul c₁
  have m2 := card_lists_mul c₂
  rw [s1, Fintype.prod_option] at m1
  rw [s2, Fintype.prod_bool] at m2
  change (lists c₁).card * (I.factorial * ∏ a, (c (.inr a)).factorial) = _ at m1
  change (lists c₂).card * (u.factorial * v.factorial) = _ at m2
  rw [bij, card_product, ← m1, ← m2]
  ring

open scoped Classical in
/-- The number of words. -/
theorem card_words {n : A → Fin (K.T + 1)} (hf : K.Fits n) :
    ((K.words n).card : ℝ) =
      (((K.T - 2 * K.l₁ - K.k₂ n + K.k₁ n).toNat.factorial : ℝ) /
          (K.T - 2 * K.l₁ - K.k₂ n).toNat.factorial /
          ∏ a, ((n a : ℕ).factorial : ℝ)) *
        ((K.T - K.k₂ n).toNat.choose ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat) := by
  have hf1 := hf.1
  have su := fits_signs h hf
  set u := ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat with hu
  set v := ((K.T - K.Y - K.k₂ n + K.k₃ n) / 2).toNat with hv
  set I := (K.T - 2 * K.l₁ - K.k₂ n).toNat with hI
  set k := ∑ a, (n a : ℕ) with hk
  have hIZ : (I : ℤ) = K.T - 2 * K.l₁ - K.k₂ n := by omega
  have hIk : (K.T - 2 * K.l₁ - K.k₂ n + K.k₁ n).toNat = I + k := by
    rw [k₁_eq_sum, ← hk]
    omega
  have hN : (K.T - K.k₂ n).toNat = u + v := by omega
  have e1 : K.cnt n (.inl true) = u := cnt_true n
  have e2 : K.cnt n (.inl false) = v := cnt_false n
  have e3 : ∀ a, K.cnt n (.inr a) = n a := cnt_inr n
  have m := card_quiet (K := K) (K.cnt n) I (by rw [e1, e2]; omega)
  simp only [e1, e2, e3, ← hk] at m
  have ew : K.words n = (lists (K.cnt n)).filter K.Quiet := by
    unfold words
    rw [if_pos hf]
  rw [← ew] at m
  have r : ((K.words n).card : ℝ) *
      (((I.factorial : ℝ) * ∏ a, ((n a : ℕ).factorial : ℝ)) * ((u.factorial : ℝ) * v.factorial)) =
      (I + k).factorial * (u + v).factorial := by exact_mod_cast m
  have f : ∀ j : ℕ, ((j.factorial : ℕ) : ℝ) ≠ 0 := fun j ↦ by exact_mod_cast j.factorial_ne_zero
  have fp : ∏ a, ((n a : ℕ).factorial : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun a _ ↦ f _
  rw [hIk, hN, Nat.cast_add_choose]
  have := f I
  have := f u
  have := f v
  field_simp
  linear_combination r

/-- The total weight of the words. -/
theorem exact_eq_card (n : A → Fin (K.T + 1)) :
    K.exact n = (∏ a, K.p a ^ (n a : ℕ)) * (K.words n).card * K.P ^ (K.T - K.k₂ n).toNat := by
  by_cases hf : K.Fits n
  swap
  · have e : K.words n = ∅ := by
      unfold words
      rw [if_neg hf]
    have e' : K.exact n = 0 := by
      unfold exact
      exact if_neg hf
    rw [e, e', card_empty, Nat.cast_zero, mul_zero, zero_mul]
  have hc := card_words h hf
  unfold exact
  unfold Fits at hf
  rw [if_pos hf, hc, prod_div_distrib]
  have fp : ∏ a, ((n a : ℕ).factorial : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun a _ ↦ by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem card_words_pos {n : A → Fin (K.T + 1)} (hn : n ∈ K.typical) : 0 < (K.words n).card := by
  refine Nat.pos_of_ne_zero fun c ↦ ?_
  have h1 := exact_eq_card h n
  rw [c, Nat.cast_zero, mul_zero, zero_mul, exact_eq h hn] at h1
  have : 0 < K.P ^ K.T / ((K.T / 4).factorial : ℝ) * K.clipped n :=
    mul_pos (div_pos (pow_pos (P_pos h) _) (by exact_mod_cast Nat.factorial_pos _))
      (clipped_pos h n)
  exact this.ne' h1

/-! ### The coupling -/

theorem count_signsBlock (a : A) (x : Bool ⊕ A) : (K.signsBlock a).count x =
    match x with
    | .inl true => (((2 * K.w a + K.t a : ℤ) + K.s a) / 2).toNat
    | .inl false => (((2 * K.w a + K.t a : ℤ) - K.s a) / 2).toNat
    | .inr _ => 0 := by
  unfold signsBlock
  rw [List.count_append, List.count_replicate, List.count_replicate]
  rcases x with (_ | _) | b <;> simp

omit h in
theorem eq_take_cons_drop {w : List (Bool ⊕ A)} {i : ℕ} {z : Bool ⊕ A} (hi : w[i]? = some z) :
    i < w.length ∧ w = w.take i ++ z :: w.drop (i + 1) := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hi
  refine ⟨hl, ?_⟩
  rw [← e, ← List.drop_eq_getElem_cons hl, List.take_append_drop]

omit h in
/-- A word with a defect which can be replaced. -/
theorem eq_of_open {w : List (Bool ⊕ A)} {i : ℕ} {a : A} (hi : w[i]? = some (.inr a))
    (ho : K.Open w i a) : i < w.length ∧
      w = w.take i ++ .inr a :: (alt (K.w a) ++ w.drop (i + 1 + 2 * K.w a)) := by
  obtain ⟨hl, e⟩ := eq_take_cons_drop hi
  refine ⟨hl, ?_⟩
  have d : w.drop (i + 1) = alt (K.w a) ++ w.drop (i + 1 + 2 * K.w a) := by
    obtain ⟨r, hr⟩ := ho
    have : w.drop (i + 1 + 2 * K.w a) = r := by
      rw [← List.drop_drop, ← hr, ← length_alt (A := A) (K.w a), List.drop_left]
    rw [this, hr]
  rwa [d] at e

/-- Replacing a defect by signs gives a word with one defect less. -/
theorem repl_mem {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T)
    (hn : n ∈ K.typical) {w : List (Bool ⊕ A)} (hw : w ∈ K.words (up n a)) {i : ℕ}
    (hi : w[i]? = some (.inr a)) (ho : K.Open w i a) : K.repl i w ∈ K.words n := by
  obtain ⟨hf, hc, hq⟩ := mem_words.1 hw
  have hfn : K.Fits n := by
    have := exact_eq_card h n
    by_contra c
    have e : K.exact n = 0 := by
      unfold exact
      exact if_neg c
    rw [exact_eq h hn] at e
    have : 0 < K.P ^ K.T / ((K.T / 4).factorial : ℝ) * K.clipped n :=
      mul_pos (div_pos (pow_pos (P_pos h) _) (by exact_mod_cast Nat.factorial_pos _))
        (clipped_pos h n)
    exact this.ne' e
  obtain ⟨hil, hsplit⟩ := eq_of_open hi ho
  set pre := w.take i with hpre
  set post := w.drop (i + 1 + 2 * K.w a) with hpost
  have lpre : pre.length = i := by rw [hpre, List.length_take]; omega
  have er : K.repl i w = pre ++ K.signsBlock a ++ post := by
    unfold repl
    rw [hi]
    exact if_pos ho
  have ht := h.t_pos a
  have htw := h.t_le a
  have hs := abs_le.1 (show |K.s a| ≤ 2 * K.w a - K.t a by linarith [h.s_le a])
  obtain ⟨j, hj⟩ := h.even_ts a
  have lb : (K.signsBlock a).length = 2 * K.w a + K.t a := by
    unfold signsBlock
    rw [List.length_append, List.length_replicate, List.length_replicate]
    omega
  have nb : ∀ x ∈ K.signsBlock a, ∀ b, x ≠ .inr b := by
    intro x hx b
    unfold signsBlock at hx
    rcases List.mem_append.1 hx with hx | hx <;>
      rw [(List.mem_replicate.1 hx).2] <;> exact Sum.inl_ne_inr
  rw [er]
  refine mem_words.2 ⟨hfn, fun x ↦ ?_, ?_⟩
  · have h1 := hc x
    rw [hsplit, List.count_append, List.count_cons, List.count_append, count_alt] at h1
    rw [List.count_append, List.count_append, count_signsBlock h]
    have e2 := k₂_up (K := K) ha
    have e3 := k₃_up (K := K) ha
    obtain ⟨-, u0, v0⟩ := hfn
    obtain ⟨-, u1, v1⟩ := hf
    obtain ⟨m, hm⟩ := h.even_TY
    obtain ⟨r, hr⟩ := even_k h n
    rcases x with (_ | _) | b
    · rw [cnt_false, e2, e3] at h1
      rw [e2, e3] at v1
      rw [cnt_false]
      simp only [beq_iff_eq, reduceCtorEq, if_false] at h1
      change _ + (((2 * K.w a + K.t a : ℤ) - K.s a) / 2).toNat + _ = _
      omega
    · rw [cnt_true, e2, e3] at h1
      rw [e2, e3] at u1
      rw [cnt_true]
      simp only [beq_iff_eq, reduceCtorEq, if_false] at h1
      change _ + (((2 * K.w a + K.t a : ℤ) + K.s a) / 2).toNat + _ = _
      omega
    · rw [cnt_inr] at h1 ⊢
      change _ + 0 + _ = _
      by_cases hb : b = a
      · subst hb
        rw [up_same ha] at h1
        simp only [beq_self_eq_true, if_true] at h1
        omega
      · rw [up_other _ hb] at h1
        have : ¬a = b := fun c ↦ hb c.symm
        simp only [beq_iff_eq, Sum.inr.injEq, this, if_false] at h1
        omega
  · intro q b hqb
    have len : (pre ++ K.signsBlock a ++ post).length =
        pre.length + (2 * K.w a + K.t a) + post.length := by
      rw [List.length_append, List.length_append, lb]
    have lw : w.length = i + 1 + 2 * K.w a + post.length := by
      conv_lhs => rw [hsplit]
      rw [List.length_append, List.length_cons, List.length_append, length_alt, lpre]
      omega
    rw [len, lpre]
    rcases lt_or_ge q i with c | c
    · rw [List.append_assoc, List.getElem?_append_left (by omega)] at hqb
      have := hq q b (by rw [hsplit, List.getElem?_append_left (by omega)]; exact hqb)
      omega
    rcases lt_or_ge q (i + (2 * K.w a + K.t a)) with c' | c'
    · rw [List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega)] at hqb
      exact absurd rfl (nb _ (List.mem_of_getElem? hqb) b)
    · rw [List.getElem?_append_right (by rw [List.length_append, lpre, lb]; exact c'),
        List.length_append, lpre, lb] at hqb
      have e : w[i + 1 + 2 * K.w a + (q - (i + (2 * K.w a + K.t a)))]? = some (.inr b) := by
        rw [hpost, List.getElem?_drop] at hqb
        exact hqb
      have := hq _ b e
      omega

theorem repl_injective {a : A} {i : ℕ} {x x' : List (Bool ⊕ A)} (hx : x[i]? = some (.inr a))
    (ho : K.Open x i a) (hx' : x'[i]? = some (.inr a)) (ho' : K.Open x' i a)
    (e : K.repl i x = K.repl i x') : x = x' := by
  obtain ⟨l1, s1⟩ := eq_of_open hx ho
  obtain ⟨l2, s2⟩ := eq_of_open hx' ho'
  unfold repl at e
  rw [hx, hx'] at e
  dsimp only at e
  rw [if_pos ho, if_pos ho', List.append_assoc, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [List.length_take, List.length_take]; omega)
  have e3 := List.append_cancel_left e2
  rw [s1, s2, e1, e3]

omit h in
/-- Put the signs `+ - ...` after the place `i`. -/
def ins (K : Kinds A) (a : A) (i : ℕ) (y : List (Bool ⊕ A)) : List (Bool ⊕ A) :=
  y.take (i + 1) ++ alt (K.w a) ++ y.drop (i + 1)

omit h in
theorem getElem?_ins {a : A} {i : ℕ} {y : List (Bool ⊕ A)} (hi : i < y.length) :
    (K.ins a i y)[i]? = y[i]? := by
  unfold ins
  have l : (y.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take,
    if_pos (by omega)]

omit h in
theorem open_ins {a : A} {i : ℕ} {y : List (Bool ⊕ A)} (hi : i < y.length) :
    K.Open (K.ins a i y) i a := by
  unfold Open ins
  have l : (y.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  rw [List.append_assoc, List.drop_left' l]
  exact List.prefix_append _ _

omit h in
theorem count_ins (a : A) (i : ℕ) (y : List (Bool ⊕ A)) (x : Bool ⊕ A) :
    (K.ins a i y).count x = y.count x + (alt (K.w a) : List (Bool ⊕ A)).count x := by
  unfold ins
  conv_rhs => rw [← List.take_append_drop (i + 1) y]
  rw [List.count_append, List.count_append, List.count_append]
  omega

omit h in
theorem ins_injective {a : A} {i : ℕ} {y y' : List (Bool ⊕ A)} (hi : i < y.length)
    (hi' : i < y'.length) (e : K.ins a i y = K.ins a i y') : y = y' := by
  unfold ins at e
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [List.length_take, List.length_take]; omega)
  have e3 := List.append_cancel_left e2
  rw [← List.take_append_drop (i + 1) y, ← List.take_append_drop (i + 1) y', e1, e3]

omit h in
theorem quiet_ins {a : A} {i : ℕ} {y : List (Bool ⊕ A)} (hi : y[i]? = some (.inr a))
    (hq : K.Quiet y) : K.Quiet (K.ins a i y) := by
  have il := (List.getElem?_eq_some_iff.1 hi).1
  have qi := hq i a hi
  have l : (y.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  have len : (K.ins a i y).length = y.length + 2 * K.w a := by
    unfold ins
    rw [List.length_append, List.length_append, length_alt, l, List.length_drop]
    omega
  intro q b hb
  rw [len]
  unfold ins at hb
  rcases lt_or_ge q (i + 1) with c | c
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take,
      if_pos c] at hb
    have := hq q b hb
    omega
  rcases lt_or_ge q (i + 1 + 2 * K.w a) with c' | c'
  · rw [List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by rw [length_alt]; omega)] at hb
    obtain ⟨b', e⟩ := of_mem_alt (List.mem_of_getElem? hb)
    exact absurd e Sum.inr_ne_inl
  · rw [List.getElem?_append_right (by rw [List.length_append, l, length_alt]; exact c'),
      List.length_append, l, length_alt, List.getElem?_drop] at hb
    have := hq _ b hb
    omega

/-- The mean of `g` over the words with the numbers `n`. -/
noncomputable def F (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) (n : A → Fin (K.T + 1)) : ℝ :=
  (∑ x ∈ K.words n, g x) / (K.words n).card

/-- The variance of `g` over the words with the numbers `n`. -/
noncomputable def V (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) (n : A → Fin (K.T + 1)) : ℝ :=
  (∑ x ∈ K.words n, (g x - K.F g n) ^ 2) / (K.words n).card

/-- The mean squared change of `g` when a defect of kind `a` of the words with the numbers `n` is
replaced. -/
noncomputable def E (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) (a : A) (n : A → Fin (K.T + 1)) : ℝ :=
  (∑ x ∈ K.words n, ∑ i ∈ letterPlaces x (.inr a), (g x - g (K.repl i x)) ^ 2) / (K.words n).card

omit h in
theorem V_nonneg (g : List (Bool ⊕ A) → ℝ) (n : A → Fin (K.T + 1)) : 0 ≤ K.V g n :=
  div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

omit h in
theorem E_nonneg (g : List (Bool ⊕ A) → ℝ) (a : A) (n : A → Fin (K.T + 1)) : 0 ≤ K.E g a n :=
  div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

omit h in
theorem factorial_add_le (m j : ℕ) : (m + j).factorial ≤ m.factorial * (m + j) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ]
    have e : (m + j) ^ j ≤ (m + j + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ _) j
    calc (m + j + 1) * (m + j).factorial ≤ (m + j + 1) * (m.factorial * (m + j + 1) ^ j) :=
          Nat.mul_le_mul_left _ (ih.trans (Nat.mul_le_mul_left _ e))
      _ = m.factorial * ((m + j + 1) ^ j * (m + j + 1)) := by ring

omit h in
/-- The ratio of the numbers of words with and without `w` pairs of signs. -/
theorem ratio_le {x y I I' k u v u' v' w T P : ℕ} (P0 : 0 < P)
    (X : x * ((I.factorial * P) * (u.factorial * v.factorial)) =
      (I + k).factorial * (u + v).factorial)
    (Y : y * ((I'.factorial * P) * (u'.factorial * v'.factorial)) =
      (I' + k).factorial * (u' + v').factorial)
    (hI : I = I' + 2 * w) (hu : u = u' + w) (hv : v = v' + w) (T0' : 0 < T)
    (IkT : I + k ≤ T) (uvT : u + v ≤ T) (hI' : 2 * T ≤ 5 * I') (hu' : T ≤ 5 * u')
    (hv' : T ≤ 5 * v') (_ : 0 ≤ w) : (x : ℝ) ≤ 200 ^ w * y := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T := ⟨_, rfl⟩
  have T0 : (0 : ℝ) < t := by rw [ht]; exact Nat.cast_pos.2 T0'
  have up : ∀ p q j : ℕ, p = q + j → p ≤ T →
      (p.factorial : ℝ) ≤ q.factorial * t ^ j := by
    intro p q j e pT
    have a : p.factorial ≤ q.factorial * T ^ j := by
      have b := factorial_add_le q j
      rw [← e] at b
      exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pT _))
    have c := (Nat.cast_le (α := ℝ)).2 a
    rwa [Nat.cast_mul, Nat.cast_pow, ← ht] at c
  have low : ∀ (p q j : ℕ) (r : ℝ), p = q + j → 0 ≤ r → r ≤ (q : ℝ) + 1 →
      (q.factorial : ℝ) * r ^ j ≤ p.factorial := by
    intro p q j r e r0 rq
    have a : q.factorial * (q + 1) ^ j ≤ p.factorial := by
      rw [e]
      exact Nat.factorial_mul_pow_le_factorial
    have c := (Nat.cast_le (α := ℝ)).2 a
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at c
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 rq _) (Nat.cast_nonneg _)).trans c
  have fifth : ∀ q : ℕ, T ≤ 5 * q → t / 5 ≤ (q : ℝ) + 1 := by
    intro q hq
    have a := (Nat.cast_le (α := ℝ)).2 hq
    rw [Nat.cast_mul, Nat.cast_ofNat, ← ht] at a
    linarith
  have l1 : (I'.factorial : ℝ) * (2 * t / 5) ^ (2 * w) ≤ I.factorial := by
    refine low I I' (2 * w) _ hI (by positivity) ?_
    have a := (Nat.cast_le (α := ℝ)).2 hI'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, ← ht] at a
    linarith
  have l2 : (u'.factorial : ℝ) * (t / 5) ^ w ≤ u.factorial :=
    low u u' w _ hu (by positivity) (fifth _ hu')
  have l3 : (v'.factorial : ℝ) * (t / 5) ^ w ≤ v.factorial :=
    low v v' w _ hv (by positivity) (fifth _ hv')
  have a1 : ((I + k).factorial : ℝ) ≤ (I' + k).factorial * t ^ (2 * w) :=
    up _ _ _ (by omega) IkT
  have a2 : ((u + v).factorial : ℝ) ≤ (u' + v').factorial * t ^ (2 * w) :=
    up _ _ _ (by omega) uvT
  have rX : (x : ℝ) * (((I.factorial : ℝ) * P) * (u.factorial * v.factorial)) =
      (I + k).factorial * (u + v).factorial := by
    have c := congrArg (Nat.cast (R := ℝ)) X
    simpa only [Nat.cast_mul] using c
  have rY : (y : ℝ) * (((I'.factorial : ℝ) * P) * (u'.factorial * v'.factorial)) =
      (I' + k).factorial * (u' + v').factorial := by
    have c := congrArg (Nat.cast (R := ℝ)) Y
    simpa only [Nat.cast_mul] using c
  have Ppos : (0 : ℝ) < P := Nat.cast_pos.2 P0
  have fpos : ∀ j : ℕ, (0 : ℝ) < j.factorial := fun j ↦ Nat.cast_pos.2 j.factorial_pos
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((I.factorial : ℝ) * P) * (u.factorial * v.factorial) :=
    ⟨_, rfl⟩
  have Dpos : 0 < D := by
    rw [hD]
    exact mul_pos (mul_pos (fpos _) Ppos) (mul_pos (fpos _) (fpos _))
  refine le_of_mul_le_mul_right ?_ Dpos
  have s1 : (x : ℝ) * D ≤
      (y : ℝ) * (((I'.factorial : ℝ) * P) * (u'.factorial * v'.factorial)) *
        (t ^ (2 * w) * t ^ (2 * w)) := by
    rw [hD, rX, rY]
    refine (mul_le_mul a1 a2 (fpos _).le (mul_nonneg (fpos _).le (pow_nonneg T0.le _))).trans_eq ?_
    ring
  have const : t ^ (2 * w) * t ^ (2 * w) ≤
      200 ^ w * ((2 * t / 5) ^ (2 * w) * ((t / 5) ^ w * (t / 5) ^ w)) := by
    have e1 : t ^ (2 * w) * t ^ (2 * w) = (t ^ 4) ^ w := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    have e2 : (200 : ℝ) ^ w * ((2 * t / 5) ^ (2 * w) * ((t / 5) ^ w * (t / 5) ^ w)) =
        (200 * ((2 * t / 5) ^ 2 * ((t / 5) * (t / 5)))) ^ w := by
      rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    rw [e1, e2]
    refine pow_le_pow_left₀ (pow_nonneg T0.le _) ?_ w
    have : 0 ≤ t ^ 4 := pow_nonneg T0.le _
    have e3 : 200 * ((2 * t / 5) ^ 2 * ((t / 5) * (t / 5))) = 32 / 25 * t ^ 4 := by ring
    rw [e3]
    linarith
  have s2 : ((I'.factorial : ℝ) * (2 * t / 5) ^ (2 * w)) * P *
      ((u'.factorial * (t / 5) ^ w) * (v'.factorial * (t / 5) ^ w)) ≤ D := by
    have t5 : (0 : ℝ) ≤ t / 5 := by positivity
    have t2 : (0 : ℝ) ≤ 2 * t / 5 := by positivity
    rw [hD]
    exact mul_le_mul (mul_le_mul_of_nonneg_right l1 Ppos.le)
      (mul_le_mul l2 l3 (mul_nonneg (fpos _).le (pow_nonneg t5 _)) (fpos _).le)
      (mul_nonneg (mul_nonneg (fpos _).le (pow_nonneg t5 _))
        (mul_nonneg (fpos _).le (pow_nonneg t5 _)))
      (mul_nonneg (fpos _).le Ppos.le)
  have K0 : (0 : ℝ) ≤ (y : ℝ) * (((I'.factorial : ℝ) * P) *
      (u'.factorial * v'.factorial)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (fpos _).le Ppos.le)
      (mul_nonneg (fpos _).le (fpos _).le))
  refine s1.trans ((mul_le_mul_of_nonneg_left const K0).trans ?_)
  have W0 : (0 : ℝ) ≤ 200 ^ w * y := mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left s2 W0)
  ring

set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- **The pattern is not rare**: among the words with a defect of kind `a` more, the places where
a defect of kind `a` is followed by the signs `+ - ...` are a proportion at least `200 ^ (-w)`. -/
theorem card_open_ge {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T)
    (hu : up n a ∈ K.typical) :
    (((n a : ℕ) + 1) * (K.words (up n a)).card : ℝ) ≤ 200 ^ K.w a *
      ∑ x ∈ K.words (up n a),
        (((letterPlaces x (.inr a)).filter fun i ↦ K.Open x i a).card : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, m = up n a := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = K.w a := ⟨_, rfl⟩
  rw [← hm] at hu ⊢
  rw [← hw]
  have cpos := card_words_pos h hu
  have hf : K.Fits m := (mem_words.1 (card_pos.1 cpos).choose_spec).1
  obtain ⟨b1, b2, b3, b4⟩ := typical_bounds h hu
  have b3' := abs_le.1 b3
  have hT := h.T_large
  have hl := h.l_le
  have hl1 := h.l₁_le
  have wl : w ≤ K.l := hw ▸ h.w_le a
  have su := fits_signs h hf
  obtain ⟨c, hc⟩ : ∃ c, c = K.cnt m := ⟨_, rfl⟩
  obtain ⟨u, hcu⟩ : ∃ u, u = c (.inl true) := ⟨_, rfl⟩
  obtain ⟨v, hcv⟩ : ∃ v, v = c (.inl false) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ∑ d, c (.inr d) := ⟨_, rfl⟩
  have eu : u = ((K.T + K.Y - K.k₂ m - K.k₃ m) / 2).toNat := by rw [hcu, hc, cnt_true]
  have ev : v = ((K.T - K.Y - K.k₂ m + K.k₃ m) / 2).toNat := by rw [hcv, hc, cnt_false]
  have ek : ∀ d, c (.inr d) = m d := fun d ↦ by rw [hc, cnt_inr]
  have kk : (k : ℤ) = K.k₁ m := by
    rw [k₁_eq_sum, hk]
    exact congrArg _ (sum_congr rfl fun d _ ↦ ek d)
  have f1 := hf.1
  have uv : (u + v : ℤ) = K.T - K.k₂ m := by rw [eu, ev]; exact su
  obtain ⟨I, hI⟩ : ∃ I : ℕ, I + 2 * K.l₁ = u + v := ⟨u + v - 2 * K.l₁, by omega⟩
  have fz := hf.2
  have uT : K.T ≤ 4 * u ∧ K.T ≤ 4 * v ∧ 5 * I ≥ 2 * K.T + 10 * w := by
    obtain ⟨d, hd, hY0⟩ : ∃ d : ℕ, 400 * d ≤ K.T ∧ |K.Y| ≤ 1 + (d : ℤ) :=
      ⟨K.l₁ / 100, by omega, h.Y_le⟩
    have hY := abs_le.1 hY0
    omega
  obtain ⟨c', hc'⟩ : ∃ c' : Bool ⊕ A → ℕ,
      c' = fun x ↦ c x - (alt w : List (Bool ⊕ A)).count x := ⟨_, rfl⟩
  have ec' : ∀ x, c' x = c x - (alt w : List (Bool ⊕ A)).count x := fun x ↦ by rw [hc']
  have eu' : c' (.inl true) = u - w := by
    have a : (alt w : List (Bool ⊕ A)).count (.inl true) = w := count_alt w (.inl true)
    rw [ec', a, ← hcu]
  have ev' : c' (.inl false) = v - w := by
    have a : (alt w : List (Bool ⊕ A)).count (.inl false) = w := count_alt w (.inl false)
    rw [ec', a, ← hcv]
  have ek' : ∀ d, c' (.inr d) = c (.inr d) := fun d ↦ by
    have a : (alt w : List (Bool ⊕ A)).count (.inr d) = 0 := count_alt w (.inr d)
    rw [ec', a, Nat.sub_zero]
  obtain ⟨u', hu'⟩ : ∃ u', u = u' + w := ⟨u - w, by omega⟩
  obtain ⟨v', hv'⟩ : ∃ v', v = v' + w := ⟨v - w, by omega⟩
  obtain ⟨I', hI'⟩ : ∃ I', I = I' + 2 * w := ⟨I - 2 * w, by omega⟩
  replace eu' : c' (.inl true) = u' := by rw [eu']; omega
  replace ev' : c' (.inl false) = v' := by rw [ev']; omega
  obtain ⟨W, hWd⟩ : ∃ W, W = (lists c').filter K.Quiet := ⟨_, rfl⟩
  have X : ((lists c).filter K.Quiet).card *
      ((I.factorial * ∏ d, (c (.inr d)).factorial) * (u.factorial * v.factorial)) =
      (I + k).factorial * (u + v).factorial := by
    rw [hk, hcu, hcv]
    exact card_quiet (K := K) c I (by rw [← hcu, ← hcv]; exact hI)
  have W' : W.card *
      ((I'.factorial * ∏ d, (c (.inr d)).factorial) * (u'.factorial * v'.factorial)) =
      (I' + k).factorial * (u' + v').factorial := by
    have z := card_quiet (K := K) c' I' (by rw [eu', ev']; omega)
    simp only [eu', ev', ek'] at z
    rw [hk, hWd]
    exact z
  have ew : K.words m = (lists c).filter K.Quiet := by
    unfold words
    rw [if_pos hf, hc]
  rw [← ew] at X
  -- the two numbers of words
  have main : ((K.words m).card : ℝ) ≤ 200 ^ w * W.card := by
    refine ratio_le (I := I) (I' := I') (k := k) (u := u) (v := v) (u' := u') (v' := v')
      (T := K.T) (P := ∏ d, (c (.inr d)).factorial)
      (prod_pos fun d _ ↦ Nat.factorial_pos _) X W' hI' hu' hv'
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the words with the pattern
  have inj : W.card * ((n a : ℕ) + 1) ≤
      ∑ x ∈ K.words m, ((letterPlaces x (.inr a)).filter fun i ↦ K.Open x i a).card := by
    have places : ∀ y ∈ W, (letterPlaces y (.inr a : Bool ⊕ A)).card = (n a : ℕ) + 1 := by
      intro y hy
      rw [hWd] at hy
      rw [card_letterPlaces, mem_lists.1 (mem_filter.1 hy).1, ek', ek, hm]
      exact up_same ha
    have e : W.card * ((n a : ℕ) + 1) =
        (W.sigma fun y ↦ letterPlaces y (.inr a : Bool ⊕ A)).card := by
      rw [card_sigma, sum_congr rfl places, sum_const, smul_eq_mul]
    rw [e, ← card_sigma]
    refine card_le_card_of_injOn (fun p ↦ ⟨K.ins a p.2 p.1, p.2⟩) (fun p hp ↦ ?_)
      fun p hp q hq e ↦ ?_
    · rw [mem_coe, mem_sigma] at hp ⊢
      obtain ⟨y, i⟩ := p
      dsimp only at hp ⊢
      obtain ⟨hy, hi⟩ := hp
      have hi' : y[i]? = some (.inr a) := (mem_filter.1 hi).2
      have il := (List.getElem?_eq_some_iff.1 hi').1
      rw [hWd] at hy
      obtain ⟨yc, yq⟩ := mem_filter.1 hy
      refine ⟨?_, mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 ?_, ?_⟩, open_ins il⟩⟩
      · rw [ew, mem_filter, mem_lists]
        refine ⟨fun x ↦ ?_, quiet_ins hi' yq⟩
        rw [count_ins, mem_lists.1 yc x, ec' x, ← hw]
        refine Nat.sub_add_cancel ?_
        rcases x with (_ | _) | d
        · have a : (alt w : List (Bool ⊕ A)).count (.inl false) = w := count_alt w (.inl false)
          rw [a, ← hcv]
          omega
        · have a : (alt w : List (Bool ⊕ A)).count (.inl true) = w := count_alt w (.inl true)
          rw [a, ← hcu]
          omega
        · have a : (alt w : List (Bool ⊕ A)).count (.inr d) = 0 := count_alt w (.inr d)
          rw [a]
          exact Nat.zero_le _
      · unfold ins
        rw [List.length_append, List.length_append, List.length_take, List.length_drop]
        omega
      · rw [getElem?_ins il]
        exact hi'
    · rw [mem_coe, mem_sigma] at hp hq
      obtain ⟨y, i⟩ := p
      obtain ⟨y', i'⟩ := q
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      obtain ⟨e1, e2⟩ := e
      subst e2
      have il := (List.getElem?_eq_some_iff.1 (mem_filter.1 hp.2).2).1
      have il' := (List.getElem?_eq_some_iff.1 (mem_filter.1 hq.2).2).1
      have r : y = y' := ins_injective il il' e1
      rw [r]
  have inj' : (W.card : ℝ) * ((n a : ℕ) + 1) ≤
      ∑ x ∈ K.words m, (((letterPlaces x (.inr a)).filter fun i ↦ K.Open x i a).card : ℝ) := by
    exact_mod_cast inj
  calc (((n a : ℕ) + 1) * (K.words m).card : ℝ)
      ≤ ((n a : ℕ) + 1) * (200 ^ w * W.card) := mul_le_mul_of_nonneg_left main (by positivity)
    _ = 200 ^ w * ((W.card : ℝ) * ((n a : ℕ) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left inj' (by positivity)

/-- **One more defect.** -/
theorem sq_F_sub_le (g : List (Bool ⊕ A) → ℝ) {n : A → Fin (K.T + 1)} {a : A}
    (ha : (n a : ℕ) < K.T) (hn : n ∈ K.typical) (hu : up n a ∈ K.typical) :
    (K.F g (up n a) - K.F g n) ^ 2 ≤
      3 * 200 ^ K.w a * (K.V g (up n a) + K.E g a (up n a) / ((n a : ℕ) + 1) +
        (K.T * (K.words n).card / (((n a : ℕ) + 1) * (K.words (up n a)).card)) * K.V g n) := by
  set X := K.words (up n a) with hX
  set Y := K.words n with hY
  have Xpos : (0 : ℝ) < X.card := by exact_mod_cast card_words_pos h hu
  have Ypos : (0 : ℝ) < Y.card := by exact_mod_cast card_words_pos h hn
  set c : ℝ := ((n a : ℕ) + 1) * X.card with hc
  have cpos : 0 < c := mul_pos (by positivity) Xpos
  set P : List (Bool ⊕ A) → Finset ℕ := fun x ↦
    (letterPlaces x (.inr a)).filter fun i ↦ K.Open x i a with hP
  have mP : ∀ x, ∀ i ∈ P x, x[i]? = some (.inr a) := fun x i hi ↦
    (mem_filter.1 (mem_filter.1 hi).1).2
  have oP : ∀ x, ∀ i ∈ P x, K.Open x i a := fun x i hi ↦ (mem_filter.1 hi).2
  have cP : ∀ x ∈ X, (P x).card ≤ (n a : ℕ) + 1 := by
    intro x hx
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    rw [card_letterPlaces, (mem_words.1 hx).2.1]
    exact up_same ha
  set Z : ℝ := ∑ x ∈ X, ((P x).card : ℝ) with hZ
  set M : ℝ := 200 ^ K.w a with hM
  have Mpos : 0 < M := by positivity
  have cZ : c ≤ M * Z := card_open_ge h ha hu
  have Zpos : 0 < Z := pos_of_mul_pos_right (cpos.trans_le cZ) Mpos.le
  have into : ∀ x ∈ X, ∀ i ∈ P x, K.repl i x ∈ Y := fun x hx i hi ↦
    repl_mem h ha hn hx (mP x i hi) (oP x i hi)
  set k : List (Bool ⊕ A) → List (Bool ⊕ A) → ℝ := fun x y ↦
    (((P x).filter fun i ↦ K.repl i x = y).card : ℝ) / Z with hk
  have push : ∀ x ∈ X, ∀ f : List (Bool ⊕ A) → ℝ,
      ∑ y ∈ Y, k x y * f y = (∑ i ∈ P x, f (K.repl i x)) / Z := by
    intro x hx f
    rw [← sum_fiberwise_of_maps_to (into x hx) fun i ↦ f (K.repl i x), sum_div]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, hk]
    ring
  have row : ∀ x ∈ X, ∑ y ∈ Y, k x y = (P x).card / Z := by
    intro x hx
    have h1 := push x hx fun _ ↦ 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h1
    exact h1
  have mass : ∑ x ∈ X, ∑ y ∈ Y, k x y = 1 := by
    rw [sum_congr rfl row, ← sum_div, ← hZ, div_self Zpos.ne']
  have rowb : ∀ x ∈ X, ∑ y ∈ Y, k x y ≤ (c / Z) / X.card := by
    intro x hx
    have e : c / Z / X.card = ((n a : ℕ) + 1) / Z := by
      rw [hc]
      field_simp
    rw [row x hx, e]
    exact div_le_div_of_nonneg_right (by exact_mod_cast cP x hx) Zpos.le
  have col : ∀ y ∈ Y, ∑ x ∈ X, k x y ≤ (K.T * Y.card / Z) / Y.card := by
    intro y _
    have e : (K.T * Y.card / Z : ℝ) / Y.card = K.T / Z := by field_simp
    rw [e, hk, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ Zpos.le
    rw [← Nat.cast_sum, ← card_sigma]
    have : (X.sigma fun x ↦ (P x).filter fun i ↦ K.repl i x = y).card ≤ (range K.T).card := by
      refine card_le_card_of_injOn Sigma.snd (fun p hp ↦ ?_) fun p hp q hq e ↦ ?_
      · rw [mem_coe, mem_sigma, mem_filter] at hp
        have h1 := (eq_take_cons_drop (mP _ _ hp.2.1)).1
        exact mem_range.2 (lt_of_lt_of_le h1 (length_words_le h hp.1))
      · rw [mem_coe, mem_sigma, mem_filter] at hp hq
        obtain ⟨x, i⟩ := p
        obtain ⟨x', i'⟩ := q
        dsimp only at e hp hq
        subst e
        have : x = x' := repl_injective h (mP _ _ hp.2.1) (oP _ _ hp.2.1) (mP _ _ hq.2.1)
          (oP _ _ hq.2.1) (hp.2.2.trans hq.2.2.symm)
        rw [this]
    rw [card_range] at this
    exact_mod_cast this
  have main := sq_mean_sub_le X Y g k (A := c / Z) (B := K.T * Y.card / Z)
    (fun x _ y _ ↦ div_nonneg (Nat.cast_nonneg _) Zpos.le) mass rowb col
  have inv : 1 / Z ≤ M / c := by
    rw [div_le_div_iff₀ Zpos cpos, one_mul]
    exact cZ
  have AM : c / Z ≤ M := by
    rw [div_le_iff₀ Zpos]
    exact cZ
  have BM : K.T * Y.card / Z ≤ M * (K.T * Y.card / c) := by
    have := mul_le_mul_of_nonneg_left inv
      (show (0 : ℝ) ≤ K.T * Y.card by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
  have energy : ∑ x ∈ X, ∑ y ∈ Y, k x y * (g x - g y) ^ 2 ≤
      M * (K.E g a (up n a) / ((n a : ℕ) + 1)) := by
    have e : K.E g a (up n a) / ((n a : ℕ) + 1) =
        (∑ x ∈ X, ∑ i ∈ letterPlaces x (.inr a), (g x - g (K.repl i x)) ^ 2) / c := by
      unfold E
      rw [← hX, hc, div_div, mul_comm]
    have s : ∑ x ∈ X, ∑ y ∈ Y, k x y * (g x - g y) ^ 2 =
        (∑ x ∈ X, ∑ i ∈ P x, (g x - g (K.repl i x)) ^ 2) * (1 / Z) := by
      rw [sum_mul]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [mul_one_div]
      exact push x hx fun y ↦ (g x - g y) ^ 2
    have sub : ∑ x ∈ X, ∑ i ∈ P x, (g x - g (K.repl i x)) ^ 2 ≤
        ∑ x ∈ X, ∑ i ∈ letterPlaces x (.inr a), (g x - g (K.repl i x)) ^ 2 :=
      sum_le_sum fun x _ ↦
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    rw [e, s]
    refine (mul_le_mul sub inv (div_nonneg zero_le_one Zpos.le)
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq ?_
    ring
  have vX : 0 ≤ K.V g (up n a) := V_nonneg g _
  have vY : 0 ≤ K.V g n := V_nonneg g _
  change (K.F g (up n a) - K.F g n) ^ 2 ≤
    3 * (c / Z * K.V g (up n a) + ∑ x ∈ X, ∑ y ∈ Y, k x y * (g x - g y) ^ 2 +
      (K.T * Y.card / Z) * K.V g n) at main
  have m1 := mul_le_mul_of_nonneg_right AM vX
  have m2 := mul_le_mul_of_nonneg_right BM vY
  refine main.trans ?_
  have e : 3 * M * (K.V g (up n a) + K.E g a (up n a) / ((n a : ℕ) + 1) +
        (K.T * Y.card / c) * K.V g n) =
      3 * (M * K.V g (up n a) + M * (K.E g a (up n a) / ((n a : ℕ) + 1)) +
        M * (K.T * Y.card / c) * K.V g n) := by ring
  rw [e]
  linarith

/-- The density in the coupling is paid by the birth rate. -/
theorem birth_mul_density {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T)
    (hn : n ∈ K.typical) (hu : up n a ∈ K.typical) :
    K.birth a n * (K.T * (K.words n).card / (((n a : ℕ) + 1) * (K.words (up n a)).card))
      ≤ K.T * K.p a * 4 ^ K.t a := by
  have Xpos : (0 : ℝ) < (K.words (up n a)).card := by exact_mod_cast card_words_pos h hu
  have Ypos : (0 : ℝ) < (K.words n).card := by exact_mod_cast card_words_pos h hn
  have Ppos := P_pos h
  have b := law_balance h ha hn hu
  unfold law at b
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_left_inj' (sum_exact_pos h).ne', exact_eq_card h n, exact_eq_card h (up n a)] at b
  have e1 : ∏ c, K.p c ^ (up n a c : ℕ) = (∏ c, K.p c ^ (n c : ℕ)) * K.p a := by
    rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ _ (mem_univ a)]
    have e : ∏ c ∈ univ.erase a, K.p c ^ (up n a c : ℕ) =
        ∏ c ∈ univ.erase a, K.p c ^ (n c : ℕ) :=
      prod_congr rfl fun c hc ↦ by rw [up_other _ (mem_erase.1 hc).1]
    rw [e, up_same ha, pow_succ]
    ring
  have e2 : (K.T - K.k₂ n).toNat = (K.T - K.k₂ (up n a)).toNat + K.t a := by
    have h1 := k₂_up (K := K) ha
    have h2 := (typical_bounds h hu).2.2.2
    have h3 := (typical_bounds h hu).1
    have h4 := (typical_bounds h hu).2.1
    omega
  rw [e1, e2, pow_add] at b
  have Qpos : 0 < ∏ c, K.p c ^ (n c : ℕ) := prod_pos fun c _ ↦ pow_pos (h.p_pos c) _
  set Q := ∏ c, K.p c ^ (n c : ℕ)
  set R := K.P ^ (K.T - K.k₂ (up n a)).toNat with hR
  have Rpos : 0 < R := pow_pos Ppos _
  have key : K.birth a n * ((K.words n).card * K.P ^ K.t a) =
      K.p a * (((n a : ℕ) + 1) * (K.words (up n a)).card) := by
    refine mul_left_cancel₀ (mul_pos Qpos Rpos).ne' ?_
    linear_combination b
  have P4 : 1 ≤ (4 : ℝ) ^ K.t a * K.P ^ K.t a := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith [(P_bounds h).1])
  have hb := birth_nonneg h a n
  rw [mul_div_assoc', div_le_iff₀ (mul_pos (by positivity) Xpos)]
  have T0 : (0 : ℝ) ≤ K.T := Nat.cast_nonneg _
  calc K.birth a n * (K.T * (K.words n).card)
      = K.T * (K.birth a n * (K.words n).card) * 1 := by ring
    _ ≤ K.T * (K.birth a n * (K.words n).card) * ((4 : ℝ) ^ K.t a * K.P ^ K.t a) :=
        mul_le_mul_of_nonneg_left P4 (mul_nonneg T0 (mul_nonneg hb Ypos.le))
    _ = K.T * 4 ^ K.t a * (K.birth a n * ((K.words n).card * K.P ^ K.t a)) := by ring
    _ = K.T * K.p a * 4 ^ K.t a * (((n a : ℕ) + 1) * (K.words (up n a)).card) := by
        rw [key]
        ring

end Kinds

end ColdIsing.Words
