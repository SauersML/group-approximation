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
kind `a` and quiet ends; their total weight is `Kinds.exact n`. The move `Kinds.repl` replaces one
defect by signs with the same displacement. The paper replaces a longer block by a random word;
replacing the defect alone already gives a coupling with bounded densities.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] {K : Kinds A}

/-- The numbers of the letters of the words with the numbers `n` of defects. -/
def cnt (K : Kinds A) (n : A → Fin (K.T + 1)) : Bool ⊕ A → ℕ
  | .inl true => ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat
  | .inl false => ((K.T - K.Y - K.k₂ n + K.k₃ n) / 2).toNat
  | .inr a => n a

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
  unfold words
  split_ifs with h
  · rw [mem_filter, mem_lists]
    exact (and_iff_right h).symm
  · simp [h]

/-- The signs that replace a defect. -/
def signsBlock (K : Kinds A) (a : A) : List (Bool ⊕ A) :=
  List.replicate (((K.t a : ℤ) + K.s a) / 2).toNat (.inl true) ++
    List.replicate (((K.t a : ℤ) - K.s a) / 2).toNat (.inl false)

/-- Replace the defect at the place `i`, if there is one, by signs. -/
def repl (K : Kinds A) (i : ℕ) (w : List (Bool ⊕ A)) : List (Bool ⊕ A) :=
  match w[i]? with
  | some (.inr a) => w.take i ++ K.signsBlock a ++ w.drop (i + 1)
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
  set c₁ : Option A → ℕ := fun o ↦ o.elim I fun a ↦ (n a : ℕ) with hc₁
  set c₂ : Bool → ℕ := fun b ↦ cond b u v with hc₂
  have s1 : ∑ o, c₁ o = I + k := by
    rw [Fintype.sum_option]
    rfl
  have s2 : ∑ b, c₂ b = u + v := Fintype.sum_bool _
  set z : List (Option A) := List.replicate K.l₁ none with hz
  have bij : (K.words n).card = ((lists c₁) ×ˢ (lists c₂)).card := by
    have key : ∀ m σ, m ∈ lists c₁ → σ ∈ lists c₂ →
        fill (z ++ m ++ z) σ ∈ K.words n ∧ shape (fill (z ++ m ++ z) σ) = z ++ m ++ z ∧
          signs (fill (z ++ m ++ z) σ) = σ := by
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
      refine ⟨mem_words.2 ⟨hf, fun x ↦ ?_, ?_⟩, e1, e2⟩
      · cases x with
        | inl b =>
          rw [count_inl, e2, mem_lists.1 hσ]
          cases b <;> rfl
        | inr a =>
          have e : c₁ (some a) = n a := rfl
          rw [count_inr, e1, List.count_append, List.count_append, cz, if_neg (by simp),
            mem_lists.1 hm, e, zero_add, add_zero]
          rfl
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
    · obtain ⟨-, hc, hq⟩ := mem_words.1 hw
      have lw : w.length = u + v + k := by
        rw [← sum_count_eq w, sum_congr rfl fun x _ ↦ hc x, sum_cnt]
      have lsig : (signs w).length = u + v := by
        rw [← sum_count_eq (signs w), Fintype.sum_bool, ← count_inl, ← count_inl, hc, hc]
        rfl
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
          have e : c₁ (some a) = n a := rfl
          have e' : K.cnt n (.inr a) = n a := rfl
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
  change (lists c₁).card * (I.factorial * ∏ a, (n a : ℕ).factorial) = _ at m1
  change (lists c₂).card * (u.factorial * v.factorial) = _ at m2
  have r1 : ((lists c₁).card : ℝ) * ((I.factorial : ℝ) * ∏ a, ((n a : ℕ).factorial : ℝ)) =
      (I + k).factorial := by exact_mod_cast m1
  have r2 : ((lists c₂).card : ℝ) * ((u.factorial : ℝ) * v.factorial) = (u + v).factorial := by
    exact_mod_cast m2
  have f : ∀ j : ℕ, ((j.factorial : ℕ) : ℝ) ≠ 0 := fun j ↦ by exact_mod_cast j.factorial_ne_zero
  have fp : ∏ a, ((n a : ℕ).factorial : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun a _ ↦ f _
  rw [bij, card_product, Nat.cast_mul, hIk, hN, Nat.cast_add_choose, ← r1, ← r2]
  have := f I
  have := f u
  have := f v
  field_simp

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
    | .inl true => (((K.t a : ℤ) + K.s a) / 2).toNat
    | .inl false => (((K.t a : ℤ) - K.s a) / 2).toNat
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

/-- Replacing a defect by signs gives a word with one defect less. -/
theorem repl_mem {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T)
    (hn : n ∈ K.typical) {w : List (Bool ⊕ A)} (hw : w ∈ K.words (up n a)) {i : ℕ}
    (hi : w[i]? = some (.inr a)) : K.repl i w ∈ K.words n := by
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
  obtain ⟨hil, hsplit⟩ := eq_take_cons_drop hi
  set pre := w.take i with hpre
  set post := w.drop (i + 1) with hpost
  have lpre : pre.length = i := by rw [hpre, List.length_take]; omega
  have er : K.repl i w = pre ++ K.signsBlock a ++ post := by
    unfold repl
    rw [hi]
  have ht := h.t_pos a
  have hs := abs_le.1 (h.s_le a)
  obtain ⟨j, hj⟩ := h.even_ts a
  have lb : (K.signsBlock a).length = K.t a := by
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
    rw [hsplit, List.count_append, List.count_cons] at h1
    rw [List.count_append, List.count_append, count_signsBlock h]
    have e2 := k₂_up (K := K) ha
    have e3 := k₃_up (K := K) ha
    obtain ⟨-, u0, v0⟩ := hfn
    obtain ⟨-, u1, v1⟩ := hf
    obtain ⟨m, hm⟩ := h.even_TY
    obtain ⟨r, hr⟩ := even_k h n
    rcases x with (_ | _) | b
    · have c1 : K.cnt n (.inl false) = ((K.T - K.Y - K.k₂ n + K.k₃ n) / 2).toNat := rfl
      have c2 : K.cnt (up n a) (.inl false) =
        ((K.T - K.Y - K.k₂ (up n a) + K.k₃ (up n a)) / 2).toNat := rfl
      rw [c2, e2, e3] at h1
      rw [e2, e3] at v1
      simp only [beq_iff_eq, reduceCtorEq, if_false] at h1
      dsimp only
      omega
    · have c1 : K.cnt n (.inl true) = ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat := rfl
      have c2 : K.cnt (up n a) (.inl true) =
        ((K.T + K.Y - K.k₂ (up n a) - K.k₃ (up n a)) / 2).toNat := rfl
      rw [c2, e2, e3] at h1
      rw [e2, e3] at u1
      simp only [beq_iff_eq, reduceCtorEq, if_false] at h1
      dsimp only
      omega
    · have c1 : K.cnt n (.inr b) = n b := rfl
      have c2 : K.cnt (up n a) (.inr b) = up n a b := rfl
      rw [c2] at h1
      dsimp only
      rw [c1]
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
    have len : (pre ++ K.signsBlock a ++ post).length = pre.length + K.t a + post.length := by
      rw [List.length_append, List.length_append, lb]
    have lw : w.length = i + 1 + post.length := by
      conv_lhs => rw [hsplit]
      rw [List.length_append, List.length_cons, lpre]
      omega
    rw [len, lpre]
    rcases lt_or_ge q i with c | c
    · rw [List.append_assoc, List.getElem?_append_left (by omega)] at hqb
      have := hq q b (by rw [hsplit, List.getElem?_append_left (by omega)]; exact hqb)
      omega
    rcases lt_or_ge q (i + K.t a) with c' | c'
    · rw [List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega)] at hqb
      exact absurd rfl (nb _ (List.mem_of_getElem? hqb) b)
    · rw [List.getElem?_append_right (by rw [List.length_append, lpre, lb]; exact c'),
        List.length_append, lpre, lb] at hqb
      have e : w[i + 1 + (q - (i + K.t a))]? = some (.inr b) := by
        rw [hpost, List.getElem?_drop] at hqb
        exact hqb
      have := hq _ b e
      omega

theorem repl_injective {a : A} {i : ℕ} {x x' : List (Bool ⊕ A)} (hx : x[i]? = some (.inr a))
    (hx' : x'[i]? = some (.inr a)) (e : K.repl i x = K.repl i x') : x = x' := by
  obtain ⟨l1, s1⟩ := eq_take_cons_drop hx
  obtain ⟨l2, s2⟩ := eq_take_cons_drop hx'
  unfold repl at e
  rw [hx, hx'] at e
  dsimp only at e
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [List.length_take, List.length_take]; omega)
  have e3 := List.append_cancel_left e2
  rw [s1, s2, e1, e3]

/-- The mean of `g` over the words with the numbers `n`. -/
noncomputable def F (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) (n : A → Fin (K.T + 1)) : ℝ :=
  (∑ x ∈ K.words n, g x) / (K.words n).card

/-- The variance of `g` over the words with the numbers `n`. -/
noncomputable def V (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) (n : A → Fin (K.T + 1)) : ℝ :=
  (∑ x ∈ K.words n, (g x - K.F g n) ^ 2) / (K.words n).card

/-- The mean squared change of `g` when a defect of the words with the numbers `n` is replaced. -/
noncomputable def E (K : Kinds A) (g : List (Bool ⊕ A) → ℝ) (n : A → Fin (K.T + 1)) : ℝ :=
  (∑ x ∈ K.words n, ∑ i ∈ range K.T, (g x - g (K.repl i x)) ^ 2) / (K.words n).card

omit h in
theorem V_nonneg (g : List (Bool ⊕ A) → ℝ) (n : A → Fin (K.T + 1)) : 0 ≤ K.V g n :=
  div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

omit h in
theorem E_nonneg (g : List (Bool ⊕ A) → ℝ) (n : A → Fin (K.T + 1)) : 0 ≤ K.E g n :=
  div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- **One more defect.** -/
theorem sq_F_sub_le (g : List (Bool ⊕ A) → ℝ) {n : A → Fin (K.T + 1)} {a : A}
    (ha : (n a : ℕ) < K.T) (hn : n ∈ K.typical) (hu : up n a ∈ K.typical) :
    (K.F g (up n a) - K.F g n) ^ 2 ≤
      3 * (K.V g (up n a) + K.E g (up n a) / ((n a : ℕ) + 1) +
        (K.T * (K.words n).card / (((n a : ℕ) + 1) * (K.words (up n a)).card)) * K.V g n) := by
  set X := K.words (up n a) with hX
  set Y := K.words n with hY
  have Xpos : (0 : ℝ) < X.card := by exact_mod_cast card_words_pos h hu
  have Ypos : (0 : ℝ) < Y.card := by exact_mod_cast card_words_pos h hn
  set c : ℝ := ((n a : ℕ) + 1) * X.card with hc
  have cpos : 0 < c := mul_pos (by positivity) Xpos
  set P : List (Bool ⊕ A) → Finset ℕ := fun x ↦ places x (.inr a) with hP
  have mP : ∀ x, ∀ i ∈ P x, x[i]? = some (.inr a) := fun x i hi ↦ (mem_filter.1 hi).2
  have cP : ∀ x ∈ X, (P x).card = (n a : ℕ) + 1 := by
    intro x hx
    rw [hP]
    dsimp only
    rw [card_places, (mem_words.1 hx).2.1]
    exact up_same ha
  have into : ∀ x ∈ X, ∀ i ∈ P x, K.repl i x ∈ Y := fun x hx i hi ↦
    repl_mem h ha hn hx (mP x i hi)
  set k : List (Bool ⊕ A) → List (Bool ⊕ A) → ℝ := fun x y ↦
    (((P x).filter fun i ↦ K.repl i x = y).card : ℝ) / c with hk
  have push : ∀ x ∈ X, ∀ f : List (Bool ⊕ A) → ℝ,
      ∑ y ∈ Y, k x y * f y = (∑ i ∈ P x, f (K.repl i x)) / c := by
    intro x hx f
    rw [← sum_fiberwise_of_maps_to (into x hx) fun i ↦ f (K.repl i x), sum_div]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, hk]
    ring
  have row : ∀ x ∈ X, ∑ y ∈ Y, k x y = 1 / X.card := by
    intro x hx
    have h1 := push x hx fun _ ↦ 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h1
    rw [h1, cP x hx, hc]
    have : ((n a : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have mass : ∑ x ∈ X, ∑ y ∈ Y, k x y = 1 := by
    rw [sum_congr rfl row, sum_const, nsmul_eq_mul, mul_one_div, div_self Xpos.ne']
  have col : ∀ y ∈ Y, ∑ x ∈ X, k x y ≤ (K.T * Y.card / c) / Y.card := by
    intro y _
    have e : (K.T * Y.card / c : ℝ) / Y.card = K.T / c := by field_simp
    rw [e, hk, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ cpos.le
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
        have : x = x' := repl_injective h (mP _ _ hp.2.1) (mP _ _ hq.2.1)
          (hp.2.2.trans hq.2.2.symm)
        rw [this]
    rw [card_range] at this
    exact_mod_cast this
  have main := sq_mean_sub_le X Y g k (A := 1) (B := K.T * Y.card / c)
    (fun x _ y _ ↦ div_nonneg (Nat.cast_nonneg _) cpos.le) mass
    (fun x hx ↦ (row x hx).le) col
  have energy : ∑ x ∈ X, ∑ y ∈ Y, k x y * (g x - g y) ^ 2 ≤ K.E g (up n a) / ((n a : ℕ) + 1) := by
    have e : K.E g (up n a) / ((n a : ℕ) + 1) =
        ∑ x ∈ X, (∑ i ∈ range K.T, (g x - g (K.repl i x)) ^ 2) / c := by
      unfold E
      rw [← hX, ← sum_div, hc, div_div, mul_comm]
    rw [e]
    refine sum_le_sum fun x hx ↦ ?_
    rw [push x hx fun y ↦ (g x - g y) ^ 2]
    refine div_le_div_of_nonneg_right ?_ cpos.le
    refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ sq_nonneg _
    have h1 := (eq_take_cons_drop (mP _ _ hi)).1
    exact mem_range.2 (lt_of_lt_of_le h1 (length_words_le h hx))
  rw [one_mul] at main
  change (K.F g (up n a) - K.F g n) ^ 2 ≤
    3 * (K.V g (up n a) + ∑ x ∈ X, ∑ y ∈ Y, k x y * (g x - g y) ^ 2 +
      (K.T * Y.card / c) * K.V g n) at main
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
