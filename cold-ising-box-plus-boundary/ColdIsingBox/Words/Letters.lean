/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Renewal
public import ColdIsingBox.Words.Tail
public import ColdIsingBox.Words.TrueStep

/-!
# The letters of a strip model, and their weights

A **strip model** has finitely many kinds of decorated strips `τ`, each with a positive weight, a
size and a displacement; the two unit squares are `Bool`, of weight `1`, size `1` and displacement
`±1`.  The defects are the irreducible blocks of more than one strip (`Words/Renewal.lean`) of size
at most `l`.  After the normalization `lam` of the weight of a strip, these are the defects of a
`Kinds` (`Strips.kinds`), the weight of a word is `lam` to its duration times the product of the
weights of its strips (`Strips.wwt_kinds`), the words are exactly the strip sequences whose blocks
are signs or defects (`Strips.expand_inj`, `Strips.exists_expand`), the tail bound of `Kinds.Good`
holds if decorated strips are heavy to make (`Strips.good`), and `Kinds.Symm` holds if the strips
have the reflection (`Strips.symm`).
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Words

open Finset

/-- The decorated strips: weight, size, displacement. -/
structure Strips (τ : Type*) where
  q : τ → ℝ
  sz : τ → ℕ
  d : τ → ℤ
  /-- which blocks of strips can occur as defects (the realizable ones) -/
  ok : List (Bool ⊕ τ) → Prop := fun _ ↦ True

namespace Strips

variable {τ : Type*} [Fintype τ] [DecidableEq τ] (S : Strips τ)

/-- A strip is simple if it is a unit square. -/
def Simple (x : Bool ⊕ τ) : Prop := x.isLeft = true

def weight1 : Bool ⊕ τ → ℝ
  | .inl _ => 1
  | .inr t => S.q t

def size1 : Bool ⊕ τ → ℕ
  | .inl _ => 1
  | .inr t => S.sz t

def disp1 : Bool ⊕ τ → ℤ
  | .inl true => 1
  | .inl false => -1
  | .inr t => S.d t

/-- The weight of a block. -/
noncomputable def W (b : List (Bool ⊕ τ)) : ℝ := (b.map S.weight1).prod

/-- Its size. -/
def bsize (b : List (Bool ⊕ τ)) : ℕ := (b.map S.size1).sum

/-- Its displacement. -/
def bdisp (b : List (Bool ⊕ τ)) : ℤ := (b.map S.disp1).sum

/-- A defect: an allowed irreducible block of at least two strips, of size at most `l`, whose
displacement has the parity of its duration. -/
def IsDefect (r l : ℕ) (b : List (Bool ⊕ τ)) : Prop :=
  Irreducible Simple r b ∧ 1 < b.length ∧ S.bsize b ≤ l ∧
    Even ((b.length : ℤ) + S.bdisp b) ∧ S.ok b

open scoped Classical in
/-- All defects. -/
noncomputable def alphabet (r l : ℕ) : Finset (List (Bool ⊕ τ)) :=
  ((range (l + 1)).biUnion fun n ↦
    (univ : Finset (Fin n → Bool ⊕ τ)).image List.ofFn).filter (S.IsDefect r l)

/-- The kinds of defects. -/
abbrev Letter (r l : ℕ) := ↥(S.alphabet r l)

/-- The assumptions on a strip model. -/
structure Good : Prop where
  q_pos : ∀ t, 0 < S.q t
  sz_pos : ∀ t, 1 ≤ S.sz t
  d_le : ∀ t, |S.d t| ≤ S.sz t

variable {S}

theorem length_le_bsize (h : S.Good) (b : List (Bool ⊕ τ)) : b.length ≤ S.bsize b := by
  induction b with
  | nil => simp
  | cons x b ih =>
    have e : S.bsize (x :: b) = S.size1 x + S.bsize b := by simp [bsize]
    have : 1 ≤ S.size1 x := by
      rcases x with c | t
      · exact le_rfl
      · exact h.sz_pos t
    rw [e, List.length_cons]
    omega

theorem abs_bdisp_le (h : S.Good) (b : List (Bool ⊕ τ)) : |S.bdisp b| ≤ (S.bsize b : ℤ) := by
  induction b with
  | nil => simp [bdisp, bsize]
  | cons x b ih =>
    have e : S.bsize (x :: b) = S.size1 x + S.bsize b := by simp [bsize]
    have f : S.bdisp (x :: b) = S.disp1 x + S.bdisp b := by simp [bdisp]
    have one : |S.disp1 x| ≤ (S.size1 x : ℤ) := by
      rcases x with c | t
      · cases c <;> simp [disp1, size1]
      · exact h.d_le t
    rw [e, f, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add one ih)

theorem mem_alphabet (h : S.Good) {r l : ℕ} {b : List (Bool ⊕ τ)} :
    b ∈ S.alphabet r l ↔ S.IsDefect r l b := by
  classical
  unfold alphabet
  rw [mem_filter, mem_biUnion]
  refine ⟨fun x ↦ x.2, fun x ↦ ⟨⟨b.length, mem_range.2 ?_, mem_image.2 ⟨fun i ↦ b[(i : ℕ)],
    mem_univ _, List.ofFn_getElem⟩⟩, x⟩⟩
  have := length_le_bsize h b
  have := x.2.2.1
  omega

theorem W_pos (h : S.Good) (b : List (Bool ⊕ τ)) : 0 < S.W b := by
  refine List.prod_pos fun y hy ↦ ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  rcases x with c | t
  · exact one_pos
  · exact h.q_pos t

theorem W_append (a b : List (Bool ⊕ τ)) : S.W (a ++ b) = S.W a * S.W b := by simp [W]

theorem bdisp_append (a b : List (Bool ⊕ τ)) : S.bdisp (a ++ b) = S.bdisp a + S.bdisp b := by
  simp [bdisp]

variable (S) in
/-- The total weight of signs and defects when a strip is weighted by `x`. -/
noncomputable def total (r l : ℕ) (x : ℝ) : ℝ :=
  2 * x + ∑ b : S.Letter r l, S.W b.1 * x ^ b.1.length

theorem exists_lam (h : S.Good) (r l : ℕ) : ∃ x : ℝ, 0 < x ∧ x ≤ 1 / 2 ∧ S.total r l x = 1 := by
  have cont : Continuous (S.total r l) := by
    unfold total
    fun_prop
  have h0 : S.total r l 0 = 0 := by
    unfold total
    rw [sum_eq_zero fun b _ ↦ ?_]
    · ring
    have := ((mem_alphabet h).1 b.2).2.1
    rw [zero_pow (by omega), mul_zero]
  have h1 : 1 ≤ S.total r l (1 / 2) := by
    unfold total
    have : 0 ≤ ∑ b : S.Letter r l, S.W b.1 * (1 / 2 : ℝ) ^ b.1.length :=
      sum_nonneg fun b _ ↦ mul_nonneg (W_pos h _).le (by positivity)
    linarith
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) cont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (S.total r l 0) (S.total r l (1 / 2)) from
      ⟨by rw [h0]; exact zero_le_one, h1⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 fun z ↦ ?_, hx.2, e⟩
  rw [← z, h0] at e
  exact zero_ne_one e

variable (S) in
open scoped Classical in
/-- The normalized weight of a unit square. -/
noncomputable def lam (r l : ℕ) : ℝ :=
  if h : ∃ x : ℝ, 0 < x ∧ x ≤ 1 / 2 ∧ S.total r l x = 1 then h.choose else 0

theorem lam_spec (h : S.Good) (r l : ℕ) :
    0 < S.lam r l ∧ S.lam r l ≤ 1 / 2 ∧ S.total r l (S.lam r l) = 1 := by
  unfold lam
  rw [dif_pos (exists_lam h r l)]
  exact (exists_lam h r l).choose_spec

variable (S) in
/-- **The kinds of defects of a strip model**, for words of duration `T` and displacement `Y`. -/
noncomputable def kinds (r l T : ℕ) (Y : ℤ) (l₁ : ℕ) : Kinds (S.Letter r l) where
  p b := S.W b.1 * S.lam r l ^ b.1.length
  t b := b.1.length
  s b := S.bdisp b.1
  w b := S.bsize b.1
  T := T
  Y := Y
  l₁ := l₁
  l := l

theorem P_kinds (h : S.Good) (r l T : ℕ) (Y : ℤ) (l₁ : ℕ) :
    (S.kinds r l T Y l₁).P = S.lam r l := by
  have e := (lam_spec h r l).2.2
  unfold total at e
  unfold Kinds.P kinds
  simp only
  linarith

variable (S) in
/-- The strips of a letter. -/
def strips (r l : ℕ) : Bool ⊕ S.Letter r l → List (Bool ⊕ τ)
  | .inl c => [.inl c]
  | .inr b => b.1

variable (S) in
/-- The strips of a word. -/
def expand (r l : ℕ) (w : List (Bool ⊕ S.Letter r l)) : List (Bool ⊕ τ) :=
  (w.map (S.strips r l)).flatten

theorem expand_cons {r l : ℕ} (x : Bool ⊕ S.Letter r l) (w : List (Bool ⊕ S.Letter r l)) :
    S.expand r l (x :: w) = S.strips r l x ++ S.expand r l w := by
  simp [expand]

theorem expand_append {r l : ℕ} (u v : List (Bool ⊕ S.Letter r l)) :
    S.expand r l (u ++ v) = S.expand r l u ++ S.expand r l v := by
  simp [expand]

theorem dur_kinds {r l T : ℕ} {Y : ℤ} {l₁ : ℕ} (x : Bool ⊕ S.Letter r l) :
    (S.kinds r l T Y l₁).dur x = (S.strips r l x).length := by
  rcases x with c | b <;> rfl

theorem disp_kinds {r l T : ℕ} {Y : ℤ} {l₁ : ℕ} (x : Bool ⊕ S.Letter r l) :
    (S.kinds r l T Y l₁).disp x = S.bdisp (S.strips r l x) := by
  rcases x with c | b
  · cases c <;> simp [Kinds.disp, strips, bdisp, disp1]
  · rfl

theorem wt_kinds (h : S.Good) {r l T : ℕ} {Y : ℤ} {l₁ : ℕ} (x : Bool ⊕ S.Letter r l) :
    (S.kinds r l T Y l₁).wt x =
      S.lam r l ^ (S.strips r l x).length * S.W (S.strips r l x) := by
  rcases x with c | b
  · simp [Kinds.wt, strips, W, weight1, P_kinds h]
  · exact mul_comm _ _

theorem wdur_kinds {r l T : ℕ} {Y : ℤ} {l₁ : ℕ} (w : List (Bool ⊕ S.Letter r l)) :
    (S.kinds r l T Y l₁).wdur w = (S.expand r l w).length := by
  induction w with
  | nil => simp [Kinds.wdur, expand]
  | cons x w ih =>
    have e : (S.kinds r l T Y l₁).wdur (x :: w) =
        (S.kinds r l T Y l₁).dur x + (S.kinds r l T Y l₁).wdur w := by simp [Kinds.wdur]
    rw [e, ih, dur_kinds, expand_cons, List.length_append]

theorem wdisp_kinds {r l T : ℕ} {Y : ℤ} {l₁ : ℕ} (w : List (Bool ⊕ S.Letter r l)) :
    (S.kinds r l T Y l₁).wdisp w = S.bdisp (S.expand r l w) := by
  induction w with
  | nil => simp [Kinds.wdisp, expand, bdisp]
  | cons x w ih =>
    have e : (S.kinds r l T Y l₁).wdisp (x :: w) =
        (S.kinds r l T Y l₁).disp x + (S.kinds r l T Y l₁).wdisp w := by simp [Kinds.wdisp]
    rw [e, ih, disp_kinds, expand_cons, bdisp_append]

/-- **The weight of a word** is that of its strips, up to the factor `lam ^ duration`. -/
theorem wwt_kinds (h : S.Good) {r l T : ℕ} {Y : ℤ} {l₁ : ℕ} (w : List (Bool ⊕ S.Letter r l)) :
    (S.kinds r l T Y l₁).wwt w =
      S.lam r l ^ (S.expand r l w).length * S.W (S.expand r l w) := by
  induction w with
  | nil => simp [Kinds.wwt, expand, W]
  | cons x w ih =>
    have e : (S.kinds r l T Y l₁).wwt (x :: w) =
        (S.kinds r l T Y l₁).wt x * (S.kinds r l T Y l₁).wwt w := by simp [Kinds.wwt]
    rw [e, ih, wt_kinds h, expand_cons, List.length_append, pow_add, W_append]
    ring

/-! ## The words are the strip sequences -/

theorem irreducible_sign {r : ℕ} (c : Bool) :
    Irreducible (σ := Bool ⊕ τ) Simple r [.inl c] := by
  have all : ∀ j, Renewal (Simple (τ := τ)) r [(.inl c : Bool ⊕ τ)] j := by
    intro j i y hi _ _
    have : y = .inl c := List.mem_singleton.1 (List.mem_of_getElem? hi)
    subst this
    rfl
  exact ⟨List.cons_ne_nil _ _, all _, all _, fun j j0 j1 ↦ by simp at j1; omega⟩

theorem irreducible_strips (h : S.Good) {r l : ℕ} (x : Bool ⊕ S.Letter r l) :
    Irreducible Simple r (S.strips r l x) := by
  rcases x with c | b
  · exact irreducible_sign c
  · exact ((mem_alphabet h).1 b.2).1

theorem strips_inj (h : S.Good) {r l : ℕ} : Function.Injective (S.strips r l) := by
  have long : ∀ b : S.Letter r l, b.1.length ≠ 1 := fun b ↦ by
    have := ((mem_alphabet h).1 b.2).2.1
    omega
  rintro (c | b) (c' | b') e
  · simp only [strips, List.cons.injEq, Sum.inl.injEq, and_true] at e
    rw [e]
  · exact absurd (congrArg List.length e).symm (long b')
  · exact absurd (congrArg List.length e) (long b)
  · exact congrArg Sum.inr (Subtype.ext e)

theorem expand_inj (h : S.Good) {r l : ℕ} : Function.Injective (S.expand r l) := by
  intro v w e
  have irr : ∀ u : List (Bool ⊕ S.Letter r l), ∀ b ∈ u.map (S.strips r l),
      Irreducible Simple r b := by
    intro u b hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
    exact irreducible_strips h x
  exact List.map_injective_iff.2 (strips_inj h) (flatten_inj (irr v) (irr w) e)

/-- Every strip sequence with renewals at its ends, all of whose irreducible blocks are signs or
defects, is the sequence of a word. -/
theorem exists_expand {r l : ℕ} (hr : 1 ≤ r) (h : S.Good) (x : List (Bool ⊕ τ))
    (h₀ : Renewal Simple r x 0) (h₁ : Renewal Simple r x x.length)
    (hb : ∀ a b c, x = a ++ b ++ c → Irreducible Simple r b → 1 < b.length → S.IsDefect r l b) :
    ∃ w : List (Bool ⊕ S.Letter r l), S.expand r l w = x := by
  obtain ⟨bs, irr, e⟩ := exists_parse x h₀ h₁
  have each : ∀ b ∈ bs, ∃ y : Bool ⊕ S.Letter r l, S.strips r l y = b := by
    intro b hbm
    have i := irr b hbm
    rcases Nat.lt_or_ge 1 b.length with long | short
    · obtain ⟨a, c, e'⟩ := List.append_of_mem hbm
      have d := hb a.flatten b c.flatten (by rw [← e, e']; simp) i long
      exact ⟨.inr ⟨b, (mem_alphabet h).2 d⟩, rfl⟩
    · have pos := List.length_pos_of_ne_nil i.ne
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (show b.length = 1 by omega)
      have s : Simple y := i.left 0 y rfl (Nat.zero_le _) (by omega)
      rcases y with c | t
      · exact ⟨.inl c, rfl⟩
      · exact absurd s (by simp [Simple])
  have : ∀ cs : List (List (Bool ⊕ τ)), (∀ b ∈ cs, ∃ y : Bool ⊕ S.Letter r l,
      S.strips r l y = b) → ∃ w : List (Bool ⊕ S.Letter r l), w.map (S.strips r l) = cs := by
    intro cs
    induction cs with
    | nil => exact fun _ ↦ ⟨[], rfl⟩
    | cons b cs ih =>
      intro hcs
      obtain ⟨y, ey⟩ := hcs b List.mem_cons_self
      obtain ⟨w, ew⟩ := ih fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)
      exact ⟨y :: w, by rw [List.map_cons, ey, ew]⟩
  obtain ⟨w, ew⟩ := this bs each
  exact ⟨w, by unfold expand; rw [ew, e]⟩

/-! ## The tail bound -/

/-- The number of decorated strips in a block. -/
def marked (b : List (Bool ⊕ τ)) : ℕ := b.countP fun x ↦ x.isRight

/-- The sizes of the decorated strips in a block. -/
def excess (S : Strips τ) (b : List (Bool ⊕ τ)) : ℕ := (b.map (Sum.elim (fun _ ↦ 0) S.sz)).sum

theorem marked_le_excess (h : S.Good) (b : List (Bool ⊕ τ)) : marked b ≤ S.excess b := by
  induction b with
  | nil => simp [marked, excess]
  | cons x b ih =>
    rcases x with c | t
    · simpa [marked, excess] using ih
    · have := h.sz_pos t
      simp only [marked, excess, List.countP_cons, List.map_cons, List.sum_cons, Sum.isRight_inr,
        Sum.elim_inr, if_true] at ih ⊢
      omega

theorem bsize_le (b : List (Bool ⊕ τ)) : S.bsize b ≤ b.length + S.excess b := by
  induction b with
  | nil => simp [bsize, excess]
  | cons x b ih =>
    rcases x with c | t <;>
      simp only [bsize, excess, List.map_cons, List.sum_cons, size1, Sum.elim_inl, Sum.elim_inr,
        List.length_cons] at ih ⊢ <;> omega

theorem card_marked (b : List (Bool ⊕ τ)) :
    ((range b.length).filter fun i ↦ ∃ y, b[i]? = some y ∧ y.isRight = true).card ≤
      marked b := by
  induction b using List.reverseRecOn with
  | nil => simp [marked]
  | append_singleton b x ih =>
    have e : ((range (b ++ [x]).length).filter fun i ↦
          ∃ y, (b ++ [x])[i]? = some y ∧ y.isRight = true) ⊆
        ((range b.length).filter fun i ↦ ∃ y, b[i]? = some y ∧ y.isRight = true) ∪
          (if x.isRight = true then {b.length} else ∅) := by
      intro i hi
      obtain ⟨hi, y, e, m⟩ := mem_filter.1 hi
      rw [mem_range, List.length_append, List.length_singleton] at hi
      rw [mem_union]
      rcases Nat.lt_or_ge i b.length with l | l
      · rw [List.getElem?_append_left l] at e
        exact Or.inl (mem_filter.2 ⟨mem_range.2 l, y, e, m⟩)
      · have ei : i = b.length := by omega
        subst ei
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at e
        subst e
        rw [if_pos m]
        exact Or.inr (mem_singleton_self _)
    refine (card_le_card e).trans ((card_union_le _ _).trans ?_)
    have m : marked (b ++ [x]) = marked b + if x.isRight = true then 1 else 0 := by
      simp [marked, List.countP_cons]
    rw [m]
    refine Nat.add_le_add ih ?_
    split_ifs <;> simp

/-- **An irreducible block is mostly marked.** -/
theorem length_le_marked {r : ℕ} {b : List (Bool ⊕ τ)} (hb : Irreducible Simple r b)
    (long : 1 < b.length) : b.length ≤ (2 * r + 1) * marked b := by
  set I := (range b.length).filter fun i ↦ ∃ y, b[i]? = some y ∧ y.isRight = true with hI
  have cover : Ico 1 b.length ⊆ I.biUnion fun i ↦ Ioc (i - r) (i + r) := by
    intro j hj
    obtain ⟨j0, j1⟩ := mem_Ico.1 hj
    have n := hb.inside j (by omega) j1
    unfold Renewal at n
    push Not at n
    obtain ⟨i, y, e, a, c, s⟩ := n
    have hl := (List.getElem?_eq_some_iff.1 e).1
    refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_range.2 hl, y, e, ?_⟩, mem_Ioc.2 ⟨by omega, a⟩⟩
    rcases y with v | v
    · exact absurd rfl s
    · rfl
  have h₁ := (card_le_card cover).trans
    (card_biUnion_le_card_mul _ _ (2 * r) fun i _ ↦ by rw [Nat.card_Ioc]; omega)
  rw [Nat.card_Ico] at h₁
  have h₂ : I.card ≤ marked b := card_marked b
  have h₃ := h₁.trans (Nat.mul_le_mul_right _ h₂)
  have h₄ : 1 ≤ marked b := by
    by_contra c
    have : marked b = 0 := by omega
    rw [this, Nat.zero_mul] at h₃
    omega
  have e : (2 * r + 1) * marked b = 2 * r * marked b + marked b := by ring
  have e' : marked b * (2 * r) = 2 * r * marked b := by ring
  rw [e'] at h₃
  rw [e]
  omega

theorem W_le (h : S.Good) {β : ℝ} (hq : ∀ t, S.q t ≤ Real.exp (-β * S.sz t))
    (b : List (Bool ⊕ τ)) : S.W b ≤ Real.exp (-β * S.excess b) := by
  induction b with
  | nil => simp [W, excess]
  | cons x b ih =>
    have e : S.W (x :: b) = S.weight1 x * S.W b := by simp [W]
    rcases x with c | t
    · have e' : S.excess (.inl c :: b) = S.excess b := by simp [excess]
      rw [e, e']
      simpa [weight1] using ih
    · have e' : S.excess (.inr t :: b) = S.sz t + S.excess b := by simp [excess]
      rw [e, e', Nat.cast_add, mul_add, Real.exp_add]
      exact mul_le_mul (hq t) ih (W_pos h b).le (Real.exp_pos _).le

/-- The number of blocks of size `n`. -/
theorem card_bsize_le (h : S.Good) {c : ℝ}
    (hc : 2 * Real.exp (-c) + ∑ t, Real.exp (-c * S.sz t) ≤ 1) (n : ℕ)
    (B : Finset (List (Bool ⊕ τ))) (hB : ∀ b ∈ B, S.bsize b = n) :
    (B.card : ℝ) ≤ Real.exp (c * n) := by
  have one : ∑ x : Bool ⊕ τ, Real.exp (-c * S.size1 x) ≤ 1 := by
    rw [Fintype.sum_sum_type]
    simp only [size1, Nat.cast_one, mul_one, sum_const, card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat]
    exact hc
  have free : ∀ v ∈ B, ∀ w ∈ B, v <+: w → v = w := by
    rintro v hv w hw ⟨u, rfl⟩
    have e : S.bsize (v ++ u) = S.bsize v + S.bsize u := by simp [bsize]
    rw [hB _ hw, hB _ hv] at e
    have := length_le_bsize h u
    have u0 : u = [] := List.length_eq_zero_iff.1 (by omega)
    rw [u0, List.append_nil]
  have k := kraft (q := fun x : Bool ⊕ τ ↦ Real.exp (-c * S.size1 x))
    (fun _ ↦ (Real.exp_pos _).le) one B free
  have each : ∀ b ∈ B, (b.map fun x ↦ Real.exp (-c * S.size1 x)).prod = Real.exp (-c * n) := by
    intro b hb
    rw [← hB b hb]
    clear hb
    induction b with
    | nil => simp [bsize]
    | cons x b ih =>
      have e : S.bsize (x :: b) = S.size1 x + S.bsize b := by simp [bsize]
      rw [List.map_cons, List.prod_cons, ih, e, Nat.cast_add, mul_add, Real.exp_add]
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul, neg_mul, Real.exp_neg,
    ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at k
  exact k

/-- The tail bound of the defects. -/
theorem small_tail (h : S.Good) {r l : ℕ} {β c : ℝ} (β0 : 0 ≤ β)
    (hq : ∀ t, S.q t ≤ Real.exp (-β * S.sz t))
    (hc : 2 * Real.exp (-c) + ∑ t, Real.exp (-c * S.sz t) ≤ 1)
    (hβ : (2 * r + 2) * (c + 38) ≤ β) :
    ∑ b : S.Letter r l, (S.W b.1 * S.lam r l ^ b.1.length) * Real.exp (30 * (S.bsize b.1 : ℝ)) ≤
      1 / 1000 := by
  have d : ∀ b : S.Letter r l, S.IsDefect r l b.1 := fun b ↦ (mem_alphabet h).1 b.2
  have len : ∀ b : S.Letter r l, 1 ≤ b.1.length := fun b ↦ by
    have := (d b).2.1
    omega
  have R : (0 : ℝ) < 2 * r + 2 := by positivity
  refine sum_tail_le (A := S.Letter r l) (b := β / (2 * r + 2)) (c := c)
    (fun b ↦ S.W b.1 * S.lam r l ^ b.1.length) (fun b ↦ S.bsize b.1)
    (fun b ↦ (len b).trans (length_le_bsize h _)) (fun b ↦ ?_) (fun n ↦ ?_) ?_
  · have lm := lam_spec h r l
    have p₁ : S.lam r l ^ b.1.length ≤ 1 := pow_le_one₀ lm.1.le (by linarith [lm.2.1])
    show S.W b.1 * S.lam r l ^ b.1.length ≤ Real.exp (-(β / (2 * r + 2)) * S.bsize b.1)
    refine (mul_le_of_le_one_right (W_pos h _).le p₁).trans ((W_le h hq _).trans ?_)
    refine Real.exp_le_exp.2 ?_
    have a := length_le_marked (d b).1 (d b).2.1
    have m := marked_le_excess h b.1
    have s := bsize_le (S := S) b.1
    have t : S.bsize b.1 ≤ (2 * r + 2) * S.excess b.1 := by
      have := a.trans (Nat.mul_le_mul_left _ m)
      have e : (2 * r + 2) * S.excess b.1 = (2 * r + 1) * S.excess b.1 + S.excess b.1 := by ring
      omega
    have tR : (S.bsize b.1 : ℝ) ≤ (2 * r + 2) * S.excess b.1 := by exact_mod_cast t
    have : β / (2 * r + 2) * S.bsize b.1 ≤ β * S.excess b.1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ R]
      have := mul_le_mul_of_nonneg_left tR β0
      linarith
    linarith
  · have inj : Set.InjOn (fun b : S.Letter r l ↦ b.1)
        ↑(univ.filter fun b : S.Letter r l ↦ S.bsize b.1 = n) :=
      fun _ _ _ _ e ↦ Subtype.ext e
    rw [← card_image_of_injOn inj]
    refine card_bsize_le h hc n _ fun b hb ↦ ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    exact (mem_filter.1 ha).2
  · rw [le_div_iff₀ R, mul_comm]
    exact hβ

/-- **The tail bound from a count of the allowed blocks.**  This is the form for a geometry in
which the pieces of one strip are connected only through other strips, so that the number of blocks
of a given size is not a product over the strips. -/
theorem small_tail_of_count (h : S.Good) {r l : ℕ} {a c : ℝ}
    (hw : ∀ b, S.IsDefect r l b → S.W b ≤ Real.exp (-a * S.bsize b))
    (hcount : ∀ (n : ℕ) (B : Finset (List (Bool ⊕ τ))),
      (∀ b ∈ B, S.IsDefect r l b ∧ S.bsize b = n) → (B.card : ℝ) ≤ Real.exp (c * n))
    (ha : c + 38 ≤ a) :
    ∑ b : S.Letter r l, (S.W b.1 * S.lam r l ^ b.1.length) * Real.exp (30 * (S.bsize b.1 : ℝ)) ≤
      1 / 1000 := by
  have d : ∀ b : S.Letter r l, S.IsDefect r l b.1 := fun b ↦ (mem_alphabet h).1 b.2
  have len : ∀ b : S.Letter r l, 1 ≤ b.1.length := fun b ↦ by
    have := (d b).2.1
    omega
  refine sum_tail_le (A := S.Letter r l) (b := a) (c := c)
    (fun b ↦ S.W b.1 * S.lam r l ^ b.1.length) (fun b ↦ S.bsize b.1)
    (fun b ↦ (len b).trans (length_le_bsize h _)) (fun b ↦ ?_) (fun n ↦ ?_) ha
  · have lm := lam_spec h r l
    have p₁ : S.lam r l ^ b.1.length ≤ 1 := pow_le_one₀ lm.1.le (by linarith [lm.2.1])
    exact (mul_le_of_le_one_right (W_pos h _).le p₁).trans (hw _ (d b))
  · have inj : Set.InjOn (fun b : S.Letter r l ↦ b.1)
        ↑(univ.filter fun b : S.Letter r l ↦ S.bsize b.1 = n) :=
      fun _ _ _ _ e ↦ Subtype.ext e
    rw [← card_image_of_injOn inj]
    refine hcount n _ fun b hb ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    exact ⟨d x, (mem_filter.1 hx).2⟩

/-- **The count of blocks from a code**: blocks of size `n` that are written injectively as words
of length at most `m * n` in a finite alphabet are at most `exp (c n)`, if
`(card + 1) ^ m <= exp c`.  A walk through the connected pieces of a block is such a code. -/
theorem card_le_of_code {α β' : Type*} [Fintype α] [DecidableEq α] (B : Finset β')
    (code : β' → List α) (inj : Set.InjOn code B) (m n : ℕ)
    (hlen : ∀ b ∈ B, (code b).length ≤ m * n) {c : ℝ}
    (hc : ((Fintype.card α : ℝ) + 1) ^ m ≤ Real.exp c) : (B.card : ℝ) ≤ Real.exp (c * n) := by
  -- pad the codes with a new letter to the length `m * n`
  set pad : β' → (Fin (m * n) → Option α) := fun b i ↦ (code b)[(i : ℕ)]? with hpad
  have pinj : Set.InjOn pad B := by
    intro x hx y hy e
    refine inj hx hy (List.ext_getElem? fun i ↦ ?_)
    rcases Nat.lt_or_ge i (m * n) with h | h
    · exact congrFun e ⟨i, h⟩
    · rw [List.getElem?_eq_none ((hlen x hx).trans h), List.getElem?_eq_none ((hlen y hy).trans h)]
  have le : B.card ≤ (Fintype.card α + 1) ^ (m * n) := by
    rw [← card_image_of_injOn pinj]
    refine (card_le_univ _).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  have leR : (B.card : ℝ) ≤ ((Fintype.card α : ℝ) + 1) ^ (m * n) := by exact_mod_cast le
  refine leR.trans ?_
  rw [pow_mul, mul_comm c, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hc n

/-- The kinds of a strip model are good once the tail bound holds. -/
theorem good_of_small (h : S.Good) {r l T : ℕ} {Y : ℤ} {l₁ : ℕ}
    (small : ∑ b : S.Letter r l,
      (S.W b.1 * S.lam r l ^ b.1.length) * Real.exp (30 * (S.bsize b.1 : ℝ)) ≤ 1 / 1000)
    (even_TY : Even ((T : ℤ) + Y)) (Y_le : |Y| ≤ 1 + (l₁ / 100 : ℕ)) (T_large : 1000 ≤ T) (l_le : 100 * l ≤ T)
    (l₁_le : 4 * l₁ ≤ T) : (S.kinds r l T Y l₁).Good := by
  have d : ∀ b : S.Letter r l, S.IsDefect r l b.1 := fun b ↦ (mem_alphabet h).1 b.2
  have len : ∀ b : S.Letter r l, 1 ≤ b.1.length := fun b ↦ by
    have := (d b).2.1
    omega
  refine
    { p_pos := fun b ↦ mul_pos (W_pos h _) (pow_pos (lam_spec h r l).1 _)
      t_pos := len
      t_le := fun b ↦ ?_
      s_le := fun b ↦ ?_
      even_ts := fun b ↦ (d b).2.2.2.1
      w_pos := fun b ↦ (len b).trans (length_le_bsize h _)
      w_le := fun b ↦ (d b).2.2.1
      even_TY := even_TY
      Y_le := Y_le
      T_large := T_large
      l_le := l_le
      l₁_le := l₁_le
      small := small }
  · have := length_le_bsize h b.1
    show b.1.length ≤ 2 * S.bsize b.1
    omega
  · have a := abs_bdisp_le h b.1
    have c := length_le_bsize h b.1
    show |S.bdisp b.1| + (b.1.length : ℤ) ≤ 2 * (S.bsize b.1 : ℤ)
    omega

/-- **The kinds of a strip model are good**: decorated strips of weight `exp (-β size)` with `β`
large. -/
theorem good (h : S.Good) {r l T : ℕ} {Y : ℤ} {l₁ : ℕ} {β c : ℝ} (β0 : 0 ≤ β)
    (hq : ∀ t, S.q t ≤ Real.exp (-β * S.sz t))
    (hc : 2 * Real.exp (-c) + ∑ t, Real.exp (-c * S.sz t) ≤ 1)
    (hβ : (2 * r + 2) * (c + 38) ≤ β)
    (even_TY : Even ((T : ℤ) + Y)) (Y_le : |Y| ≤ 1 + (l₁ / 100 : ℕ)) (T_large : 1000 ≤ T) (l_le : 100 * l ≤ T)
    (l₁_le : 4 * l₁ ≤ T) : (S.kinds r l T Y l₁).Good :=
  good_of_small h (small_tail h β0 hq hc hβ) even_TY Y_le T_large l_le l₁_le

/-! ## The reflection -/

theorem renewal_map {r : ℕ} {f : Bool ⊕ τ → Bool ⊕ τ} (hf : ∀ x, Simple (f x) ↔ Simple x)
    (x : List (Bool ⊕ τ)) (j : ℕ) : Renewal Simple r (x.map f) j ↔ Renewal Simple r x j := by
  constructor
  · intro h i y hi a b
    exact (hf y).1 (h i (f y) (by rw [List.getElem?_map, hi]; rfl) a b)
  · intro h i y hi a b
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨z, hz, rfl⟩ := hi
    exact (hf z).2 (h i z hz a b)

/-- The reflection of a strip. -/
def flipS (φ : τ → τ) : Bool ⊕ τ → Bool ⊕ τ := Sum.map not φ

theorem flipS_flipS {φ : τ → τ} (inv : Function.Involutive φ) (b : List (Bool ⊕ τ)) :
    (b.map (flipS φ)).map (flipS φ) = b := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id b]
  refine List.map_congr_left fun x _ ↦ ?_
  rcases x with c | t
  · simp [flipS]
  · simp [flipS, inv t]

theorem bdisp_flipS {φ : τ → τ} (dp : ∀ t, S.d (φ t) = -S.d t) (b : List (Bool ⊕ τ)) :
    S.bdisp (b.map (flipS φ)) = -S.bdisp b := by
  induction b with
  | nil => simp [bdisp]
  | cons x b ih =>
    have e : ∀ (y : Bool ⊕ τ) (c : List (Bool ⊕ τ)), S.bdisp (y :: c) = S.disp1 y + S.bdisp c :=
      fun y c ↦ by simp [bdisp]
    have one : S.disp1 (flipS φ x) = -S.disp1 x := by
      rcases x with c | t
      · cases c <;> rfl
      · exact dp t
    rw [List.map_cons, e, e, ih, one]
    ring

theorem bsize_flipS {φ : τ → τ} (sz : ∀ t, S.sz (φ t) = S.sz t) (b : List (Bool ⊕ τ)) :
    S.bsize (b.map (flipS φ)) = S.bsize b := by
  unfold bsize
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun x _ ↦ ?_)
  rcases x with c | t
  · rfl
  · exact sz t

theorem W_flipS {φ : τ → τ} (q : ∀ t, S.q (φ t) = S.q t) (b : List (Bool ⊕ τ)) :
    S.W (b.map (flipS φ)) = S.W b := by
  unfold W
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun x _ ↦ ?_)
  rcases x with c | t
  · rfl
  · exact q t

theorem isDefect_flipS {r l : ℕ} {φ : τ → τ} (sz : ∀ t, S.sz (φ t) = S.sz t)
    (dp : ∀ t, S.d (φ t) = -S.d t) (okf : ∀ b, S.ok b → S.ok (b.map (flipS φ)))
    {b : List (Bool ⊕ τ)} (hb : S.IsDefect r l b) : S.IsDefect r l (b.map (flipS φ)) := by
  have simp_f : ∀ x : Bool ⊕ τ, Simple (flipS φ x) ↔ Simple x := by
    intro x
    rcases x with c | t <;> simp [flipS, Simple]
  obtain ⟨i, long, small, even, okb⟩ := hb
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, okf b okb⟩
  · exact fun e ↦ i.ne (List.map_eq_nil_iff.1 e)
  · exact (renewal_map simp_f _ _).2 i.left
  · rw [List.length_map]
    exact (renewal_map simp_f _ _).2 i.right
  · intro j j0 j1 c
    rw [List.length_map] at j1
    exact i.inside j j0 j1 ((renewal_map simp_f _ _).1 c)
  · rwa [List.length_map]
  · rwa [bsize_flipS sz]
  · rw [List.length_map, bdisp_flipS dp]
    obtain ⟨m, hm⟩ := even
    exact ⟨m - S.bdisp b, by omega⟩

/-- The reflection of a defect. -/
noncomputable def flipL (h : S.Good) {r l : ℕ} {φ : τ → τ} (sz : ∀ t, S.sz (φ t) = S.sz t)
    (dp : ∀ t, S.d (φ t) = -S.d t) (okf : ∀ b, S.ok b → S.ok (b.map (flipS φ)))
    (b : S.Letter r l) : S.Letter r l :=
  ⟨b.1.map (flipS φ), (mem_alphabet h).2 (isDefect_flipS sz dp okf ((mem_alphabet h).1 b.2))⟩

/-- **The reflection** of the strips gives that of the defects. -/
theorem symm (h : S.Good) {r l T : ℕ} {Y : ℤ} {l₁ : ℕ} (φ : τ → τ) (inv : Function.Involutive φ)
    (q : ∀ t, S.q (φ t) = S.q t) (sz : ∀ t, S.sz (φ t) = S.sz t)
    (dp : ∀ t, S.d (φ t) = -S.d t) (okf : ∀ b, S.ok b → S.ok (b.map (flipS φ))) :
    (S.kinds r l T Y l₁).Symm := by
  refine ⟨flipL h sz dp okf, fun b ↦ Subtype.ext (flipS_flipS inv b.1), fun b ↦ ⟨?_, ?_, ?_⟩⟩
  · exact congrArg₂ (fun u n ↦ u * S.lam r l ^ n) (W_flipS q b.1) (List.length_map _)
  · exact List.length_map _
  · exact bdisp_flipS dp b.1

end Strips

end ColdIsing.Words
