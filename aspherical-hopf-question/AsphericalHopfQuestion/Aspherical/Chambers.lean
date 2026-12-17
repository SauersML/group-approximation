/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# The chambers of a right-angled Coxeter group

For a symmetric relation `adj` on a set `B` of letters let `C` be the right-angled Coxeter group with
one generator of order two for each letter, in which two generators commute if and only if they are
`adj`.  We need `C` only as a set with the involutions `act b : C → C` (multiplication by the
generator `b` from the right), the length `len`, and for a map `r : B → J` the signs
`sign c j = ± 1`, the parity of the number of letters over `j`.

* `ChamberSystem`: what is used about `C`.
* `exists_chamberSystem`: such a system exists.  The elements are piles: one stack for each letter.
  The letter `b` puts a `true` on its own stack and a `false` on the stacks of all letters that do
  not commute with it, or it takes them away again if there is a `true` on top of its own stack.
* `ChamberSystem.Orbit`: the orbits of the subgroup that belongs to a set of letters, and their
  description if these letters commute.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

/-- What is used about a right-angled Coxeter group with the set `B` of generators, the relation `adj`
of commuting, and a map `r` to a set `J` of colours. -/
structure ChamberSystem {B J : Type*} (r : B → J) (adj : B → B → Prop) (C : Type*) where
  /-- multiplication by a generator -/
  act : B → C → C
  /-- the length of an element -/
  len : C → ℕ
  /-- the parity of the number of letters of colour `j` -/
  sign : C → J → ℝ
  act_act : ∀ b c, act b (act b c) = c
  act_comm : ∀ a b, adj a b → ∀ c, act a (act b c) = act b (act a c)
  sign_eq : ∀ c j, sign c j = 1 ∨ sign c j = -1
  sign_act_self : ∀ b c, sign (act b c) (r b) = -sign c (r b)
  sign_act_of_ne : ∀ b c j, r b ≠ j → sign (act b c) j = sign c j
  len_act_ne : ∀ b c, len (act b c) ≠ len c
  finite_descents : ∀ c, {b | len (act b c) < len c}.Finite
  adj_of_descents : ∀ a b c, len (act a c) < len c → len (act b c) < len c → a ≠ b → adj a b
  descent_act_iff : ∀ a b c, adj a b → (len (act a (act b c)) < len (act b c) ↔ len (act a c) < len c)
  exists_descent : ∀ c, len c ≠ 0 → ∃ b, len (act b c) < len c
  eq_of_len_eq_zero : ∀ c d, len c = 0 → len d = 0 → c = d

/-! ## Piles -/

/-- A pile: a stack for each letter, the number of letters used, and the signs. -/
@[ext]
structure Pile (B J : Type*) where
  /-- the number of letters -/
  len : ℕ
  /-- the stacks -/
  stack : B → List Bool
  /-- the signs -/
  sign : J → ℝ

namespace Pile

open Classical in
/-- change the sign of the colour `i` -/
noncomputable def flip {J : Type*} (i : J) (e : J → ℝ) : J → ℝ := fun j => if i = j then -e j else e j

section Flip

variable {J : Type*}

theorem flip_self (i : J) (e : J → ℝ) : flip i e i = -e i := if_pos rfl

theorem flip_of_ne {i j : J} (h : i ≠ j) (e : J → ℝ) : flip i e j = e j := if_neg h

theorem flip_flip (i : J) (e : J → ℝ) : flip i (flip i e) = e := by
  funext j
  by_cases h : i = j
  · rw [← h, flip_self, flip_self, neg_neg]
  · rw [flip_of_ne h, flip_of_ne h]

theorem flip_comm (i k : J) (e : J → ℝ) : flip i (flip k e) = flip k (flip i e) := by
  by_cases hik : i = k
  · rw [hik]
  · funext j
    by_cases h : i = j
    · rw [← h, flip_self, flip_of_ne (Ne.symm hik), flip_of_ne (Ne.symm hik), flip_self]
    · by_cases h' : k = j
      · rw [flip_of_ne h, ← h', flip_self, flip_self, flip_of_ne hik]
      · rw [flip_of_ne h, flip_of_ne h', flip_of_ne h', flip_of_ne h]

end Flip

variable {B J : Type*} (r : B → J) (adj : B → B → Prop)

open Classical in
/-- put the letter `b` on the pile -/
noncomputable def push (b : B) (p : Pile B J) : Pile B J where
  len := p.len + 1
  stack := fun c => if adj b c then p.stack c else decide (c = b) :: p.stack c
  sign := flip (r b) p.sign

open Classical in
/-- take the letter `b` from the pile -/
noncomputable def pop (b : B) (p : Pile B J) : Pile B J where
  len := p.len - 1
  stack := fun c => if adj b c then p.stack c else (p.stack c).tail
  sign := flip (r b) p.sign

/-- the letter `b` is on top -/
def Top (b : B) (p : Pile B J) : Prop := (p.stack b).head? = some true

/-- the piles of the reduced words -/
inductive Reach : Pile B J → Prop
  | nil : Reach ⟨0, fun _ => [], fun _ => 1⟩
  | cons {p : Pile B J} (b : B) : Reach p → ¬ Top b p → Reach (push r adj b p)

open Classical in
/-- multiplication by the letter `b` -/
noncomputable def act (b : B) (p : Pile B J) : Pile B J :=
  if Top b p then pop r adj b p else push r adj b p

variable {r adj}

theorem pop_push (b : B) (p : Pile B J) : pop r adj b (push r adj b p) = p := by
  ext1
  · show p.len + 1 - 1 = p.len
    omega
  · funext c
    by_cases h : adj b c
    · simp only [pop, push, if_pos h]
    · simp only [pop, push, if_neg h, List.tail_cons]
  · exact flip_flip (r b) p.sign

theorem top_push_self (hirr : ∀ b, ¬ adj b b) (b : B) (p : Pile B J) :
    Top b (push r adj b p) := by
  classical
  have h : (push r adj b p).stack b = true :: p.stack b := by
    show (if adj b b then p.stack b else decide (b = b) :: p.stack b) = _
    rw [if_neg (hirr b), decide_eq_true (rfl : b = b)]
  unfold Top
  rw [h]
  rfl

theorem top_push_of_ne {b c : B} (hne : b ≠ c) (p : Pile B J) :
    Top b (push r adj c p) ↔ adj c b ∧ Top b p := by
  classical
  by_cases h : adj c b
  · have h1 : (push r adj c p).stack b = p.stack b := if_pos h
    unfold Top
    rw [h1]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · have h1 : (push r adj c p).stack b = false :: p.stack b := by
      show (if adj c b then p.stack b else decide (b = c) :: p.stack b) = _
      rw [if_neg h, decide_eq_false hne]
    unfold Top
    rw [h1]
    refine ⟨fun h' => ?_, fun h' => absurd h'.1 h⟩
    have h2 : some false = some true := h'
    exact absurd (Option.some.inj h2) Bool.false_ne_true

theorem push_comm (hsymm : ∀ a b, adj a b → adj b a) {a b : B} (h : adj a b) (p : Pile B J) :
    push r adj a (push r adj b p) = push r adj b (push r adj a p) := by
  classical
  ext1
  · rfl
  · funext c
    by_cases ha : adj a c
    · by_cases hb : adj b c
      · simp only [push, if_pos ha, if_pos hb]
      · simp only [push, if_pos ha, if_neg hb]
    · by_cases hb : adj b c
      · simp only [push, if_neg ha, if_pos hb]
      · have hca : c ≠ a := fun e => hb (by rw [e]; exact hsymm a b h)
        have hcb : c ≠ b := fun e => ha (by rw [e]; exact h)
        simp only [push, if_neg ha, if_neg hb, decide_eq_false hca, decide_eq_false hcb]
  · exact flip_comm (r a) (r b) p.sign

/-- A letter on top of a reachable pile can be taken away. -/
theorem Reach.exists_push (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J} (hp : Reach r adj p)
    {b : B} (hb : Top b p) : ∃ q, Reach r adj q ∧ ¬ Top b q ∧ p = push r adj b q := by
  induction hp with
  | nil => simp [Top] at hb
  | @cons q d hq hd ih =>
    by_cases hbd : b = d
    · rw [hbd]
      exact ⟨q, hq, hd, rfl⟩
    · obtain ⟨hdb, hbq⟩ := (top_push_of_ne hbd q).1 hb
      obtain ⟨q', hq', hbq', rfl⟩ := ih hbq
      have hdq' : ¬ Top d q' := fun h =>
        hd ((top_push_of_ne (Ne.symm hbd) q').2 ⟨hsymm d b hdb, h⟩)
      exact ⟨push r adj d q', hq'.cons d hdq',
        fun h => hbq' ((top_push_of_ne hbd q').1 h).2, push_comm hsymm hdb q'⟩

/-- Letters on top of a reachable pile commute. -/
theorem Reach.adj_of_top (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J} (hp : Reach r adj p)
    {a b : B} (ha : Top a p) (hb : Top b p) (hne : a ≠ b) : adj a b := by
  induction hp with
  | nil => simp [Top] at ha
  | @cons q d hq hd ih =>
    by_cases had : a = d
    · have hbd : b ≠ d := fun h => hne (had.trans h.symm)
      rw [had]
      exact ((top_push_of_ne hbd q).1 hb).1
    · have ha' := (top_push_of_ne had q).1 ha
      by_cases hbd : b = d
      · rw [hbd]
        exact hsymm d a ha'.1
      · exact ih ha'.2 ((top_push_of_ne hbd q).1 hb).2

theorem Reach.finite_top {p : Pile B J} (hp : Reach r adj p) : {b | Top b p}.Finite := by
  induction hp with
  | nil =>
    refine Set.finite_empty.subset fun b hb => ?_
    simp [Top] at hb
  | @cons q d hq hd ih =>
    refine (ih.insert d).subset fun b hb => ?_
    by_cases hbd : b = d
    · exact Or.inl hbd
    · exact Or.inr ((top_push_of_ne hbd q).1 hb).2

theorem act_push (hirr : ∀ b, ¬ adj b b) {b : B} (q : Pile B J) :
    act r adj b (push r adj b q) = q := by
  unfold act
  rw [if_pos (top_push_self hirr b q), pop_push]

theorem act_of_not_top {b : B} {q : Pile B J} (h : ¬ Top b q) :
    act r adj b q = push r adj b q := if_neg h

theorem Reach.step (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) (b : B) : Reach r adj (act r adj b p) := by
  by_cases hb : Top b p
  · obtain ⟨q, hq, _, rfl⟩ := hp.exists_push hsymm hb
    rwa [act_push hirr]
  · rw [act_of_not_top hb]
    exact hp.cons b hb

theorem Reach.act_act (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) (b : B) : act r adj b (act r adj b p) = p := by
  by_cases hb : Top b p
  · obtain ⟨q, _, hbq, rfl⟩ := hp.exists_push hsymm hb
    rw [act_push hirr, act_of_not_top hbq]
  · rw [act_of_not_top hb, act_push hirr]

theorem Reach.len_act (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) (b : B) : (act r adj b p).len < p.len ↔ Top b p := by
  by_cases hb : Top b p
  · obtain ⟨q, _, _, rfl⟩ := hp.exists_push hsymm hb
    rw [act_push hirr]
    exact ⟨fun _ => hb, fun _ => Nat.lt_succ_self q.len⟩
  · rw [act_of_not_top hb]
    refine ⟨fun h => ?_, fun h => absurd h hb⟩
    have h1 : p.len + 1 < p.len := h
    omega

theorem Reach.len_act_ne (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) (b : B) : (act r adj b p).len ≠ p.len := by
  by_cases hb : Top b p
  · exact ((hp.len_act hirr hsymm b).2 hb).ne
  · rw [act_of_not_top hb]
    exact (Nat.lt_succ_self p.len).ne'

theorem Reach.top_act (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) {a b : B} (h : adj a b) : Top a (act r adj b p) ↔ Top a p := by
  have hne : a ≠ b := fun e => hirr b (by rwa [e] at h)
  by_cases hb : Top b p
  · obtain ⟨q, _, _, rfl⟩ := hp.exists_push hsymm hb
    rw [act_push hirr, top_push_of_ne hne]
    exact ⟨fun h' => ⟨hsymm a b h, h'⟩, fun h' => h'.2⟩
  · rw [act_of_not_top hb, top_push_of_ne hne]
    exact ⟨fun h' => h'.2, fun h' => ⟨hsymm a b h, h'⟩⟩

theorem Reach.act_comm (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) {a b : B} (h : adj a b) :
    act r adj a (act r adj b p) = act r adj b (act r adj a p) := by
  have h' := hsymm a b h
  have hne : a ≠ b := fun e => hirr b (by rwa [e] at h)
  by_cases ha : Top a p
  · by_cases hb : Top b p
    · obtain ⟨q, hq, _, hpq⟩ := hp.exists_push hsymm hb
      have haq : Top a q := by
        rw [hpq] at ha
        exact ((top_push_of_ne hne q).1 ha).2
      obtain ⟨q', _, _, hqq'⟩ := hq.exists_push hsymm haq
      rw [hpq, act_push hirr, hqq', act_push hirr, push_comm hsymm h', act_push hirr,
        act_push hirr]
    · obtain ⟨q, _, _, hpq⟩ := hp.exists_push hsymm ha
      have hbq : ¬ Top b q := fun h1 => hb (by
        rw [hpq]
        exact (top_push_of_ne hne.symm q).2 ⟨h, h1⟩)
      rw [act_of_not_top hb, hpq, push_comm hsymm h', act_push hirr, act_push hirr,
        act_of_not_top hbq]
  · by_cases hb : Top b p
    · obtain ⟨q, _, _, hpq⟩ := hp.exists_push hsymm hb
      have haq : ¬ Top a q := fun h1 => ha (by
        rw [hpq]
        exact (top_push_of_ne hne q).2 ⟨h', h1⟩)
      rw [act_of_not_top ha, hpq, push_comm hsymm h, act_push hirr, act_push hirr,
        act_of_not_top haq]
    · have ha' : ¬ Top a (act r adj b p) := fun h1 => ha ((hp.top_act hirr hsymm h).1 h1)
      have hb' : ¬ Top b (act r adj a p) := fun h1 => hb ((hp.top_act hirr hsymm h').1 h1)
      rw [act_of_not_top ha', act_of_not_top hb', act_of_not_top ha, act_of_not_top hb,
        push_comm hsymm h]

theorem sign_act (b : B) (p : Pile B J) : (act r adj b p).sign = flip (r b) p.sign := by
  unfold act
  split_ifs <;> rfl

theorem Reach.sign_eq {p : Pile B J} (hp : Reach r adj p) (j : J) : p.sign j = 1 ∨ p.sign j = -1 := by
  induction hp with
  | nil => exact Or.inl rfl
  | @cons q d hq hd ih =>
    show flip (r d) q.sign j = 1 ∨ flip (r d) q.sign j = -1
    by_cases h : r d = j
    · rw [← h, flip_self]
      rw [← h] at ih
      rcases ih with h1 | h1
      · right
        rw [h1]
      · left
        rw [h1, neg_neg]
    · rw [flip_of_ne h]
      exact ih

end Pile

/-- The chambers of a right-angled Coxeter group. -/
theorem exists_chamberSystem {B J : Type*} (r : B → J) (adj : B → B → Prop) (hirr : ∀ b, ¬ adj b b)
    (hsymm : ∀ a b, adj a b → adj b a) :
    Nonempty (ChamberSystem r adj {p : Pile B J // Pile.Reach r adj p}) :=
  ⟨{ act := fun b p => ⟨Pile.act r adj b p.1, p.2.step hirr hsymm b⟩
     len := fun p => p.1.len
     sign := fun p => p.1.sign
     act_act := fun b p => Subtype.ext (p.2.act_act hirr hsymm b)
     act_comm := fun _ _ h p => Subtype.ext (p.2.act_comm hirr hsymm h)
     sign_eq := fun p j => p.2.sign_eq j
     sign_act_self := fun b p =>
      (congrFun (Pile.sign_act b p.1) (r b)).trans (Pile.flip_self (r b) p.1.sign)
     sign_act_of_ne := fun b p j h =>
      (congrFun (Pile.sign_act b p.1) j).trans (Pile.flip_of_ne h p.1.sign)
     len_act_ne := fun b p => p.2.len_act_ne hirr hsymm b
     finite_descents := fun p =>
      p.2.finite_top.subset fun b hb => (p.2.len_act hirr hsymm b).1 hb
     adj_of_descents := fun a b p ha hb hne => p.2.adj_of_top hsymm
      ((p.2.len_act hirr hsymm a).1 ha) ((p.2.len_act hirr hsymm b).1 hb) hne
     descent_act_iff := fun a b p h =>
      ((p.2.step hirr hsymm b).len_act hirr hsymm a).trans
        ((p.2.top_act hirr hsymm h).trans (p.2.len_act hirr hsymm a).symm)
     exists_descent := by
      rintro ⟨p, hp⟩ hlen
      cases hp with
      | nil => exact absurd rfl hlen
      | @cons q d hq hd =>
        refine ⟨d, ?_⟩
        exact ((hq.cons d hd).len_act hirr hsymm d).2 (Pile.top_push_self hirr d q)
     eq_of_len_eq_zero := by
      have key : ∀ p : Pile B J, Pile.Reach r adj p → p.len = 0 →
          p = ⟨0, fun _ => [], fun _ => 1⟩ := by
        intro p hp h
        cases hp with
        | nil => rfl
        | @cons q d hq hd => exact absurd h (Nat.succ_ne_zero q.len)
      rintro ⟨p, hp⟩ ⟨q, hq⟩ h1 h2
      exact Subtype.ext ((key p hp h1).trans (key q hq h2).symm) }⟩

/-! ## Orbits -/

namespace ChamberSystem

variable {B J C : Type*} {r : B → J} {adj : B → B → Prop} (S : ChamberSystem r adj C)

/-- multiplication by the letters of a word, the last letter first -/
def run (l : List B) (c : C) : C := l.foldr S.act c

theorem run_nil (c : C) : S.run [] c = c := rfl

theorem run_cons (b : B) (l : List B) (c : C) : S.run (b :: l) c = S.act b (S.run l c) := rfl

theorem run_append (l l' : List B) (c : C) : S.run (l ++ l') c = S.run l (S.run l' c) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show S.act b (S.run (l ++ l') c) = S.act b (S.run l (S.run l' c))
    rw [ih]

theorem run_reverse (l : List B) (c : C) : S.run l.reverse (S.run l c) = c := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.reverse_cons, run_append, run_cons, run_cons, run_nil, S.act_act, ih]

/-- the orbit relation of the subgroup that belongs to the set `A` of letters -/
def Orbit (A : Set B) (c d : C) : Prop := ∃ l : List B, (∀ b ∈ l, b ∈ A) ∧ d = S.run l c

variable {S}

theorem Orbit.refl (A : Set B) (c : C) : S.Orbit A c c := ⟨[], by simp, rfl⟩

theorem Orbit.symm {A : Set B} {c d : C} (h : S.Orbit A c d) : S.Orbit A d c := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l.reverse, fun b hb => hl b (List.mem_reverse.1 hb), (S.run_reverse l c).symm⟩

theorem Orbit.trans {A : Set B} {c d e : C} (h : S.Orbit A c d) (h' : S.Orbit A d e) :
    S.Orbit A c e := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  refine ⟨l' ++ l, fun b hb => ?_, (S.run_append l' l c).symm⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact hl' b hb
  · exact hl b hb

theorem Orbit.mono {A A' : Set B} (hA : A ⊆ A') {c d : C} (h : S.Orbit A c d) : S.Orbit A' c d := by
  obtain ⟨l, hl, hd⟩ := h
  exact ⟨l, fun b hb => hA (hl b hb), hd⟩

theorem orbit_act {A : Set B} {b : B} (hb : b ∈ A) (c : C) : S.Orbit A c (S.act b c) :=
  ⟨[b], fun a ha => by rwa [List.mem_singleton.1 ha], rfl⟩

theorem sign_run_of_forall_ne {l : List B} {j : J} (h : ∀ b ∈ l, r b ≠ j) (c : C) :
    S.sign (S.run l c) j = S.sign c j := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [run_cons, S.sign_act_of_ne _ _ _ (h b List.mem_cons_self)]
    exact ih fun a ha => h a (List.mem_cons_of_mem b ha)

/-- Letters of an orbit do not change the other signs. -/
theorem Orbit.sign_eq {A : Set B} {c d : C} (h : S.Orbit A c d) {j : J} (hj : ∀ b ∈ A, r b ≠ j) :
    S.sign d j = S.sign c j := by
  obtain ⟨l, hl, rfl⟩ := h
  exact sign_run_of_forall_ne (fun b hb => hj b (hl b hb)) c

theorem sign_ne_neg (c : C) (j : J) : S.sign c j ≠ -S.sign c j := by
  rcases S.sign_eq c j with h | h <;> rw [h] <;> norm_num

section Clique

variable {A : Set B} (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → adj a b)

include hA

open Classical in
/-- In a word of commuting letters every letter can be moved to the front. -/
theorem run_eq_act_erase {l : List B} (hl : ∀ b ∈ l, b ∈ A) {b : B} (hb : b ∈ l) (c : C) :
    S.run l c = S.act b (S.run (l.erase b) c) := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    by_cases hab : a = b
    · rw [hab, List.erase_cons_head]
      rfl
    · have hbl : b ∈ l := (List.mem_cons.1 hb).resolve_left (Ne.symm hab)
      have hadj := hA a (hl a List.mem_cons_self) b (hl b hb) hab
      have herase : (a :: l).erase b = a :: l.erase b := List.erase_cons_tail (by simpa using hab)
      rw [herase, run_cons, run_cons,
        ih (fun d hd => hl d (List.mem_cons_of_mem a hd)) hbl, S.act_comm a b hadj]

/-- Commuting letters: every element of an orbit is reached with a word without repetition. -/
theorem Orbit.exists_nodup {c d : C} (h : S.Orbit A c d) :
    ∃ l : List B, l.Nodup ∧ (∀ b ∈ l, b ∈ A) ∧ d = S.run l c := by
  classical
  obtain ⟨l, hl, rfl⟩ := h
  induction l with
  | nil => exact ⟨[], List.nodup_nil, hl, rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm, hmA, hrun⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    rw [run_cons, hrun]
    by_cases ham : a ∈ m
    · refine ⟨m.erase a, hm.erase a, fun b hb => hmA b (List.mem_of_mem_erase hb), ?_⟩
      rw [run_eq_act_erase hA hmA ham, S.act_act]
    · refine ⟨a :: m, List.nodup_cons.2 ⟨ham, hm⟩, fun b hb => ?_, rfl⟩
      rcases List.mem_cons.1 hb with h | h
      · rw [h]
        exact hl a List.mem_cons_self
      · exact hmA b h

variable (hr : ∀ a ∈ A, ∀ b ∈ A, r a = r b → a = b)

include hr

theorem sign_run_self {l : List B} (hl : ∀ b ∈ l, b ∈ A) (hnd : l.Nodup) {b : B} (hb : b ∈ l)
    (c : C) : S.sign (S.run l c) (r b) = -S.sign c (r b) := by
  classical
  rw [run_eq_act_erase hA hl hb, S.sign_act_self, sign_run_of_forall_ne]
  intro a ha h
  have ha' := (List.Nodup.mem_erase_iff hnd).1 ha
  exact ha'.1 (hr a (hl a ha'.2) b (hl b hb) h)

/-- Commuting letters of different colours: if the signs of the letters outside `A'` do not change,
then only letters in `A'` are used. -/
theorem Orbit.of_sign_eq {A' : Set B} {c d : C} (h : S.Orbit A c d)
    (hs : ∀ b ∈ A, b ∉ A' → S.sign d (r b) = S.sign c (r b)) : S.Orbit A' c d := by
  obtain ⟨l, hnd, hl, rfl⟩ := h.exists_nodup hA
  refine ⟨l, fun b hb => by_contra fun hbA => ?_, rfl⟩
  have h1 := hs b (hl b hb) hbA
  rw [sign_run_self hA hr hl hnd hb] at h1
  exact sign_ne_neg c (r b) h1.symm

/-- Commuting letters of different colours: the signs determine the element of an orbit. -/
theorem Orbit.eq_of_sign_eq {c d : C} (h : S.Orbit A c d)
    (hs : ∀ b ∈ A, S.sign d (r b) = S.sign c (r b)) : d = c := by
  obtain ⟨l, hl, rfl⟩ := h.of_sign_eq hA hr (A' := ∅) fun b hb _ => hs b hb
  cases l with
  | nil => rfl
  | cons a l => exact absurd (hl a List.mem_cons_self) (Set.notMem_empty a)

/-- In a finite orbit of commuting letters of different colours the signs can be prescribed. -/
theorem exists_orbit_sign (hfin : A.Finite) (c : C) (e : J → ℝ) (he : ∀ j, e j = 1 ∨ e j = -1) :
    ∃ d, S.Orbit A c d ∧ ∀ b ∈ A, S.sign d (r b) = e (r b) := by
  classical
  let T : Set B := {b | b ∈ A ∧ S.sign c (r b) ≠ e (r b)}
  have hT : T.Finite := hfin.subset fun b hb => hb.1
  have hmem : ∀ b, b ∈ hT.toFinset.toList ↔ b ∈ A ∧ S.sign c (r b) ≠ e (r b) := fun b =>
    Finset.mem_toList.trans (Set.Finite.mem_toFinset hT)
  have hl : ∀ b ∈ hT.toFinset.toList, b ∈ A := fun b hb => ((hmem b).1 hb).1
  refine ⟨S.run hT.toFinset.toList c, ⟨_, hl, rfl⟩, fun b hb => ?_⟩
  by_cases h : S.sign c (r b) = e (r b)
  · rw [sign_run_of_forall_ne, h]
    intro a ha hab
    have ha' := (hmem a).1 ha
    rw [hr a ha'.1 b hb hab] at ha'
    exact ha'.2 h
  · rw [sign_run_self hA hr hl (Finset.nodup_toList _) ((hmem b).2 ⟨hb, h⟩)]
    rcases S.sign_eq c (r b) with h1 | h1 <;> rcases he (r b) with h2 | h2
    · exact absurd (h1.trans h2.symm) h
    · rw [h1, h2]
    · rw [h1, h2, neg_neg]
    · exact absurd (h1.trans h2.symm) h

end Clique

/-- If commuting letters are used and none of them is a descent, then the length does not decrease.
So if an element of the orbit is not longer, then one of the letters is a descent. -/
theorem Orbit.exists_descent {A : Set B} (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → adj a b) {c d : C}
    (h : S.Orbit A c d) (hne : d ≠ c) (hlen : S.len d ≤ S.len c) :
    ∃ b ∈ A, S.len (S.act b c) < S.len c := by
  obtain ⟨l, hnd, hl, rfl⟩ := h.exists_nodup hA
  by_contra hno
  have hno' : ∀ b ∈ A, ¬ S.len (S.act b c) < S.len c := fun b hb hb' => hno ⟨b, hb, hb'⟩
  have key : ∀ m : List B, m.Nodup → (∀ b ∈ m, b ∈ A) →
      (∀ b ∈ A, b ∉ m → ¬ S.len (S.act b (S.run m c)) < S.len (S.run m c)) ∧
        S.len c + m.length ≤ S.len (S.run m c) := by
    intro m
    induction m with
    | nil => exact fun _ _ => ⟨fun b hb _ => hno' b hb, le_refl _⟩
    | cons a m ih =>
      intro hnd hm
      have hnd' := List.nodup_cons.1 hnd
      obtain ⟨h1, h2⟩ := ih hnd'.2 fun b hb => hm b (List.mem_cons_of_mem a hb)
      have ha := hm a List.mem_cons_self
      refine ⟨fun b hb hbm => ?_, ?_⟩
      · have hba : b ≠ a := fun h => hbm (by rw [h]; exact List.mem_cons_self)
        rw [run_cons, S.descent_act_iff b a _ (hA b hb a ha hba)]
        exact h1 b hb fun h => hbm (List.mem_cons_of_mem a h)
      · have h3 := h1 a ha hnd'.1
        have h4 := S.len_act_ne a (S.run m c)
        rw [run_cons, List.length_cons]
        omega
  have h5 := (key l hnd hl).2
  cases l with
  | nil => exact hne rfl
  | cons a m =>
    rw [List.length_cons] at h5
    omega

/-- Every element lies in a finite set that is closed under descents. -/
theorem exists_finite_closed (c : C) : ∃ T : Finset C, c ∈ T ∧
    ∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T := by
  classical
  have key : ∀ n, ∀ c : C, S.len c ≤ n → ∃ T : Finset C, c ∈ T ∧
      ∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T := by
    intro n
    induction n with
    | zero =>
      intro c hc
      refine ⟨{c}, Finset.mem_singleton_self c, fun d hd b hb => ?_⟩
      rw [Finset.mem_singleton.1 hd] at hb
      omega
    | succ n ih =>
      intro c hc
      have h1 : ∀ b, ∃ T : Finset C, S.len (S.act b c) < S.len c → (S.act b c ∈ T ∧
          ∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T) := by
        intro b
        by_cases hb : S.len (S.act b c) < S.len c
        · obtain ⟨T, hT⟩ := ih (S.act b c) (by omega)
          exact ⟨T, fun _ => hT⟩
        · exact ⟨∅, fun h => absurd h hb⟩
      choose T hT using h1
      refine ⟨insert c ((S.finite_descents c).toFinset.biUnion T), Finset.mem_insert_self _ _,
        fun d hd b hb => ?_⟩
      rcases Finset.mem_insert.1 hd with hdc | hd
      · rw [hdc] at hb ⊢
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, ?_, (hT b hb).1⟩)
        exact (Set.Finite.mem_toFinset _).2 hb
      · obtain ⟨a, ha, hda⟩ := Finset.mem_biUnion.1 hd
        have ha1 := (Set.Finite.mem_toFinset _).1 ha
        have ha' : S.len (S.act a c) < S.len c := ha1
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, ha, (hT a ha').2 d hda b hb⟩)
  exact key _ c le_rfl

/-- All combinations of signs occur if every colour has a letter. -/
theorem exists_sign [Finite J] [Nonempty C] (hr : Function.Surjective r) (e : J → ℝ)
    (he : ∀ j, e j = 1 ∨ e j = -1) : ∃ c : C, S.sign c = e := by
  classical
  haveI := Fintype.ofFinite J
  have key : ∀ T : Finset J, ∃ c : C, ∀ j ∈ T, S.sign c j = e j := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary C, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert i T hi ih =>
      obtain ⟨c, hc⟩ := ih
      by_cases h : S.sign c i = e i
      · refine ⟨c, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with hj | hj
        · rwa [hj]
        · exact hc j hj
      · obtain ⟨b, hb⟩ := hr i
        refine ⟨S.act b c, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with hj | hj
        · rw [hj]
          have h0 := S.sign_act_self b c
          rw [hb] at h0
          rw [h0]
          rcases S.sign_eq c i with h1 | h1 <;> rcases he i with h2 | h2
          · exact absurd (h1.trans h2.symm) h
          · rw [h1, h2]
          · rw [h1, h2, neg_neg]
          · exact absurd (h1.trans h2.symm) h
        · have hne : r b ≠ j := fun h' => hi (by rw [← hb, h']; exact hj)
          rw [S.sign_act_of_ne b c j hne]
          exact hc j hj
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨c, funext fun j => hc j (Finset.mem_univ j)⟩

end ChamberSystem

end AsphericalHopfQuestion.Aspherical
