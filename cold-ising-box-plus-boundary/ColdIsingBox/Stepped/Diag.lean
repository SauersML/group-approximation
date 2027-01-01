/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Walls

/-!
# The column field of a path

Section 1 of `DESIGN-P7.md`.  A path `σ` with steps `±1` gives the field which is `1` high on the
cells beyond the path and `0` high before it.  Its bad pieces are the faces `γ t`, one per step of
the path; the face `γ t` is the edge from the vertex `w t` to the vertex `w (t+1)`.  So the field
has exactly one wall, which is infinite.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose

/-- A path with steps `±1`. -/
def IsPath (σ : ℤ → ℤ) : Prop := ∀ t, σ (t + 1) = σ t + 1 ∨ σ (t + 1) = σ t - 1

namespace IsPath

variable {σ : ℤ → ℤ}

theorem parity (h : IsPath σ) (t : ℤ) : (σ t - t - σ 0) % 2 = 0 := by
  induction t using Int.induction_on with
  | zero => omega
  | succ n ih =>
    rcases h n with e | e <;> omega
  | pred n ih =>
    have := h (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at this
    omega

theorem abs_sub_le (h : IsPath σ) (t : ℤ) (n : ℕ) : |σ (t + n) - σ t| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h (t + n)
    rw [show t + (n : ℤ) + 1 = t + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at e
    rw [abs_le] at ih ⊢
    push_cast at e ⊢
    omega

end IsPath

/-- The time of the centre of the cell `x`. -/
def tm (s : ℤ) (x : Cell 2) : ℤ := x 0 - x 1 - s

/-- The position of the centre of the cell `x` across the path. -/
def sm (x : Cell 2) : ℤ := x 0 + x 1 + 1

/-- The height of the field of the path `σ`. -/
def diagH (s : ℤ) (σ : ℤ → ℤ) (x : Cell 2) : ℤ := if σ (tm s x) < sm x then 0 else 1

/-- The column field of the path `σ`. -/
def diag (s : ℤ) (σ : ℤ → ℤ) : Cell 2 → Col := fun x ↦ flat (diagH s σ x)

/-- The vertex of the path at the time `t`. -/
def wpt (s : ℤ) (σ : ℤ → ℤ) (t : ℤ) : Cell 2 := ![(t + s + σ t) / 2, (σ t - t - s) / 2]

/-- The face of the step of the path from `t` to `t + 1`. -/
def gam (s : ℤ) (σ : ℤ → ℤ) (t : ℤ) : Piece 2 :=
  if σ (t + 1) = σ t - 1 then .face ![(wpt s σ t) 0 - 1, (wpt s σ t) 1 - 1] 0
  else .face ![(wpt s σ t) 0, (wpt s σ t) 1 - 1] 1

variable {s : ℤ} {σ : ℤ → ℤ}

theorem wpt_eq (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) (t : ℤ) :
    2 * wpt s σ t 0 = t + s + σ t ∧ 2 * wpt s σ t 1 = σ t - t - s := by
  have := h.parity t
  unfold wpt
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

theorem wpt_succ (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) (t : ℤ) :
    wpt s σ (t + 1) = if σ (t + 1) = σ t - 1
      then ![(wpt s σ t) 0, (wpt s σ t) 1 - 1] else ![(wpt s σ t) 0 + 1, (wpt s σ t) 1] := by
  have a := wpt_eq h hs t
  have b := wpt_eq h hs (t + 1)
  rcases h t with e | e
  · rw [if_neg (by omega), cell_eta (wpt s σ (t + 1))]
    congr 1
    · omega
    · congr 1
      omega
  · rw [if_pos e, cell_eta (wpt s σ (t + 1))]
    congr 1
    · omega
    · congr 1
      omega

theorem wpt_injective (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) :
    Function.Injective (wpt s σ) := by
  intro t u e
  have a := wpt_eq h hs t
  have b := wpt_eq h hs u
  rw [e] at a
  omega

/-- The vertices of the face of a step are its two ends. -/
theorem mem_gam (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) (t : ℤ) (v : Cell 2) :
    v ∈ (gam s σ t).verts ↔ v = wpt s σ t ∨ v = wpt s σ (t + 1) := by
  have ext2 : ∀ a b : Cell 2, a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := fun a b ↦ by
    rw [funext_iff, Fin.forall_fin_two]
  rw [wpt_succ h hs]
  unfold gam
  split_ifs <;>
    simp only [Piece.verts, Set.mem_setOf_eq, Fin.forall_fin_two, ext2, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> omega

theorem gam_injective (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) :
    Function.Injective (gam s σ) := by
  intro t u e
  have a := wpt_eq h hs t
  have b := wpt_eq h hs u
  rcases h t with ht | ht <;> rcases h u with hu | hu <;>
    unfold gam at e
  · rw [if_neg (by omega), if_neg (by omega)] at e
    obtain ⟨e, -⟩ := Piece.face.inj e
    have e₀ := congrFun e 0
    have e₁ := congrFun e 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e₀ e₁
    omega
  · rw [if_neg (by omega), if_pos hu] at e
    exact absurd (Piece.face.inj e).2 (by decide)
  · rw [if_pos ht, if_neg (by omega)] at e
    exact absurd (Piece.face.inj e).2 (by decide)
  · rw [if_pos ht, if_pos hu] at e
    obtain ⟨e, -⟩ := Piece.face.inj e
    have e₀ := congrFun e 0
    have e₁ := congrFun e 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e₀ e₁
    omega

theorem diag_ne (a b : Cell 2) : diag s σ a ≠ diag s σ b ↔ diagH s σ a ≠ diagH s σ b :=
  not_congr ⟨fun h ↦ facts.flat_inj h, fun h ↦ congrArg flat h⟩

theorem not_bad_cell (x : Cell 2) : Piece.cell x ∉ bad (diag s σ) :=
  not_not_intro ⟨diagH s σ x, rfl⟩

/-- The faces across which the field changes: direction `0`. -/
theorem face_zero (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) (x : Cell 2) :
    Piece.face x 0 ∈ bad (diag s σ) ↔
      σ (tm s x + 1) = σ (tm s x) - 1 ∧ σ (tm s x) = sm x + 1 := by
  have e : x = ![x 0, x 1] := cell_eta x
  have n : x + dir 0 = ![x 0 + 1, x 1] := by
    conv_lhs => rw [e]
    exact add_dir_zero _ _
  have t' : tm s (x + dir 0) = tm s x + 1 := by
    rw [n]
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have m' : sm (x + dir 0) = sm x + 1 := by
    rw [n]
    simp only [sm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have par := h.parity (tm s x)
  have q : (σ (tm s x) - sm x) % 2 ≠ 0 := by
    unfold tm sm at *
    omega
  change diag s σ x ≠ diag s σ (x + dir 0) ↔ _
  rw [diag_ne]
  unfold diagH
  rw [t', m']
  rcases h (tm s x) with a | a <;> rw [a] <;> split_ifs <;> omega

/-- The faces across which the field changes: direction `1`. -/
theorem face_one (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) (x : Cell 2) :
    Piece.face x 1 ∈ bad (diag s σ) ↔
      σ (tm s x) = σ (tm s x - 1) + 1 ∧ σ (tm s x) = sm x + 1 := by
  have e : x = ![x 0, x 1] := cell_eta x
  have n : x + dir 1 = ![x 0, x 1 + 1] := by
    conv_lhs => rw [e]
    exact add_dir_one _ _
  have t' : tm s (x + dir 1) = tm s x - 1 := by
    rw [n]
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have m' : sm (x + dir 1) = sm x + 1 := by
    rw [n]
    simp only [sm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have par := h.parity (tm s x)
  have q : (σ (tm s x) - sm x) % 2 ≠ 0 := by
    unfold tm sm at *
    omega
  have st := h (tm s x - 1)
  rw [sub_add_cancel] at st
  change diag s σ x ≠ diag s σ (x + dir 1) ↔ _
  rw [diag_ne]
  unfold diagH
  rw [t', m']
  split_ifs <;> omega

/-- **The bad pieces of the field of a path are the faces of its steps.** -/
theorem bad_diag (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) :
    bad (diag s σ) = Set.range (gam s σ) := by
  ext p
  constructor
  · intro hp
    cases p with
    | cell x => exact absurd hp (not_bad_cell x)
    | face x i =>
      have e : x = ![x 0, x 1] := cell_eta x
      fin_cases i
      · change Piece.face x 0 ∈ bad (diag s σ) at hp
        change Piece.face x 0 ∈ _
        obtain ⟨a, b⟩ := (face_zero h hs x).1 hp
        refine ⟨tm s x, ?_⟩
        have w := wpt_eq h hs (tm s x)
        unfold gam
        rw [if_pos a]
        congr 1
        conv_rhs => rw [e]
        unfold tm sm at *
        congr 1
        · omega
        · congr 1
          omega
      · change Piece.face x 1 ∈ bad (diag s σ) at hp
        change Piece.face x 1 ∈ _
        obtain ⟨a, b⟩ := (face_one h hs x).1 hp
        refine ⟨tm s x - 1, ?_⟩
        have w := wpt_eq h hs (tm s x - 1)
        unfold gam
        rw [sub_add_cancel, if_neg (by omega)]
        congr 1
        conv_rhs => rw [e]
        unfold tm sm at *
        congr 1
        · omega
        · congr 1
          omega
  · rintro ⟨t, rfl⟩
    have w := wpt_eq h hs t
    rcases h t with a | a
    · have g : gam s σ t = .face ![(wpt s σ t) 0, (wpt s σ t) 1 - 1] 1 := by
        unfold gam
        rw [if_neg (by omega)]
      rw [g, face_one h hs]
      have t' : tm s ![(wpt s σ t) 0, (wpt s σ t) 1 - 1] = t + 1 := by
        simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      have m' : sm ![(wpt s σ t) 0, (wpt s σ t) 1 - 1] = σ t := by
        simp only [sm, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      rw [t', m', add_sub_cancel_right]
      exact ⟨a, a⟩
    · have g : gam s σ t = .face ![(wpt s σ t) 0 - 1, (wpt s σ t) 1 - 1] 0 := by
        unfold gam
        rw [if_pos a]
      rw [g, face_zero h hs]
      have t' : tm s ![(wpt s σ t) 0 - 1, (wpt s σ t) 1 - 1] = t := by
        simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      have m' : sm ![(wpt s σ t) 0 - 1, (wpt s σ t) 1 - 1] = σ t - 1 := by
        simp only [sm, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      rw [t', m']
      exact ⟨a, by omega⟩

theorem linked_gam (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) (t : ℤ) :
    Linked (bad (diag s σ)) (gam s σ t) (gam s σ (t + 1)) ∧
      Linked (bad (diag s σ)) (gam s σ (t + 1)) (gam s σ t) := by
  have m : ∀ u, gam s σ u ∈ bad (diag s σ) := fun u ↦ by
    rw [bad_diag h hs]
    exact ⟨u, rfl⟩
  have a : wpt s σ (t + 1) ∈ (gam s σ t).verts := (mem_gam h hs t _).2 (Or.inr rfl)
  have b : wpt s σ (t + 1) ∈ (gam s σ (t + 1)).verts := (mem_gam h hs (t + 1) _).2 (Or.inl rfl)
  exact ⟨⟨m _, m _, _, a, b⟩, ⟨m _, m _, _, b, a⟩⟩

theorem reach_gam (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) (t : ℤ) :
    Relation.ReflTransGen (Linked (bad (diag s σ))) (gam s σ 0) (gam s σ t) := by
  induction t using Int.induction_on with
  | zero => exact .refl
  | succ n ih => exact ih.tail (linked_gam h hs n).1
  | pred n ih =>
    have := (linked_gam h hs (-(n : ℤ) - 1)).2
    rw [sub_add_cancel] at this
    exact ih.tail this

/-- **The field of a path has one wall, and it is infinite.** -/
theorem isWall_diag (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) (w : Set (Piece 2)) :
    IsWall (bad (diag s σ)) w ↔ w = bad (diag s σ) := by
  have sym : ∀ p q, Linked (bad (diag s σ)) p q → Linked (bad (diag s σ)) q p := by
    rintro p q ⟨hp, hq, v, a, b⟩
    exact ⟨hq, hp, v, b, a⟩
  have all : ∀ p ∈ bad (diag s σ), {q | Relation.ReflTransGen (Linked (bad (diag s σ))) p q} =
      bad (diag s σ) := by
    intro p hp
    have from0 : ∀ u ∈ bad (diag s σ),
        Relation.ReflTransGen (Linked (bad (diag s σ))) (gam s σ 0) u := by
      intro u hu
      rw [bad_diag h hs] at hu
      obtain ⟨t, rfl⟩ := hu
      exact reach_gam h hs t
    have rev : ∀ a b, Relation.ReflTransGen (Linked (bad (diag s σ))) a b →
        Relation.ReflTransGen (Linked (bad (diag s σ))) b a := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ l ih => exact .head (sym _ _ l) ih
    have back : Relation.ReflTransGen (Linked (bad (diag s σ))) p (gam s σ 0) :=
      rev _ _ (from0 p hp)
    ext q
    refine ⟨fun hq ↦ ?_, fun hq ↦ back.trans (from0 q hq)⟩
    induction hq with
    | refl => exact hp
    | tail _ l _ => exact l.2.1
  have ne : gam s σ 0 ∈ bad (diag s σ) := by
    rw [bad_diag h hs]
    exact ⟨0, rfl⟩
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact all p hp
  · intro e
    exact ⟨_, ne, e.trans (all _ ne).symm⟩

theorem infinite_wall_diag (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) (w : Set (Piece 2))
    (hw : IsWall (bad (diag s σ)) w) : w.Infinite := by
  rw [(isWall_diag h hs w).1 hw, bad_diag h hs]
  exact Set.infinite_range_of_injective (gam_injective h hs)

/-- Paths which agree outside a finite stretch give fields which agree at all but finitely many
cells. -/
theorem finite_diag_ne {σ' : ℤ → ℤ} (h : IsPath σ) (h' : IsPath σ') {A : ℤ} {n : ℕ}
    (e : ∀ t, t < A ∨ A + n < t → σ t = σ' t) : {x | diag s σ x ≠ diag s σ' x}.Finite := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = |σ A| + |σ' A| + n := ⟨_, rfl⟩
  have sub : {x | diag s σ x ≠ diag s σ' x} ⊆
      (fun p : ℤ × ℤ ↦ (![(p.2 - 1 + p.1 + s) / 2, (p.2 - 1 - p.1 - s) / 2] : Cell 2)) ''
        (Set.Icc A (A + n) ×ˢ Set.Icc (-B - 1) (B + 1)) := by
    intro x hx
    have ne : diagH s σ x ≠ diagH s σ' x := fun c ↦ hx (congrArg flat c)
    have range : A ≤ tm s x ∧ tm s x ≤ A + n := by
      by_contra out
      refine ne ?_
      unfold diagH
      rw [e (tm s x) (by omega)]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, tm s x = A + k := ⟨(tm s x - A).toNat, by omega⟩
    have kn : (k : ℤ) ≤ n := by omega
    have a := h.abs_sub_le A k
    have b := h'.abs_sub_le A k
    rw [← hk, abs_le] at a b
    have c := abs_le.1 (le_refl |σ A|)
    have d := abs_le.1 (le_refl |σ' A|)
    have mr : -B - 1 ≤ sm x ∧ sm x ≤ B + 1 := by
      by_contra out
      refine ne ?_
      unfold diagH
      split_ifs <;> omega
    refine ⟨(tm s x, sm x), ⟨range, mr⟩, ?_⟩
    rw [cell_eta x]
    simp only [tm, sm, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    · omega
    · congr 1
      omega
  exact (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _).subset sub

theorem isColumn_diag (x : Cell 2) : IsColumn (diag s σ x) := isColumn_flat _

/-- The field of a path which agrees with the ground state far along is a configuration, and the
field alone is a family. -/
theorem isFamily_diag {g : Cell 2 → ℤ} {σ₀ : ℤ → ℤ} (hg : ∀ x, g x = diagH s σ₀ x)
    (h₀ : IsPath σ₀) (h : IsPath σ) (hs : (σ 0 + s) % 2 = 0) {A : ℤ} {n : ℕ}
    (e : ∀ t, t < A ∨ A + n < t → σ t = σ₀ t) : IsFamily g (diag s σ) ∅ where
  config := by
    refine ⟨isColumn_diag, ?_⟩
    refine (finite_diag_ne (s := s) h h₀ e).subset fun x hx ↦ ?_
    change diag s σ x ≠ flat (diagH s σ₀ x)
    rw [← hg]
    exact hx
  infinite := infinite_wall_diag h hs
  standard b hb := absurd hb (Finset.notMem_empty b)
  apart_base b hb := absurd hb (Finset.notMem_empty b)
  apart b hb := absurd hb (Finset.notMem_empty b)

/-- **The wall crosses every time.**  A field which agrees with that of a path at all but finitely
many cells changes across some face between the times `t` and `t + 1`. -/
theorem strip_bad {a : Cell 2 → Col} (ha : {x | a x ≠ diag s σ x}.Finite) (t : ℤ) :
    ∃ x : Cell 2, tm s x = t ∧ Piece.face x 0 ∈ bad a ∨
      tm s x = t + 1 ∧ Piece.face x 1 ∈ bad a := by
  by_contra none
  obtain ⟨z, hz⟩ : ∃ z : ℤ → Cell 2, ∀ m, z m = ![t + s + m, m] := ⟨_, fun _ ↦ rfl⟩
  have step : ∀ m, a (z (m + 1)) = a (z m) := by
    intro m
    have e₁ : z m + dir 0 = ![t + s + m + 1, m] := by
      rw [hz]
      exact add_dir_zero _ _
    have e₂ : ![t + s + m + 1, m] + dir 1 = z (m + 1) := by
      rw [add_dir_one, hz, add_assoc (t + s) m 1]
    have t₁ : tm s (z m) = t := by
      rw [hz]
      simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have t₂ : tm s ![t + s + m + 1, m] = t + 1 := by
      simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have f₁ : a (z m) = a (z m + dir 0) := by
      by_contra ne
      exact none ⟨z m, Or.inl ⟨t₁, ne⟩⟩
    have f₂ : a ![t + s + m + 1, m] = a (![t + s + m + 1, m] + dir 1) := by
      by_contra ne
      exact none ⟨_, Or.inr ⟨t₂, ne⟩⟩
    rw [e₂] at f₂
    rw [e₁] at f₁
    rw [f₁, f₂]
  have const : ∀ m, a (z m) = a (z 0) := by
    intro m
    induction m using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [step, ih]
    | pred n ih =>
      have := step (-(n : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  have inj : Function.Injective z := fun p q e ↦ by
    have := congrFun e 1
    rw [hz, hz] at this
    simpa using this
  have fin : (z ⁻¹' {x | a x ≠ diag s σ x}).Finite := ha.preimage inj.injOn
  obtain ⟨hi, hhi⟩ := fin.bddAbove
  obtain ⟨lo, hlo⟩ := fin.bddBelow
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = |hi| + |lo| + |σ t| + |t| + |s| + 1 := ⟨_, rfl⟩
  have b₁ := abs_le.1 (le_refl |hi|)
  have b₂ := abs_le.1 (le_refl |lo|)
  have b₃ := abs_le.1 (le_refl |σ t|)
  have b₄ := abs_le.1 (le_refl |t|)
  have b₅ := abs_le.1 (le_refl |s|)
  have n₁ := abs_nonneg hi
  have n₂ := abs_nonneg lo
  have n₃ := abs_nonneg (σ t)
  have n₄ := abs_nonneg t
  have n₅ := abs_nonneg s
  have far : ∀ m : ℤ, m = N ∨ m = -N → a (z m) = flat (diagH s σ (z m)) := by
    intro m hm
    by_contra ne
    have u : m ≤ hi := hhi ne
    have l : lo ≤ m := hlo ne
    omega
  have val : ∀ m : ℤ, diagH s σ (z m) = if σ t < t + s + 2 * m + 1 then 0 else 1 := by
    intro m
    have t₁ : tm s (z m) = t := by
      rw [hz]
      simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have m₁ : sm (z m) = t + s + 2 * m + 1 := by
      rw [hz]
      simp only [sm, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    unfold diagH
    rw [t₁, m₁]
  have top : a (z N) = flat 0 := by
    rw [far N (Or.inl rfl), val, if_pos (by omega)]
  have bot : a (z (-N)) = flat 1 := by
    rw [far (-N) (Or.inr rfl), val, if_neg (by omega)]
  have : flat 0 = flat 1 := by
    rw [← top, ← bot, const N, const (-N)]
  exact zero_ne_one (facts.flat_inj this)

/-- Different times are crossed by different faces: a stretch of `n` times costs `n` faces. -/
theorem exists_crossing {a : Cell 2 → Col} (ha : {x | a x ≠ diag s σ x}.Finite) :
    ∃ f : ℤ → Piece 2, Function.Injective f ∧ ∀ t, f t ∈ bad a ∧
      ∃ x i, f t = .face x i ∧ tm s x = t + if i = 0 then 0 else 1 := by
  have one : ∀ t, ∃ p : Piece 2, p ∈ bad a ∧
      ∃ x i, p = .face x i ∧ tm s x = t + if i = 0 then 0 else 1 := by
    intro t
    obtain ⟨x, h | h⟩ := strip_bad ha t
    · exact ⟨_, h.2, x, 0, rfl, by rw [if_pos rfl, add_zero, h.1]⟩
    · exact ⟨_, h.2, x, 1, rfl, by rw [if_neg (by decide), h.1]⟩
  choose f hf using one
  refine ⟨f, fun t u e ↦ ?_, hf⟩
  obtain ⟨x, i, ex, hx⟩ := (hf t).2
  obtain ⟨y, j, ey, hy⟩ := (hf u).2
  rw [e, ey] at ex
  obtain ⟨rfl, rfl⟩ := Piece.face.inj ex
  omega

/-- **A field with the heights `0` and `1` is an interface.** -/
theorem isInterface_zeroOne {h : Cell 2 → ℤ} (h01 : ∀ x, h x = 0 ∨ h x = 1) :
    IsInterface fun x ↦ flat (h x) := by
  obtain ⟨a, ha⟩ : ∃ a : Cell 2 → Col, ∀ x, a x = flat (h x) := ⟨_, fun _ ↦ rfl⟩
  have hfun : (fun x ↦ flat (h x)) = a := funext fun x ↦ (ha x).symm
  rw [hfun]
  obtain ⟨E, hE⟩ : ∃ E : Plaq 2 → Plaq 2 → Prop,
      ∀ p q, E p q ↔ p ∈ surface a ∧ q ∈ surface a ∧ Adjacent p q := ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hrel : (fun p q ↦ p ∈ surface a ∧ q ∈ surface a ∧ Adjacent p q) = E :=
    funext₂ fun p q ↦ propext (hE p q).symm
  have back : ∀ p q, Relation.ReflTransGen E p q → Relation.ReflTransGen E q p := by
    intro p q hpq
    induction hpq with
    | refl => exact .refl
    | tail _ l ih =>
      refine .head ((hE _ _).2 ?_) ih
      obtain ⟨m₁, m₂, adj⟩ := (hE _ _).1 l
      refine ⟨m₂, m₁, ?_⟩
      rcases adj with ⟨x, i, z, u, v⟩ | ⟨x, i, j, z, ne, u, v⟩
      · exact Or.inl ⟨x, i, z, v, u⟩
      · exact Or.inr ⟨x, i, j, z, ne, v, u⟩
  have top : ∀ x, Plaq.hor x (h x) ∈ surface a := by
    intro x
    change a x (h x - 1) ≠ a x (h x)
    rw [ha]
    unfold flat
    rw [if_pos (by omega), if_neg (lt_irrefl _)]
    decide
  have edge : ∀ (x : Cell 2) (i : Fin 2) (z : ℤ) (p q : Plaq 2), p ∈ surface a →
      q ∈ surface a → p ∈ flatEdge x i z → q ∈ flatEdge x i z → E p q :=
    fun x i z p q hp hq u v ↦ (hE p q).2 ⟨hp, hq, Or.inl ⟨x, i, z, u, v⟩⟩
  have m₁ : ∀ (x : Cell 2) (i : Fin 2) (z : ℤ), Plaq.hor x z ∈ flatEdge x i z :=
    fun _ _ _ ↦ Or.inl rfl
  have m₂ : ∀ (x : Cell 2) (i : Fin 2) (z : ℤ), Plaq.hor (x + dir i) z ∈ flatEdge x i z :=
    fun _ _ _ ↦ Or.inr (Or.inl rfl)
  have m₃ : ∀ (x : Cell 2) (i : Fin 2) (z : ℤ), Plaq.ver x i (z - 1) ∈ flatEdge x i z :=
    fun _ _ _ ↦ Or.inr (Or.inr (Or.inl rfl))
  have m₄ : ∀ (x : Cell 2) (i : Fin 2) (z : ℤ), Plaq.ver x i z ∈ flatEdge x i z :=
    fun _ _ _ ↦ Or.inr (Or.inr (Or.inr rfl))
  have side : ∀ (x : Cell 2) (i : Fin 2), h x ≠ h (x + dir i) → Plaq.ver x i 0 ∈ surface a := by
    intro x i ne
    change a x 0 ≠ a (x + dir i) 0
    rw [ha, ha]
    unfold flat
    rcases h01 x with e | e <;> rcases h01 (x + dir i) with f | f
    · exact absurd (e.trans f.symm) ne
    · rw [e, f, if_neg (lt_irrefl _), if_pos zero_lt_one]
      decide
    · rw [e, f, if_pos zero_lt_one, if_neg (lt_irrefl _)]
      decide
    · exact absurd (e.trans f.symm) ne
  have lower : ∀ (x : Cell 2) (i : Fin 2) (z : ℤ), z = 0 → (h x = 0 ∨ h x = 1) →
      Plaq.ver x i z ∈ flatEdge x i (h x) := by
    intro x i z hz h'
    subst hz
    rcases h' with e | e <;> rw [e]
    · exact m₄ x i 0
    · exact m₃ x i 1
  have near : ∀ (x : Cell 2) (i : Fin 2),
      Relation.ReflTransGen E (.hor x (h x)) (.hor (x + dir i) (h (x + dir i))) := by
    intro x i
    by_cases e : h x = h (x + dir i)
    · refine .single (edge x i (h x) _ _ (top _) (top _) (m₁ _ _ _) ?_)
      rw [← e]
      exact m₂ _ _ _
    · have v := side x i e
      have first : E (.hor x (h x)) (.ver x i 0) :=
        edge x i (h x) _ _ (top _) v (m₁ _ _ _) (lower x i 0 rfl (h01 x))
      have second : E (.ver x i 0) (.hor (x + dir i) (h (x + dir i))) := by
        refine edge x i (h (x + dir i)) _ _ v (top _) ?_ (m₂ _ _ _)
        rcases h01 (x + dir i) with f | f <;> rw [f]
        · exact m₄ x i 0
        · exact m₃ x i 1
      exact (Relation.ReflTransGen.single first).tail second
  have line : ∀ (i : Fin 2) (x : Cell 2) (n : ℤ), Relation.ReflTransGen E (.hor x (h x))
      (.hor (x + Pi.single i n) (h (x + Pi.single i n))) := by
    intro i x n
    have next : ∀ m : ℤ, x + Pi.single i m + dir i = x + Pi.single i (m + 1) := fun m ↦ by
      unfold dir
      rw [add_assoc, ← Pi.single_add]
    induction n using Int.induction_on with
    | zero =>
      rw [Pi.single_zero, add_zero]
    | succ n ih =>
      have := near (x + Pi.single i (n : ℤ)) i
      rw [next] at this
      exact ih.trans this
    | pred n ih =>
      have := near (x + Pi.single i (-(n : ℤ) - 1)) i
      rw [next, sub_add_cancel] at this
      exact ih.trans (back _ _ this)
  have all : ∀ x y : Cell 2, Relation.ReflTransGen E (.hor x (h x)) (.hor y (h y)) := by
    intro x y
    have e : x + Pi.single 0 (y 0 - x 0) + Pi.single 1 (y 1 - x 1) = y := by
      funext j
      fin_cases j <;> simp
    have two := line 1 (x + Pi.single 0 (y 0 - x 0)) (y 1 - x 1)
    rw [e] at two
    exact (line 0 x (y 0 - x 0)).trans two
  have home : ∀ p ∈ surface a, ∃ x : Cell 2, Relation.ReflTransGen E p (.hor x (h x)) := by
    intro p hp
    cases p with
    | hor x z =>
      have ez : z = h x := by
        have c : a x (z - 1) ≠ a x z := hp
        rw [ha] at c
        unfold flat at c
        by_contra ne
        refine c (if_congr ?_ rfl rfl)
        omega
      subst ez
      exact ⟨x, .refl⟩
    | ver x i z =>
      have c : a x z ≠ a (x + dir i) z := hp
      have ez : z = 0 := by
        rw [ha, ha] at c
        unfold flat at c
        by_contra ne
        refine c (if_congr ?_ rfl rfl)
        have := h01 x
        have := h01 (x + dir i)
        omega
      exact ⟨x, .single (edge x i (h x) _ _ hp (top x) (lower x i z ez (h01 x)) (m₁ _ _ _))⟩
  intro p hp q hq
  rw [hrel]
  obtain ⟨x, hx⟩ := home p hp
  obtain ⟨y, hy⟩ := home q hq
  exact hx.trans ((all x y).trans (back _ _ hy))

theorem isInterface_diag : IsInterface (diag s σ) :=
  isInterface_zeroOne fun x ↦ by
    unfold diagH
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **A field of heights `0` and `1` without overhangs is the field of a path**, if it agrees
with the field of a path at all but finitely many cells. -/
theorem exists_path_of_mono {h : Cell 2 → ℤ} (h01 : ∀ x, h x = 0 ∨ h x = 1)
    (mono : ∀ (x : Cell 2) (i : Fin 2), h (x + dir i) ≤ h x)
    (fin : {x | h x ≠ diagH s σ x}.Finite) :
    ∃ τ : ℤ → ℤ, IsPath τ ∧ (τ 0 + s) % 2 = 0 ∧ ∀ x, h x = diagH s τ x := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℤ → Cell 2, ∀ t m, c t m = ![t + s + m, m] :=
    ⟨_, fun _ _ ↦ rfl⟩
  have e₀ : ∀ t m, c t m + dir 0 = c (t + 1) m := fun t m ↦ by
    rw [hc, hc, add_dir_zero]
    congr 1
    ring
  have e₁ : ∀ t m, c (t + 1) m + dir 1 = c t (m + 1) := fun t m ↦ by
    rw [hc, hc, add_dir_one]
    congr 1
    ring
  have anti : ∀ t, Antitone fun m ↦ h (c t m) := by
    intro t
    refine antitone_int_of_succ_le fun m ↦ ?_
    rw [← e₁, ← e₀]
    exact (mono _ 1).trans (mono _ 0)
  have tmc : ∀ t m, tm s (c t m) = t := fun t m ↦ by
    rw [hc]
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have smc : ∀ t m, sm (c t m) = t + s + 2 * m + 1 := fun t m ↦ by
    rw [hc]
    simp only [sm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have ends : ∀ t, (∃ m, h (c t m) = 0) ∧ ∃ lb, ∀ m, h (c t m) = 0 → lb ≤ m := by
    intro t
    have inj : Function.Injective (c t) := fun p q e ↦ by
      have := congrFun e 1
      rw [hc, hc] at this
      simpa using this
    have f : (c t ⁻¹' {x | h x ≠ diagH s σ x}).Finite := fin.preimage inj.injOn
    obtain ⟨hi, hhi⟩ := f.bddAbove
    obtain ⟨lo, hlo⟩ := f.bddBelow
    obtain ⟨N, hN⟩ : ∃ N : ℤ, N = |hi| + |lo| + |σ t| + |t| + |s| + 1 := ⟨_, rfl⟩
    have b₁ := abs_le.1 (le_refl |hi|)
    have b₂ := abs_le.1 (le_refl |lo|)
    have b₃ := abs_le.1 (le_refl |σ t|)
    have b₄ := abs_le.1 (le_refl |t|)
    have b₅ := abs_le.1 (le_refl |s|)
    have n₁ := abs_nonneg hi
    have n₂ := abs_nonneg lo
    have n₃ := abs_nonneg (σ t)
    have n₄ := abs_nonneg t
    have n₅ := abs_nonneg s
    have far : ∀ m : ℤ, m = N ∨ m = -N → h (c t m) = diagH s σ (c t m) := by
      intro m hm
      by_contra ne
      have u : m ≤ hi := hhi ne
      have l : lo ≤ m := hlo ne
      omega
    have top : h (c t N) = 0 := by
      rw [far N (Or.inl rfl)]
      unfold diagH
      rw [tmc, smc, if_pos (by omega)]
    have bot : h (c t (-N)) = 1 := by
      rw [far (-N) (Or.inr rfl)]
      unfold diagH
      rw [tmc, smc, if_neg (by omega)]
    refine ⟨⟨N, top⟩, -N, fun m hm ↦ ?_⟩
    by_contra lt
    have le : h (c t (-N)) ≤ h (c t m) := anti t (show m ≤ -N by omega)
    rw [bot, hm] at le
    exact absurd le (by decide)
  have least : ∀ t, ∃ μ, h (c t μ) = 0 ∧ ∀ m, h (c t m) = 0 → μ ≤ m := by
    intro t
    obtain ⟨m, hm⟩ := (ends t).1
    obtain ⟨lb, hlb⟩ := (ends t).2
    exact Int.exists_least_of_bdd ⟨lb, fun z hz ↦ hlb z hz⟩ ⟨m, hm⟩
  choose μ hμ hmin using least
  have zero : ∀ t m, h (c t m) = 0 ↔ μ t ≤ m := by
    intro t m
    refine ⟨hmin t m, fun le ↦ ?_⟩
    have a : h (c t m) ≤ h (c t (μ t)) := anti t le
    rw [hμ] at a
    rcases h01 (c t m) with e | e
    · exact e
    · omega
  have step : ∀ t, μ (t + 1) = μ t ∨ μ (t + 1) = μ t - 1 := by
    intro t
    have up : μ (t + 1) ≤ μ t := by
      refine (zero _ _).1 ?_
      have a := mono (c t (μ t)) 0
      rw [e₀, hμ] at a
      rcases h01 (c (t + 1) (μ t)) with e | e
      · exact e
      · omega
    have down : μ t ≤ μ (t + 1) + 1 := by
      refine (zero _ _).1 ?_
      have a := mono (c (t + 1) (μ (t + 1))) 1
      rw [e₁, hμ] at a
      rcases h01 (c t (μ (t + 1) + 1)) with e | e
      · exact e
      · omega
    omega
  refine ⟨fun t ↦ t + s + 2 * μ t, fun t ↦ ?_, ?_, fun x ↦ ?_⟩
  · change t + 1 + s + 2 * μ (t + 1) = t + s + 2 * μ t + 1 ∨
      t + 1 + s + 2 * μ (t + 1) = t + s + 2 * μ t - 1
    have := step t
    omega
  · change (0 + s + 2 * μ 0 + s) % 2 = 0
    omega
  · have ex : c (tm s x) (x 1) = x := by
      rw [hc]
      conv_rhs => rw [cell_eta x]
      congr 1
      unfold tm
      ring
    have z := zero (tm s x) (x 1)
    rw [ex] at z
    have m' : sm x = tm s x + s + 2 * x 1 + 1 := by
      unfold sm tm
      ring
    unfold diagH
    change h x = if tm s x + s + 2 * μ (tm s x) < sm x then 0 else 1
    rcases h01 x with e | e
    · rw [if_pos (by have := z.1 e; omega), e]
    · rw [if_neg (fun lt ↦ ?_), e]
      have := z.2 (by omega)
      omega

end ColdIsing.Stepped
