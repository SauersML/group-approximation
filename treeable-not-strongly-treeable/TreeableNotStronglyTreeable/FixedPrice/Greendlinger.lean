/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.FixedPrice.Weights

/-!
# A Greendlinger lemma for cells with positive boundaries

Each cell `c` has a boundary `bd c`, a list of different letters, and two different cells share at most one
letter.  One cell `p` has the boundary `z e`, all others have at least seven letters and do not contain `z`.

`greendlinger`: if `w` is a reduced word without the letter `z`, and `z w` is trivial modulo the cells, then
`w` is the letter `e`, or it contains a piece `J` such that `J⁻¹` is, up to at most three letters, the
whole boundary of a cell `c ≠ p`, read from some point on, forwards or backwards.

The proof counts corners in a picture on a sphere (`Picture.lean`) with as few cells as possible.  There no
two cells with the same boundary are neighbours, so two neighbouring cells share only one edge.  The corners
get weights with a small sum over each face; Euler's formula then gives a cell `c ≠ p` with a small sum, and
in such a cell almost all edges lead to the outer vertex, one after the other.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable.FixedPrice

open Equiv

universe u v

section Cells

variable {A : Type u} {C : Type v} {bd : C → List A}

/-- The boundary of a cell as a positive word. -/
def cellR (bd : C → List A) (c : C) : List (A × Bool) :=
  (bd c).map fun a => (a, true)

theorem cellWord_true (c : C) : cellWord (cellR bd) (c, true) = (bd c).map fun a => (a, true) :=
  rfl

theorem cellWord_false (c : C) :
    cellWord (cellR bd) (c, false) = (bd c).reverse.map fun a => (a, false) := by
  change ((((bd c).map fun a => (a, true)).map bar).reverse : List (A × Bool)) = _
  rw [List.map_map, List.map_reverse]
  rfl

theorem mem_cell {c : C} {s : Bool} {x : A × Bool} :
    x ∈ cellWord (cellR bd) (c, s) ↔ x.1 ∈ bd c ∧ x.2 = s := by
  obtain ⟨a, b⟩ := x
  cases s
  · rw [cellWord_false, List.mem_map]
    constructor
    · rintro ⟨a', h, h1⟩
      rw [← h1]
      exact ⟨List.mem_reverse.1 h, rfl⟩
    · rintro ⟨h, h1⟩
      exact ⟨a, List.mem_reverse.2 h, Prod.ext rfl h1.symm⟩
  · rw [cellWord_true, List.mem_map]
    constructor
    · rintro ⟨a', h, h1⟩
      rw [← h1]
      exact ⟨h, rfl⟩
    · rintro ⟨h, h1⟩
      exact ⟨a, h, Prod.ext rfl h1.symm⟩

theorem length_cell (c : C) (s : Bool) :
    (cellWord (cellR bd) (c, s)).length = (bd c).length := by
  cases s
  · rw [cellWord_false, List.length_map, List.length_reverse]
  · rw [cellWord_true, List.length_map]

theorem nodup_cell {c : C} (h : (bd c).Nodup) (s : Bool) :
    (cellWord (cellR bd) (c, s)).Nodup := by
  cases s
  · rw [cellWord_false]
    exact (List.nodup_reverse.2 h).map fun a b e => (Prod.ext_iff.1 e).1
  · rw [cellWord_true]
    exact h.map fun a b e => (Prod.ext_iff.1 e).1

/-- The hypotheses of `greendlinger` on the cells and on the word `w`. -/
structure Small (bd : C → List A) (p : C) (z e : A) (w : List (A × Bool)) : Prop where
  nodup : ∀ c, (bd c).Nodup
  two : ∀ c c' a b, a ≠ b → a ∈ bd c → b ∈ bd c → a ∈ bd c' → b ∈ bd c' → c = c'
  special : bd p = [z, e]
  notMem : ∀ c, c ≠ p → z ∉ bd c
  seven : ∀ c, c ≠ p → 7 ≤ (bd c).length
  red : FreeGroup.IsReduced w
  w_ne : ∀ x ∈ w, x.1 ≠ z
  w_ne_e : w ≠ [(e, true)]

/-- A picture with the outer vertex `z₀ :: O`, whose word is `z w`, and with the cells `Rs`, in which no two
neighbouring cells have the same boundary. -/
structure Diagram {D : Type} [Fintype D] (bd : C → List A) (z : A) (w : List (A × Bool))
    (lab : D → A × Bool) (σ α : Perm D) (z₀ : D) (O : List D) (Rs : List (List D)) : Prop where
  pic : IsPic lab σ α ((z₀ :: O) :: Rs)
  lab_zero : lab z₀ = (z, true)
  lab_rest : O.map lab = w
  cell : ∀ r ∈ Rs, ∃ c s, r.map lab = cellWord (cellR bd) (c, s)
  nodip : ∀ r ∈ Rs, ∀ r' ∈ Rs, ∀ a ∈ r, α a ∈ r' → ∀ c s s',
    r.map lab = cellWord (cellR bd) (c, s) → r'.map lab = cellWord (cellR bd) (c, s') → False

theorem row_lab {D : Type} {lab : D → A × Bool} {r : List D} {c : C} {s : Bool}
    (hr : r.map lab = cellWord (cellR bd) (c, s)) {y : D} (hy : y ∈ r) :
    (lab y).1 ∈ bd c ∧ (lab y).2 = s := by
  have h1 : lab y ∈ r.map lab := List.mem_map_of_mem hy
  rw [hr] at h1
  exact mem_cell.1 h1

/-- A picture with as few cells as possible has no neighbouring cells with the same boundary. -/
theorem exists_diagram {p : C} {z e : A} {w : List (A × Bool)} (H : Small bd p z e w)
    (ho : FreeGroup.mk ((z, true) :: w) ∈
      Subgroup.normalClosure (Set.range fun c => FreeGroup.mk (cellR bd c))) :
    ∃ (D : Type) (_ : Fintype D) (lab : D → A × Bool) (σ α : Perm D) (z₀ : D) (O : List D)
      (Rs : List (List D)), Diagram bd z w lab σ α z₀ O Rs := by
  classical
  have hne : ∀ c, cellR bd c ≠ [] := by
    intro c h
    have h1 : (bd c).length = 0 := by
      rw [← length_cell c true, cellWord_true]
      exact congrArg List.length h
    by_cases hc : c = p
    · rw [hc, H.special] at h1
      exact absurd h1 (by simp)
    · have h2 := H.seven c hc
      omega
  have hex : ∃ n : ℕ, ∃ ws : List (List (A × Bool)), ws.length = n ∧
      (∀ x ∈ ws, ∃ c s, x = cellWord (cellR bd) (c, s)) ∧ Fill (((z, true) :: w) :: ws) := by
    obtain ⟨rows, h⟩ := exists_fill (cellR bd) hne _ ho
    refine ⟨_, rows.map (cellWord (cellR bd)), rfl, ?_, h⟩
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨c.1, c.2, rfl⟩
  obtain ⟨ws, hlen, hws, D, _, lab, σ, α, vs, hpic, hvs⟩ := Nat.find_spec hex
  obtain ⟨O₀, Rs, rfl, hO, rfl⟩ := List.map_eq_cons_iff.1 hvs
  obtain ⟨z₀, O, rfl, hz, hO'⟩ := List.map_eq_cons_iff.1 hO
  refine ⟨D, inferInstance, lab, σ, α, z₀, O, Rs, hpic, hz, hO', ?_, ?_⟩
  · intro r hr
    exact hws _ (List.mem_map_of_mem hr)
  · intro r hr r' hr' a ha ha' c s s' hc hc'
    have h1 := (row_lab hc ha).2
    have h2 := (row_lab hc' ha').2
    have hs : s' = !s := by
      rw [← h1, ← h2, hpic.lab_inv]
      rfl
    have hne' : r' ≠ r := by
      intro h3
      rw [h3] at ha'
      have h4 := (row_lab hc ha').2
      rw [h2, hs] at h4
      cases s <;> exact absurd h4 (by decide)
    obtain ⟨t, ht⟩ := exists_perm_pair hr hr' hne'
    have h5 : IsPic lab σ α ((z₀ :: O) :: r :: r' :: t) := hpic.permute (ht.symm.cons _)
    have h6 := h5.dipole ha ha' (by rw [hc, hc', hs, cellWord_not])
      (by rw [hc]; exact nodup_cell (H.nodup c) s)
    have h7 : ((z₀ :: O).map lab) = (z, true) :: w := by rw [List.map_cons, hz, hO']
    rw [h7] at h6
    have h8 := ht.length_eq
    rw [List.length_map] at hlen
    simp only [List.length_cons] at h8
    refine Nat.find_min hex (m := t.length) (by omega) ⟨_, List.length_map _, ?_, h6⟩
    intro x hx
    obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.1 hx
    exact hws _ (List.mem_map_of_mem (ht.mem_iff.2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr₁))))

end Cells

/-! ### The weight of a corner -/

section Weight

variable {D : Type}

open Classical in
/-- The weight of the corner between the darts `y` and `σ y`, times six: `O` is the outer vertex and `L` the
list of the living darts.  The two edges of the corner are those of `y` and of `σ y`. -/
noncomputable def wt (σ α : Perm D) (O L : List D) (y : D) : ℤ :=
  if y ∈ O then 0 else if y ∉ L then -6 else if α (σ (α (σ y))) = y then 0 else
    if α y ∈ O ∧ α (σ y) ∈ O then 6 else if α y ∈ O ∨ α (σ y) ∈ O then 3 else 2

variable {σ α : Perm D} {O L : List D} {y : D}

theorem wt_outer (h : y ∈ O) : wt σ α O L y = 0 := by
  rw [wt, ite_eq_left h]

theorem wt_dead (h : y ∉ O) (h1 : y ∉ L) : wt σ α O L y = -6 := by
  rw [wt, ite_eq_right h, ite_eq_left h1]

theorem wt_bigon (h : y ∉ O) (h1 : y ∈ L) (h2 : α (σ (α (σ y))) = y) : wt σ α O L y = 0 := by
  rw [wt, ite_eq_right h, ite_eq_right (not_not.2 h1), ite_eq_left h2]

theorem wt_two (h : y ∉ O) (h1 : y ∈ L) (h2 : α (σ (α (σ y))) ≠ y) (h3 : α y ∈ O)
    (h4 : α (σ y) ∈ O) : wt σ α O L y = 6 := by
  rw [wt, ite_eq_right h, ite_eq_right (not_not.2 h1), ite_eq_right h2, ite_eq_left ⟨h3, h4⟩]

theorem wt_left (h : y ∉ O) (h1 : y ∈ L) (h2 : α (σ (α (σ y))) ≠ y) (h3 : α y ∈ O)
    (h4 : α (σ y) ∉ O) : wt σ α O L y = 3 := by
  rw [wt, ite_eq_right h, ite_eq_right (not_not.2 h1), ite_eq_right h2, ite_eq_right (mt And.right h4),
    ite_eq_left (Or.inl h3)]

theorem wt_right (h : y ∉ O) (h1 : y ∈ L) (h2 : α (σ (α (σ y))) ≠ y) (h3 : α y ∉ O)
    (h4 : α (σ y) ∈ O) : wt σ α O L y = 3 := by
  rw [wt, ite_eq_right h, ite_eq_right (not_not.2 h1), ite_eq_right h2, ite_eq_right (mt And.left h3),
    ite_eq_left (Or.inr h4)]

theorem wt_none (h : y ∉ O) (h1 : y ∈ L) (h2 : α (σ (α (σ y))) ≠ y) (h3 : α y ∉ O)
    (h4 : α (σ y) ∉ O) : wt σ α O L y = 2 := by
  rw [wt, ite_eq_right h, ite_eq_right (not_not.2 h1), ite_eq_right h2, ite_eq_right (mt And.left h3),
    ite_eq_right (not_or.2 ⟨h3, h4⟩)]

end Weight

/-! ### The count -/

namespace Diagram

variable {A : Type u} {C : Type v} {bd : C → List A} {p : C} {z e : A} {w : List (A × Bool)}
  {D : Type} {lab : D → A × Bool} {σ α : Perm D} {z₀ : D} {O : List D} {Rs : List (List D)}

theorem live_cases {y : D} (hy : y ∈ ((z₀ :: O) :: Rs).flatten) :
    y ∈ z₀ :: O ∨ ∃ r ∈ Rs, y ∈ r := by
  rwa [List.flatten_cons, List.mem_append, List.mem_flatten] at hy

theorem outer_live {y : D} (hy : y ∈ z₀ :: O) : y ∈ ((z₀ :: O) :: Rs).flatten := by
  rw [List.flatten_cons]
  exact List.mem_append_left _ hy

theorem row_live {r : List D} (hr : r ∈ Rs) {y : D} (hy : y ∈ r) :
    y ∈ ((z₀ :: O) :: Rs).flatten := by
  rw [List.flatten_cons]
  exact List.mem_append_right _ (List.mem_flatten_of_mem hr hy)

variable [Fintype D] (K : Diagram bd z w lab σ α z₀ O Rs)

include K

theorem row_notMem {r : List D} (hr : r ∈ Rs) {y : D} (hy : y ∈ r) : y ∉ z₀ :: O := by
  have h1 := K.pic.nodup
  rw [List.flatten_cons, List.nodup_append'] at h1
  exact fun h2 => h1.2.2 h2 (List.mem_flatten_of_mem hr hy)

theorem row_nodup {r : List D} (hr : r ∈ Rs) : r.Nodup :=
  (List.nodup_flatten.1 K.pic.nodup).1 r (List.mem_cons_of_mem _ hr)

theorem outer_cyc : Cyc σ (z₀ :: O) :=
  K.pic.cyc _ List.mem_cons_self

theorem row_cyc {r : List D} (hr : r ∈ Rs) : Cyc σ r :=
  K.pic.cyc r (List.mem_cons_of_mem _ hr)

theorem outer_iff {y : D} : σ y ∈ z₀ :: O ↔ y ∈ z₀ :: O :=
  K.outer_cyc.apply_mem_iff

theorem eq_zero_of_letter (H : Small bd p z e w) {y : D} (hy : y ∈ z₀ :: O)
    (hz : (lab y).1 = z) : y = z₀ := by
  rcases List.mem_cons.1 hy with h | h
  · exact h
  · exfalso
    refine H.w_ne (lab y) ?_ hz
    rw [← K.lab_rest]
    exact List.mem_map_of_mem h

/-- Neighbours at a living vertex are never joined with each other. -/
theorem sigma_ne (H : Small bd p z e w) {y : D} (hy : y ∈ ((z₀ :: O) :: Rs).flatten) :
    σ y ≠ α y := by
  intro he
  have hlab : lab (σ y) = bar (lab y) := by rw [he, K.pic.lab_inv]
  rcases live_cases hy with hy | ⟨r, hr, hy⟩
  · have hs := K.outer_cyc.apply_mem hy
    rcases List.mem_cons.1 hy with h1 | h1
    · have h2 : σ y = z₀ := K.eq_zero_of_letter H hs (by rw [hlab, h1, K.lab_zero]; rfl)
      rw [h2, h1, K.lab_zero] at hlab
      exact bar_ne _ hlab.symm
    · obtain ⟨U, V, hUV⟩ := List.append_of_mem h1
      have h3 := (run_cons.1 K.outer_cyc.head).2
      rw [hUV] at h3
      obtain ⟨x, -, h4⟩ := (run_append _ _ _ _).1 h3
      obtain ⟨h5, h6⟩ := run_cons.1 h4
      rw [← h5] at h6
      cases V with
      | nil =>
        have h7 : σ y = z₀ := h6
        rw [h7, K.lab_zero] at hlab
        have h8 : (lab y).1 = z := (congrArg Prod.fst hlab).symm
        refine H.w_ne (lab y) ?_ h8
        rw [← K.lab_rest]
        exact List.mem_map_of_mem h1
      | cons b V =>
        have h7 : b = σ y := (run_cons.1 h6).1
        have h8 := H.red
        rw [← K.lab_rest, hUV, List.map_append, List.map_cons, List.map_cons, h7, hlab] at h8
        have h9 := (List.isChain_cons_cons.1 (List.isChain_append.1 h8).2.1).1
        exact bar_ne (lab y) (Prod.ext rfl (h9 rfl).symm)
  · obtain ⟨c, s, hc⟩ := K.cell r hr
    have h1 := (row_lab hc hy).2
    have h2 := (row_lab hc ((K.row_cyc hr).apply_mem hy)).2
    rw [hlab] at h2
    have h3 : (!(lab y).2) = s := h2
    rw [h1] at h3
    cases s <;> exact absurd h3 (by decide)

/-- If the two edges of a corner of a cell bound a face with two sides, then both lead to the outer
vertex. -/
theorem bigon (H : Small bd p z e w) {r : List D} (hr : r ∈ Rs) {c : C} {s : Bool}
    (hc : r.map lab = cellWord (cellR bd) (c, s)) (h2 : 2 ≤ (bd c).length) {y : D} (hy : y ∈ r)
    (hb : α (σ (α (σ y))) = y) :
    σ (α (σ y)) = α y ∧ α y ∈ z₀ :: O ∧ α (σ y) ∈ z₀ :: O := by
  have he : σ (α (σ y)) = α y := by
    have h1 := congrArg α hb
    rwa [K.pic.inv] at h1
  have hlen : 2 ≤ r.length := by
    have h1 := congrArg List.length hc
    rw [List.length_map, length_cell] at h1
    omega
  have hσy := (K.row_cyc hr).apply_mem hy
  have hne := (K.row_cyc hr).apply_ne (K.row_nodup hr) hlen hy
  rcases live_cases (K.pic.alpha_live (row_live hr hσy)) with h1 | ⟨r', hr', h1⟩
  · refine ⟨he, ?_, h1⟩
    rw [← he]
    exact K.outer_cyc.apply_mem h1
  · exfalso
    obtain ⟨c', s', hc'⟩ := K.cell r' hr'
    have h3 : α y ∈ r' := by
      rw [← he]
      exact (K.row_cyc hr').apply_mem h1
    have a1 := row_lab hc hy
    have a2 := row_lab hc hσy
    have a3 := row_lab hc' h3
    have a4 := row_lab hc' h1
    rw [K.pic.lab_inv] at a3 a4
    have hlet : (lab y).1 ≠ (lab (σ y)).1 := by
      intro h4
      have h5 : lab (σ y) = lab y := Prod.ext h4.symm (a2.2.trans a1.2.symm)
      have h6 : (r.map lab).Nodup := by
        rw [hc]
        exact nodup_cell (H.nodup c) s
      exact hne (List.inj_on_of_nodup_map h6 hσy hy h5)
    have h6 : c = c' := H.two c c' _ _ hlet a1.1 a2.1 a3.1 a4.1
    rw [← h6] at hc'
    exact K.nodip r hr r' hr' y hy h3 c s s' hc hc'

/-- The faces have small sums. -/
theorem sum_wt_le (H : Small bd p z e w) :
    ∑ y, wt σ α (z₀ :: O) ((z₀ :: O) :: Rs).flatten y ≤
      6 * (Fintype.card D : ℤ) - 12 * (nc (α * σ) : ℤ) := by
  classical
  obtain ⟨g, hg1, hg0⟩ := exists_indicator fun y : D => y ∈ z₀ :: O
  have hgn : ∀ y, 0 ≤ g y := fun y => by
    by_cases h : y ∈ z₀ :: O
    · exact zero_le_one.trans (hg1 y h).ge
    · exact (hg0 y h).ge
  have hdead : ∀ y, y ∉ ((z₀ :: O) :: Rs).flatten → (α * σ) y = y := fun y hy => by
    rw [Perm.mul_apply, K.pic.dead y hy, K.pic.inv]
  refine face_sum (α * σ) g (fun y => g (α y)) _ hgn ?_ ?_ ?_ ?_ ?_
  · intro y
    have h1 : α ((α * σ) y) = σ y := by rw [Perm.mul_apply, K.pic.inv]
    change g (α ((α * σ) y)) = g y
    rw [h1]
    by_cases h : y ∈ z₀ :: O
    · rw [hg1 y h, hg1 _ (K.outer_iff.2 h)]
    · rw [hg0 y h, hg0 _ fun h2 => h (K.outer_iff.1 h2)]
  · intro y hy
    have hL : y ∉ ((z₀ :: O) :: Rs).flatten := by
      intro h
      refine K.sigma_ne H h ?_
      rw [Perm.mul_apply] at hy
      have h1 := congrArg α hy
      rwa [K.pic.inv] at h1
    exact (wt_dead (fun h => hL (outer_live h)) hL).le
  · intro y hy hψ
    have hyy : α (σ (α (σ y))) = y := hψ
    by_cases h : y ∈ z₀ :: O
    · exact (wt_outer h).le
    · by_cases hL : y ∈ ((z₀ :: O) :: Rs).flatten
      · exact (wt_bigon h hL hyy).le
      · exact absurd (hdead y hL) hy
  · intro y hψ
    have hyy : α (σ (α (σ y))) ≠ y := hψ
    by_cases h : y ∈ z₀ :: O
    · rw [wt_outer h, hg1 y h]
      norm_num
    · rw [hg0 y h]
      by_cases hL : y ∈ ((z₀ :: O) :: Rs).flatten
      · by_cases h1 : α y ∈ z₀ :: O <;> by_cases h2 : α (σ y) ∈ z₀ :: O
        · rw [wt_two h hL hyy h1 h2]
          norm_num
        · rw [wt_left h hL hyy h1 h2]
          norm_num
        · rw [wt_right h hL hyy h1 h2]
          norm_num
        · rw [wt_none h hL hyy h1 h2]
          norm_num
      · rw [wt_dead h hL]
        norm_num
  · intro y hψ hle
    have hyy : α (σ (α (σ y))) ≠ y := hψ
    have e1 : (α * σ) y = α (σ y) := rfl
    change g (α y) + g ((α * σ) y) ≤ 1 at hle
    change _ ≤ 2 - 2 * g y + g (α y) + g ((α * σ) y)
    rw [e1] at hle ⊢
    have n1 := hgn (α y)
    have n2 := hgn (α (σ y))
    by_cases h : y ∈ z₀ :: O
    · rw [wt_outer h, hg1 y h]
      omega
    · rw [hg0 y h]
      by_cases hL : y ∈ ((z₀ :: O) :: Rs).flatten
      · by_cases h1 : α y ∈ z₀ :: O <;> by_cases h2 : α (σ y) ∈ z₀ :: O
        · rw [hg1 _ h1, hg1 _ h2] at hle
          exact absurd hle (by norm_num)
        · rw [wt_left h hL hyy h1 h2, hg1 _ h1, hg0 _ h2]
          norm_num
        · rw [wt_right h hL hyy h1 h2, hg0 _ h1, hg1 _ h2]
          norm_num
        · rw [wt_none h hL hyy h1 h2, hg0 _ h1, hg0 _ h2]
          norm_num
      · rw [wt_dead h hL]
        omega

/-- Euler's formula: the sum of the weights of all cells is at most `12` times their number, minus `12`. -/
theorem rows_sum (H : Small bd p z e w) :
    (Rs.map fun r => (r.map (wt σ α (z₀ :: O) ((z₀ :: O) :: Rs).flatten)).sum).sum ≤
      12 * (Rs.length : ℤ) - 12 := by
  classical
  have hsum := K.sum_wt_le H
  obtain ⟨W, hW⟩ : ∃ W : D → ℤ, W = wt σ α (z₀ :: O) ((z₀ :: O) :: Rs).flatten := ⟨_, rfl⟩
  have hWO : ∀ y ∈ z₀ :: O, W y = 0 := fun y hy => by rw [hW, wt_outer hy]
  have hWd : ∀ y, y ∉ ((z₀ :: O) :: Rs).flatten → W y = -6 := fun y hy => by
    rw [hW, wt_dead (fun h => hy (outer_live h)) hy]
  rw [← hW] at hsum ⊢
  obtain ⟨L, hL⟩ : ∃ L, L = ((z₀ :: O) :: Rs).flatten := ⟨_, rfl⟩
  have hLn : L.Nodup := by
    rw [hL]
    exact K.pic.nodup
  have hσL : ∀ y, σ y ∈ L ↔ y ∈ L := fun y => by
    rw [hL]
    exact K.pic.live_iff
  have hαL : ∀ y, α y ∈ L ↔ y ∈ L := fun y => by
    rw [hL]
    refine ⟨fun h => ?_, fun h => K.pic.alpha_live h⟩
    have h1 := K.pic.alpha_live h
    rwa [K.pic.inv] at h1
  have hdead : ∀ y, y ∉ L → σ y = α y := fun y hy => K.pic.dead y (by rwa [hL] at hy)
  have hz₀L : z₀ ∈ L := by
    rw [hL]
    exact outer_live List.mem_cons_self
  rw [← hL] at hWd
  have hsgn : ∀ y, (lab (α y)).2 = !(lab y).2 := fun y => by
    rw [K.pic.lab_inv]
    rfl
  obtain ⟨P, hP⟩ : ∃ P : Finset D, ∀ y, y ∈ P ↔ y ∉ L ∧ (lab y).2 = true :=
    ⟨Finset.univ.filter fun y => y ∉ L ∧ (lab y).2 = true, fun y => by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ y)⟩
  have hneg : ∀ y, y ∉ L → (lab y).2 ≠ true → α y ∈ P := fun y h1 h2 =>
    (hP _).2 ⟨fun h => h1 ((hαL y).1 h), by
      rw [hsgn, Bool.eq_false_iff.2 h2, Bool.not_false]⟩
  -- the vertices
  have e1 : nc σ ≤ 1 + Rs.length + P.card := by
    refine (nc_le_card_of_forall_exists σ
      ((((z₀ :: O) :: Rs).map fun r => r.headD z₀).toFinset ∪ P) ?_).trans ?_
    · intro y
      by_cases hy : y ∈ L
      · rw [hL, List.mem_flatten] at hy
        obtain ⟨r, hr, hy⟩ := hy
        refine ⟨r.headD z₀, Finset.mem_union_left _
          (List.mem_toFinset.2 (List.mem_map_of_mem hr)), ?_⟩
        refine (K.pic.cyc r hr).sameCycle ?_ hy
        cases r with
        | nil => exact absurd hy List.not_mem_nil
        | cons x t => exact List.mem_cons_self
      · by_cases hy2 : (lab y).2 = true
        · exact ⟨y, Finset.mem_union_right _ ((hP y).2 ⟨hy, hy2⟩), Perm.SameCycle.refl σ y⟩
        · refine ⟨α y, Finset.mem_union_right _ (hneg y hy hy2), ?_⟩
          rw [← hdead y hy]
          exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl σ y)
    · refine (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((List.toFinset_card_le _).trans ?_) _)
      rw [List.length_map, List.length_cons]
      omega
  -- the components
  obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : D → Option D, (∀ y, y ∈ L → κ y = none) ∧
      ∀ y, y ∉ L → κ y = some (if (lab y).2 = true then y else α y) :=
    ⟨fun y => if y ∈ L then none else some (if (lab y).2 = true then y else α y),
      fun y h => ite_eq_left h, fun y h => ite_eq_right h⟩
  have hκα : ∀ y, κ (α y) = κ y := by
    intro y
    by_cases hy : y ∈ L
    · rw [hκ1 _ hy, hκ1 _ ((hαL y).2 hy)]
    · rw [hκ2 _ hy, hκ2 _ fun h => hy ((hαL y).1 h), hsgn, K.pic.inv]
      cases (lab y).2 <;> rfl
  have hκσ : ∀ y, κ (σ y) = κ y := by
    intro y
    by_cases hy : y ∈ L
    · rw [hκ1 _ hy, hκ1 _ ((hσL y).2 hy)]
    · rw [hdead y hy, hκα]
  have e2 : P.card + 1 ≤ (Finset.univ.image κ).card := by
    have hs : insert none (P.image some) ⊆ Finset.univ.image κ := by
      intro t ht
      rcases Finset.mem_insert.1 ht with ht | ht
      · rw [ht]
        exact Finset.mem_image.2 ⟨z₀, Finset.mem_univ _, hκ1 _ hz₀L⟩
      · obtain ⟨y, hy, hyt⟩ := Finset.mem_image.1 ht
        have hy' := (hP y).1 hy
        exact Finset.mem_image.2 ⟨y, Finset.mem_univ _, by rw [hκ2 _ hy'.1, ite_eq_left hy'.2, hyt]⟩
    have h1 := Finset.card_le_card hs
    have h2 : (none : Option D) ∉ P.image some := by
      intro h
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h
      exact Option.some_ne_none y hy
    rwa [Finset.card_insert_of_notMem h2,
      Finset.card_image_of_injective _ (Option.some_injective D)] at h1
  have e3 := K.pic.sph (Option D) κ hκσ hκα
  -- the dead darts
  have e4 : (Finset.univ.filter fun y => y ∉ L).card ≤ P.card + P.card := by
    have hs : (Finset.univ.filter fun y => y ∉ L) ⊆ P ∪ P.image fun y => α y := by
      intro y hy
      have hy1 := (Finset.mem_filter.1 hy).2
      by_cases hy2 : (lab y).2 = true
      · exact Finset.mem_union_left _ ((hP y).2 ⟨hy1, hy2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨α y, hneg y hy1 hy2, K.pic.inv y⟩)
    refine ((Finset.card_le_card hs).trans (Finset.card_union_le _ _)).trans ?_
    exact Nat.add_le_add_left Finset.card_image_le _
  -- the sum over all darts
  have e5 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ L) W
  have e6 : ∑ y ∈ Finset.univ.filter (fun y => y ∉ L), W y =
      -6 * ((Finset.univ.filter fun y => y ∉ L).card : ℤ) := by
    have h1 : ∀ y ∈ Finset.univ.filter (fun y => y ∉ L), W y = -6 := fun y hy =>
      hWd y (Finset.mem_filter.1 hy).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have e7 : ∑ y ∈ Finset.univ.filter (fun y => y ∈ L), W y =
      (Rs.map fun r => (r.map W).sum).sum := by
    have h1 : (Finset.univ.filter fun y => y ∈ L) = L.toFinset := by
      ext y
      rw [Finset.mem_filter, List.mem_toFinset]
      exact and_iff_right (Finset.mem_univ y)
    rw [h1, List.sum_toFinset W hLn, hL, lsum_flatten, List.map_cons, List.sum_cons,
      lsum_zero W _ hWO, zero_add]
  rw [e6, e7] at e5
  omega

/-- The dart that is joined to the letter `z` of the outer vertex. -/
theorem alpha_zero_lab : lab (α z₀) = (z, false) := by
  rw [K.pic.lab_inv, K.lab_zero]
  rfl

/-- There is a cell `p`, and its letter `z` is joined to the letter `z` of the outer vertex. -/
theorem exists_special (H : Small bd p z e w) :
    ∃ r ∈ Rs, α z₀ ∈ r ∧ r.map lab = cellWord (cellR bd) (p, false) := by
  have h0 := K.alpha_zero_lab
  rcases live_cases (K.pic.alpha_live (outer_live List.mem_cons_self)) with h | ⟨r, hr, h⟩
  · exact absurd (K.eq_zero_of_letter H h (congrArg Prod.fst h0)) (K.pic.alpha_ne z₀)
  · obtain ⟨c, s, hc⟩ := K.cell r hr
    have h1 := row_lab hc h
    rw [h0] at h1
    have hcp : c = p := by
      by_contra hcp
      exact H.notMem c hcp h1.1
    have hs : false = s := h1.2
    rw [hcp, ← hs] at hc
    exact ⟨r, hr, h, hc⟩

/-- There is only one cell `p`. -/
theorem special_unique (H : Small bd p z e w) {r : List D} (hr : r ∈ Rs) {s : Bool}
    (hc : r.map lab = cellWord (cellR bd) (p, s)) : α z₀ ∈ r := by
  have h1 : (z, s) ∈ r.map lab := by
    rw [hc]
    refine mem_cell.2 ⟨?_, rfl⟩
    rw [H.special]
    exact List.mem_cons_self
  obtain ⟨y, hy, hyz⟩ := List.mem_map.1 h1
  have h2 : (lab (α y)).1 = z := by
    rw [K.pic.lab_inv, hyz]
    rfl
  rcases live_cases (K.pic.alpha_live (row_live hr hy)) with h | ⟨r', hr', h⟩
  · rw [← K.eq_zero_of_letter H h h2, K.pic.inv]
    exact hy
  · exfalso
    obtain ⟨c', s', hc'⟩ := K.cell r' hr'
    have h3 := (row_lab hc' h).1
    rw [h2] at h3
    have hcp : c' = p := by
      by_contra hcp
      exact H.notMem c' hcp h3
    rw [hcp] at hc'
    exact K.nodip r hr r' hr' y hy h p s s' hc hc'

/-- The cell `p` has at least the weight `6`. -/
theorem special_weight (H : Small bd p z e w) {r : List D} (hr : r ∈ Rs)
    (hc : r.map lab = cellWord (cellR bd) (p, false)) (hz : α z₀ ∈ r) :
    6 ≤ (r.map (wt σ α (z₀ :: O) ((z₀ :: O) :: Rs).flatten)).sum := by
  have hc' : r.map lab = [(e, false), (z, false)] := by
    rw [hc, cellWord_false, H.special]
    rfl
  obtain ⟨b, r', hrb, hb, hr'⟩ := List.map_eq_cons_iff.1 hc'
  obtain ⟨a, r'', hra, ha, hr''⟩ := List.map_eq_cons_iff.1 hr'
  have hr0 : r'' = [] := List.map_eq_nil_iff.1 hr''
  rw [hr0] at hra
  rw [hra] at hrb
  subst hrb
  have hze : z ≠ e := by
    have h1 := H.nodup p
    rw [H.special] at h1
    exact fun h2 => (List.nodup_cons.1 h1).1 (List.mem_singleton.2 h2)
  have haz : α z₀ = a := by
    rcases List.mem_cons.1 hz with h | h
    · exfalso
      have h1 := K.alpha_zero_lab
      rw [h, hb] at h1
      exact hze (Prod.ext_iff.1 h1).1.symm
    · exact List.mem_singleton.1 h
  have hza : α a = z₀ := by rw [← haz, K.pic.inv]
  have hzO : z₀ ∈ z₀ :: O := List.mem_cons_self
  obtain ⟨-, h1, h2⟩ := (K.row_cyc hr).head
  have hσb : σ b = a := h1.symm
  have hσa : σ a = b := by
    rw [← hσb]
    exact h2
  have hbr : b ∈ [b, a] := List.mem_cons_self
  have har : a ∈ [b, a] := List.mem_cons_of_mem _ List.mem_cons_self
  have hbO := K.row_notMem hr hbr
  have haO := K.row_notMem hr har
  have hbL : b ∈ ((z₀ :: O) :: Rs).flatten := row_live hr hbr
  have haL : a ∈ ((z₀ :: O) :: Rs).flatten := row_live hr har
  have hp2 : 2 ≤ (bd p).length := by simp [H.special]
  have hb1 : α (σ b) ∈ z₀ :: O := by
    rw [hσb, hza]
    exact hzO
  have ha1 : α a ∈ z₀ :: O := by
    rw [hza]
    exact hzO
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  by_cases hg : α b ∈ z₀ :: O
  · have ha2 : α (σ a) ∈ z₀ :: O := by
      rw [hσa]
      exact hg
    by_cases b1 : α (σ (α (σ b))) = b
    · by_cases b2 : α (σ (α (σ a))) = a
      · exfalso
        have h3 := (K.bigon H hr hc hp2 hbr b1).1
        have h4 := (K.bigon H hr hc hp2 har b2).1
        rw [hσb, hza] at h3
        rw [hσa, hza] at h4
        have h6 := K.outer_cyc.head
        have h7 : (z₀ :: O).Nodup :=
          (List.nodup_flatten.1 K.pic.nodup).1 _ List.mem_cons_self
        cases O with
        | nil =>
          obtain ⟨-, h8⟩ := h6
          have h9 : σ z₀ = z₀ := h8
          rw [h3] at h9
          have h10 : b = a := α.injective (h9.trans hza.symm)
          exact (List.nodup_cons.1 (K.row_nodup hr)).1 (List.mem_singleton.2 h10)
        | cons x O =>
          cases O with
          | nil =>
            obtain ⟨-, h8, -⟩ := h6
            refine H.w_ne_e ?_
            rw [← K.lab_rest, h8, h3]
            change [lab (α b)] = [(e, true)]
            rw [K.pic.lab_inv, hb]
            rfl
          | cons x' O =>
            obtain ⟨-, h8, h9, -⟩ := h6
            have h10 : x' = z₀ := by
              rw [h9, h3, h4]
            refine (List.nodup_cons.1 h7).1 ?_
            rw [h10]
            exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [wt_bigon hbO hbL b1, wt_two haO haL b2 ha1 ha2]
        norm_num
    · by_cases b2 : α (σ (α (σ a))) = a
      · rw [wt_bigon haO haL b2, wt_two hbO hbL b1 hg hb1]
        norm_num
      · rw [wt_two haO haL b2 ha1 ha2, wt_two hbO hbL b1 hg hb1]
        norm_num
  · have b1 : α (σ (α (σ b))) ≠ b := fun h => hg (K.bigon H hr hc hp2 hbr h).2.1
    have b2 : α (σ (α (σ a))) ≠ a := fun h => hg (by
      have h3 := (K.bigon H hr hc hp2 har h).2.2
      rwa [hσa] at h3)
    have ha2 : α (σ a) ∉ z₀ :: O := by
      rw [hσa]
      exact hg
    rw [wt_right hbO hbL b1 hg hb1, wt_left haO haL b2 ha1 ha2]
    norm_num

/-- Some cell other than `p` has a small weight. -/
theorem exists_light (H : Small bd p z e w) : ∃ r ∈ Rs, ∃ c s, c ≠ p ∧
    r.map lab = cellWord (cellR bd) (c, s) ∧
      (r.map (wt σ α (z₀ :: O) ((z₀ :: O) :: Rs).flatten)).sum ≤ 11 := by
  by_contra hcon
  have hsum := K.rows_sum H
  obtain ⟨W, hW⟩ : ∃ W : D → ℤ, W = wt σ α (z₀ :: O) ((z₀ :: O) :: Rs).flatten := ⟨_, rfl⟩
  rw [← hW] at hsum hcon
  obtain ⟨r₀, hr₀, hz, hc₀⟩ := K.exists_special H
  have h6 := K.special_weight H hr₀ hc₀ hz
  rw [← hW] at h6
  have h12 : ∀ r ∈ Rs, α z₀ ∉ r → 12 ≤ (r.map W).sum := by
    intro r hr hzr
    obtain ⟨c, s, hc⟩ := K.cell r hr
    have hcp : c ≠ p := by
      intro h
      rw [h] at hc
      exact hzr (K.special_unique H hr hc)
    by_contra hlt
    exact hcon ⟨r, hr, c, s, hcp, hc, by omega⟩
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hr₀
  obtain ⟨U, V, hUV⟩ := List.append_of_mem hz
  have hN := K.pic.nodup
  rw [hXY, hUV] at hN
  have hN1 := notMem_of_nodup_append_cons' (a := α z₀) (l₁ := (z₀ :: O) ++ (X.flatten ++ U))
    (l₂ := V ++ Y.flatten) (by
      simpa only [List.flatten_cons, List.flatten_append, List.append_assoc, List.cons_append]
        using hN)
  have hX : ∀ r ∈ X, 12 ≤ (r.map W).sum := fun r hr =>
    h12 r (by rw [hXY]; exact List.mem_append_left _ hr) fun h =>
      hN1.1 (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatten_of_mem hr h)))
  have hY : ∀ r ∈ Y, 12 ≤ (r.map W).sum := fun r hr =>
    h12 r (by rw [hXY]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)) fun h =>
      hN1.2 (List.mem_append_right _ (List.mem_flatten_of_mem hr h))
  have s1 := twelve_length_le_lsum (fun r : List D => (r.map W).sum) X hX
  have s2 := twelve_length_le_lsum (fun r : List D => (r.map W).sum) Y hY
  rw [hXY, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.length_append,
    List.length_cons] at hsum
  push_cast at hsum
  omega

/-- In a cell of small weight almost all edges lead to the outer vertex, one after the other. -/
theorem exists_piece (H : Small bd p z e w) {r : List D} (hr : r ∈ Rs) {c : C} {s : Bool}
    (hcp : c ≠ p) (hc : r.map lab = cellWord (cellR bd) (c, s))
    (h11 : (r.map (wt σ α (z₀ :: O) ((z₀ :: O) :: Rs).flatten)).sum ≤ 11) :
    ∃ J v : List (A × Bool), J <:+: w ∧ v.length ≤ 3 ∧
      (FreeGroup.invRev J ++ v).IsRotated (cellWord (cellR bd) (c, s)) := by
  have h7 := H.seven c hcp
  have hlen : r.length = (bd c).length := by
    have h1 := congrArg List.length hc
    rwa [List.length_map, length_cell] at h1
  have hcyc := K.row_cyc hr
  have hbig : ∀ y ∈ r, α (σ (α (σ y))) = y →
      σ (α (σ y)) = α y ∧ α y ∈ z₀ :: O ∧ α (σ y) ∈ z₀ :: O := fun y hy h =>
    K.bigon H hr hc (by omega) hy h
  have hzr : α z₀ ∉ r := fun h => by
    have h1 := (row_lab hc h).1
    rw [K.alpha_zero_lab] at h1
    exact H.notMem c hcp h1
  obtain ⟨n, hn1, hn0⟩ := exists_indicator fun y : D => α (σ (α (σ y))) ≠ y
  obtain ⟨f, hf1, hf0⟩ := exists_indicator fun y : D =>
    α (σ (α (σ y))) ≠ y ∧ α (σ y) ∈ z₀ :: O
  obtain ⟨l, hl1, hl0⟩ := exists_indicator fun y : D => α (σ (α (σ y))) ≠ y ∧ α y ∈ z₀ :: O
  obtain ⟨b, hb1, hb0⟩ := exists_indicator fun y : D =>
    α (σ (α (σ y))) ≠ y ∧ α y ∈ z₀ :: O ∧ α (σ y) ∈ z₀ :: O
  obtain ⟨g, hg1, hg0⟩ := exists_indicator fun y : D => α y ∈ z₀ :: O
  have hpt := row_sums n f l b g (fun y => g (σ y))
    (wt σ α (z₀ :: O) ((z₀ :: O) :: Rs).flatten) r (by
      intro y hy
      have hO := K.row_notMem hr hy
      have hL : y ∈ ((z₀ :: O) :: Rs).flatten := row_live hr hy
      by_cases h1 : α (σ (α (σ y))) = y
      · obtain ⟨-, h2, h3⟩ := hbig y hy h1
        rw [wt_bigon hO hL h1, hn0 y fun h => h h1, hf0 y fun h => h.1 h1, hl0 y fun h => h.1 h1,
          hb0 y fun h => h.1 h1, hg1 y h2, hg1 (σ y) h3]
        norm_num
      · by_cases h2 : α y ∈ z₀ :: O <;> by_cases h3 : α (σ y) ∈ z₀ :: O
        · rw [wt_two hO hL h1 h2 h3, hn1 y h1, hf1 y ⟨h1, h3⟩, hl1 y ⟨h1, h2⟩,
            hb1 y ⟨h1, h2, h3⟩, hg1 y h2, hg1 (σ y) h3]
          norm_num
        · rw [wt_left hO hL h1 h2 h3, hn1 y h1, hf0 y fun h => h3 h.2, hl1 y ⟨h1, h2⟩,
            hb0 y fun h => h3 h.2.2, hg1 y h2, hg0 (σ y) h3]
          norm_num
        · rw [wt_right hO hL h1 h2 h3, hn1 y h1, hf1 y ⟨h1, h3⟩, hl0 y fun h => h2 h.2,
            hb0 y fun h => h2 h.2.1, hg0 y h2, hg1 (σ y) h3]
          norm_num
        · rw [wt_none hO hL h1 h2 h3, hn1 y h1, hf0 y fun h => h3 h.2, hl0 y fun h => h2 h.2,
            hb0 y fun h => h2 h.2.1, hg0 y h2, hg0 (σ y) h3]
          norm_num)
  have hshift : (r.map fun y => g (σ y)).sum = (r.map g).sum := by
    have h1 := (hcyc.map_perm.map g).sum_eq
    rw [List.map_map] at h1
    exact h1
  have hnn : ∀ y, 0 ≤ n y := fun y => by
    by_cases h : α (σ (α (σ y))) = y
    · exact (hn0 y fun h1 => h1 h).ge
    · exact zero_le_one.trans (hn1 y h).ge
  have hfn : ∀ y, 0 ≤ f y := fun y => by
    by_cases h : α (σ (α (σ y))) ≠ y ∧ α (σ y) ∈ z₀ :: O
    · exact zero_le_one.trans (hf1 y h).ge
    · exact (hf0 y h).ge
  have hbn : ∀ y, 0 ≤ b y := fun y => by
    by_cases h : α (σ (α (σ y))) ≠ y ∧ α y ∈ z₀ :: O ∧ α (σ y) ∈ z₀ :: O
    · exact zero_le_one.trans (hb1 y h).ge
    · exact (hb0 y h).ge
  obtain ⟨p1, p2, p3⟩ := hpt
  rw [hshift] at p3
  have q1 := lsum_nonneg n r fun y _ => hnn y
  have q2 := lsum_nonneg f r fun y _ => hfn y
  have q3 := lsum_nonneg b r fun y _ => hbn y
  -- there is a corner where a chain of edges to the outer vertex starts
  obtain ⟨t, ht, htn, hto⟩ : ∃ t ∈ r, α (σ (α (σ t))) ≠ t ∧ α (σ t) ∈ z₀ :: O := by
    by_contra hno
    have hno' : ∀ y ∈ r, α (σ y) ∈ z₀ :: O → α (σ (α (σ y))) = y := fun y hy h => by
      by_contra h1
      exact hno ⟨y, hy, h1, h⟩
    by_cases hgood : ∃ y ∈ r, α y ∈ z₀ :: O
    · obtain ⟨y₀, hy₀, hy₀O⟩ := hgood
      have hall : ∀ y ∈ r, α y ∈ z₀ :: O := by
        intro y hy
        by_contra hyO
        have h1 : y₀ ∈ r ∧ α y₀ ∉ z₀ :: O :=
          of_sameCycle σ (fun x => x ∈ r ∧ α x ∉ z₀ :: O)
            (fun x hx => ⟨hcyc.apply_mem hx.1, fun h =>
              hx.2 (hbig x hx.1 (hno' x hx.1 h)).2.1⟩)
            (hcyc.sameCycle hy hy₀) ⟨hy, hyO⟩
        exact h1.2 hy₀O
      refine hzr (of_sameCycle σ (fun x => α x ∈ r) (fun x hx => ?_)
        (K.outer_cyc.sameCycle hy₀O List.mem_cons_self) ?_)
      · obtain ⟨a, ha⟩ := σ.surjective (α x)
        have har : a ∈ r := by
          have hx' : α x ∈ r := hx
          rw [← ha] at hx'
          exact hcyc.apply_mem_iff.1 hx'
        have h1 := (hbig a har (hno' a har (hall _ (hcyc.apply_mem har)))).1
        rw [ha, K.pic.inv] at h1
        change α (σ x) ∈ r
        rw [h1, K.pic.inv]
        exact har
      · rw [K.pic.inv]
        exact hy₀
    · have h1 := length_le_lsum n r fun y hy =>
        (hn1 y fun h => hgood ⟨y, hy, (hbig y hy h).2.1⟩).ge
      omega
  obtain ⟨m, hm, hmr⟩ := hcyc.exists_concat ht
  have hmem : ∀ y, y ∈ m ++ [t] ↔ y ∈ r := fun y => hmr.mem_iff
  obtain ⟨x, hx⟩ : ∃ x, Run σ x (m ++ [t]) x := by
    rcases hm with h | h
    · exact absurd h (by simp)
    · exact h
  have hσt : σ t = x := ((run_concat _ _ _ _).1 hx).2
  have hfs := (hmr.perm.map f).sum_eq
  rw [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hf1 t ⟨htn, hto⟩] at hfs
  have q4 := lsum_nonneg f m fun y _ => hfn y
  have hstart : ∀ a ∈ m, α (σ (α (σ a))) ≠ a → α (σ (α (σ (σ a)))) ≠ σ a := by
    intro a ha h1 h2
    have har : a ∈ r := (hmem a).1 (List.mem_append_left _ ha)
    have h3 := (hbig (σ a) (hcyc.apply_mem har) h2).2.1
    have h4 := le_lsum f (l := m) (fun y _ => hfn y) ha
    rw [hf1 a ⟨h1, h3⟩] at h4
    omega
  obtain ⟨L₁, q, L₂, hL, hL₁, hL₂⟩ :=
    exists_linked (fun y => α (σ (α (σ y))) = y) m t x x hx hstart htn
  rw [hL] at hx hmr hmem
  have hns := (hmr.perm.map n).sum_eq
  rw [List.map_append, List.sum_append] at hns
  have k1 := lsum_nonneg n L₁ fun y _ => hnn y
  have k2 := length_le_lsum n (q :: L₂) fun y hy => (hn1 y (hL₂ y hy)).ge
  rw [List.length_cons] at k2
  push_cast at k2
  have hqO : α q ∈ z₀ :: O := by
    rcases List.eq_nil_or_concat' L₁ with h | ⟨L, a, h⟩
    · rw [h, List.nil_append] at hx
      rw [(run_cons.1 hx).1, ← hσt]
      exact hto
    · rw [h] at hx hL₁ hmem
      obtain ⟨y, h1, h2⟩ := (run_append _ _ _ _).1 hx
      rw [run_concat] at h1
      rw [(run_cons.1 h2).1, ← h1.2]
      have ha : a ∈ L ++ [a] := List.mem_append_right _ List.mem_cons_self
      exact (hbig a ((hmem a).1 (List.mem_append_left _ ha)) (hL₁ a ha)).2.2
  have hsplit : L₁ ++ q :: L₂ = (L₁ ++ [q]) ++ L₂ := by simp
  have hsub : ∀ y ∈ L₁ ++ [q], y ∈ r := fun y hy =>
    (hmem y).1 (by rw [hsplit]; exact List.mem_append_left _ hy)
  rw [hsplit] at hx hmr
  obtain ⟨y', hy', -⟩ := (run_append _ _ _ _).1 hx
  have hback := run_back α L₁ q x y' hy' fun a ha =>
    (hbig a (hsub a (List.mem_append_left _ ha)) (hL₁ a ha)).1
  obtain ⟨P, hP⟩ : ∃ P, P = (L₁ ++ [q]).reverse.map α := ⟨_, rfl⟩
  rw [← hP] at hback
  have hzP : z₀ ∉ P := by
    intro h
    rw [hP] at h
    obtain ⟨y, hy, hyz⟩ := List.mem_map.1 h
    refine hzr ?_
    rw [← hyz, K.pic.inv]
    exact hsub y (List.mem_reverse.1 hy)
  have hqO' : α q ∈ O := by
    rcases List.mem_cons.1 hqO with h | h
    · refine absurd ?_ hzr
      rw [← h, K.pic.inv]
      exact hsub q (List.mem_append_right _ List.mem_cons_self)
    · exact h
  obtain ⟨U, V, hUV⟩ := List.append_of_mem hqO'
  have h3 := (run_cons.1 K.outer_cyc.head).2
  rw [hUV] at h3
  obtain ⟨x', -, h4⟩ := (run_append _ _ _ _).1 h3
  rw [← (run_cons.1 h4).1] at h4
  obtain ⟨T, hT⟩ := run_prefix P (α q :: V) (α q) _ z₀ hback h4 hzP
  have hinf : P <:+: O := ⟨U, T, by rw [List.append_assoc, hT, hUV]⟩
  have hJ : P.map lab = FreeGroup.invRev ((L₁ ++ [q]).map lab) := by
    rw [hP, invRev_eq, List.map_map, List.map_map, ← List.map_reverse]
    exact List.map_congr_left fun y _ => K.pic.lab_inv y
  refine ⟨P.map lab, L₂.map lab, ?_, ?_, ?_⟩
  · rw [← K.lab_rest]
    exact hinf.map lab
  · rw [List.length_map]
    omega
  · rw [hJ, FreeGroup.invRev_invRev, ← List.map_append, ← hc]
    exact hmr.map lab

end Diagram

/-- **A Greendlinger lemma.**  See the head of the file. -/
theorem greendlinger {A : Type u} {C : Type v} {bd : C → List A} {p : C} {z e : A}
    {w : List (A × Bool)} (H : Small bd p z e w)
    (ho : FreeGroup.mk ((z, true) :: w) ∈
      Subgroup.normalClosure (Set.range fun c => FreeGroup.mk (cellR bd c))) :
    ∃ c, c ≠ p ∧ ∃ (s : Bool) (J v : List (A × Bool)), J <:+: w ∧ v.length ≤ 3 ∧
      (FreeGroup.invRev J ++ v).IsRotated (cellWord (cellR bd) (c, s)) := by
  obtain ⟨D, _, lab, σ, α, z₀, O, Rs, K⟩ := exists_diagram H ho
  obtain ⟨r, hr, c, s, hcp, hc, h11⟩ := K.exists_light H
  obtain ⟨J, v, h⟩ := K.exists_piece H hr hcp hc h11
  exact ⟨c, hcp, s, J, v, h⟩

end TreeableNotStronglyTreeable.FixedPrice
