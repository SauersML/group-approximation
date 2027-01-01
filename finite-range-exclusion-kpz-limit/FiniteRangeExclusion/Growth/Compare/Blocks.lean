/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Statement

/-!
# The block around a window: inside and outside do not see each other

* `block_eq_iff`: whether the block of the rings `l` is `B` can be read off separately from the
  rings that act inside `B` and from the others.
* `run_eq`: the rings inside the block may all be moved in front of the others.
* `agree_run_outer`: the state outside the block depends only on the start outside the block and on
  the rings outside.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Compare

section Block

variable {V I : Type*} [Fintype V] {adj : V → V → Prop} {supp : I → Finset V}
  {W B : Finset V} {l k : List I}

theorem mem_block {y : V} : y ∈ block adj supp W l ↔
    ∃ x ∈ W, Relation.ReflTransGen (fun a b ↦ adj a b ∧ Touched supp l b) x y := by
  simp [block]

theorem subset_block : W ⊆ block adj supp W l :=
  fun x hx ↦ mem_block.2 ⟨x, hx, .refl⟩

theorem block_step {x y : V} (hx : x ∈ block adj supp W l) (h : adj x y) (hy : Touched supp l y) :
    y ∈ block adj supp W l := by
  obtain ⟨z, hz, hzx⟩ := mem_block.1 hx
  exact mem_block.2 ⟨z, hz, hzx.tail ⟨h, hy⟩⟩

theorem block_subset {S : Finset V} (hW : W ⊆ S)
    (hS : ∀ x ∈ S, ∀ y, adj x y → Touched supp l y → y ∈ S) : block adj supp W l ⊆ S := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_block.1 hy
  clear hy
  induction hxy with
  | refl => exact hW hx
  | tail _ h ih => exact hS _ ih _ h.1 h.2

theorem block_mono (h : ∀ y, Touched supp k y → Touched supp l y) :
    block adj supp W k ⊆ block adj supp W l :=
  block_subset subset_block fun _ hx _ hxy hy ↦ block_step hx hxy (h _ hy)

/-- A site of the block outside the window is touched. -/
theorem touched_of_mem_block {y : V} (hy : y ∈ block adj supp W l) (hW : y ∉ W) :
    Touched supp l y := by
  obtain ⟨x, hx, hxy⟩ := mem_block.1 hy
  rcases Relation.ReflTransGen.cases_tail hxy with h | ⟨z, _, h⟩
  · subst h
    exact absurd hx hW
  · exact h.2

/-- Rings inside the window, put in front, do not change the block. -/
theorem block_append (h : ∀ i ∈ k, supp i ⊆ W) :
    block adj supp W (k ++ l) = block adj supp W l := by
  refine Finset.Subset.antisymm (block_subset subset_block fun x hx y hxy hy ↦ ?_)
    (block_mono fun y hy ↦ ?_)
  · obtain ⟨i, hi, hiy⟩ := hy
    rcases List.mem_append.1 hi with hi | hi
    · exact subset_block (h i hi hiy)
    · exact block_step hx hxy ⟨i, hi, hiy⟩
  · obtain ⟨i, hi, hiy⟩ := hy
    exact ⟨i, List.mem_append.2 (Or.inr hi), hiy⟩

variable [DecidableEq V]

/-- A clock that rings acts inside the block, or it touches neither the block nor a neighbour. -/
theorem inside_or_outer (hconn : ∀ i (S : Finset V), (∃ x ∈ supp i, x ∈ S) →
    (∀ x ∈ supp i, x ∈ S → ∀ y ∈ supp i, adj x y → y ∈ S) → supp i ⊆ S) {i : I} (hi : i ∈ l) :
    supp i ⊆ block adj supp W l ∨ Outer adj supp (block adj supp W l) i := by
  by_cases h : ∃ x ∈ supp i, x ∈ block adj supp W l
  · exact Or.inl (hconn i _ h fun x _ hxB y hy hxy ↦ block_step hxB hxy ⟨i, hi, hy⟩)
  · refine Or.inr fun y hy ↦ ⟨fun hyB ↦ h ⟨y, hy, hyB⟩, fun x hx hxy ↦ ?_⟩
    exact h ⟨y, hy, block_step hx hxy ⟨i, hi, hy⟩⟩

/-- The block is `B` if and only if the rings inside `B` have the block `B` and the other rings
touch neither `B` nor a neighbour of `B`. -/
theorem block_eq_iff (hconn : ∀ i (S : Finset V), (∃ x ∈ supp i, x ∈ S) →
    (∀ x ∈ supp i, x ∈ S → ∀ y ∈ supp i, adj x y → y ∈ S) → supp i ⊆ S) :
    block adj supp W l = B ↔ block adj supp W (l.filter fun i ↦ supp i ⊆ B) = B ∧
      ∀ i ∈ l.filter (fun i ↦ ¬ supp i ⊆ B), Outer adj supp B i := by
  have hsub : ∀ y, Touched supp (l.filter fun i ↦ supp i ⊆ B) y → Touched supp l y := by
    rintro y ⟨i, hi, hy⟩
    exact ⟨i, (List.mem_filter.1 hi).1, hy⟩
  constructor
  · intro h
    have hd : ∀ i ∈ l, supp i ⊆ B ∨ Outer adj supp B i := by
      intro i hi
      have h1 := inside_or_outer (W := W) hconn hi
      rwa [h] at h1
    have hWB : W ⊆ B := by
      rw [← h]
      exact subset_block
    refine ⟨Finset.Subset.antisymm ((block_mono hsub).trans h.subset) ?_, ?_⟩
    · have h1 : block adj supp W l ⊆ B ∩ block adj supp W (l.filter fun i ↦ supp i ⊆ B) := by
        refine block_subset (Finset.subset_inter hWB subset_block) ?_
        intro x hx y hxy hy
        obtain ⟨hxB, hx'⟩ := Finset.mem_inter.1 hx
        have hyB : y ∈ B := by
          rw [← h] at hxB ⊢
          exact block_step hxB hxy hy
        obtain ⟨i, hi, hiy⟩ := hy
        rcases hd i hi with h2 | h2
        · refine Finset.mem_inter.2 ⟨hyB, block_step hx' hxy ⟨i, ?_, hiy⟩⟩
          exact List.mem_filter.2 ⟨hi, by simpa using h2⟩
        · exact absurd hyB (h2 y hiy).1
      rw [h] at h1
      exact h1.trans Finset.inter_subset_right
    · intro i hi
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
      exact (hd i h1).resolve_left (by simpa using h2)
  · rintro ⟨h, ho⟩
    have hWB : W ⊆ B := by
      rw [← h]
      exact subset_block
    refine Finset.Subset.antisymm (block_subset hWB ?_) (h.superset.trans (block_mono hsub))
    rintro x hx y hxy ⟨i, hi, hiy⟩
    by_cases h1 : supp i ⊆ B
    · exact h1 hiy
    · exact absurd hxy ((ho i (List.mem_filter.2 ⟨hi, by simpa using h1⟩) y hiy).2 x hx)

end Block

/-! ### Inside and outside commute -/

section Run

variable {V Ω I : Type*} [DecidableEq V] [Fintype I] {adj : V → V → Prop} {ht : Ω → V → ℤ}
  {R : Rings Ω I} {supp : I → Finset V} {B : Finset V}

omit [DecidableEq V] [Fintype I] in
theorem run_append (h : Ω) (l k : List I) : R.run h (l ++ k) = R.run (R.run h l) k := by
  simp [Rings.run, List.foldl_append]

omit [DecidableEq V] [Fintype I] in
theorem run_cons (h : Ω) (i : I) (l : List I) : R.run h (i :: l) = R.run (R.move i h) l :=
  rfl

omit [Fintype I] in
/-- A move inside `B` and a move outside `B` commute. -/
theorem move_comm (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) {i j : I} (hi : supp i ⊆ B)
    (hj : Outer adj supp B j) (h : Ω) : R.move j (R.move i h) = R.move i (R.move j h) := by
  refine hh.inj (funext fun y ↦ ?_)
  by_cases hyi : y ∈ supp i
  · have hyj : y ∉ supp j := fun hy ↦ (hj y hy).1 (hi hyi)
    rw [hR.off j _ y hyj]
    refine hR.loc i h (R.move j h) (fun z hz ↦ ?_) y hyi
    refine (hR.off j h z fun hzj ↦ ?_).symm
    rcases hz with hz | ⟨x, hx, hxz⟩
    · exact (hj z hzj).1 (hi hz)
    · exact (hj z hzj).2 x (hi hx) hxz
  · rw [hR.off i _ y hyi]
    by_cases hyj : y ∈ supp j
    · refine hR.loc j (R.move i h) h (fun z hz ↦ ?_) y hyj
      refine hR.off i h z fun hzi ↦ ?_
      rcases hz with hz | ⟨x, hx, hxz⟩
      · exact (hj z hz).1 (hi hzi)
      · exact (hj x hx).2 z (hi hzi) (hh.symm _ _ hxz)
    · rw [hR.off j _ y hyj, hR.off j _ y hyj, hR.off i _ y hyi]

omit [Fintype I] in
theorem move_run_comm (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) {j : I}
    (hj : Outer adj supp B j) (u : List I) (hu : ∀ i ∈ u, supp i ⊆ B) (h : Ω) :
    R.run (R.move j h) u = R.move j (R.run h u) := by
  induction u generalizing h with
  | nil => rfl
  | cons i u ih =>
    rw [run_cons, run_cons, ← move_comm hh hR (hu i List.mem_cons_self) hj,
      ih fun a ha ↦ hu a (List.mem_cons_of_mem _ ha)]

omit [Fintype I] in
/-- The rings inside the block may be moved in front of the others. -/
theorem run_eq (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) (l : List I)
    (hl : ∀ i ∈ l.filter (fun i ↦ ¬ supp i ⊆ B), Outer adj supp B i) (h : Ω) :
    R.run h l = R.run h ((l.filter fun i ↦ supp i ⊆ B) ++ l.filter fun i ↦ ¬ supp i ⊆ B) := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : supp i ⊆ B
    · have e1 : ((i :: l).filter fun i ↦ supp i ⊆ B) = i :: l.filter fun i ↦ supp i ⊆ B :=
        List.filter_cons_of_pos (by simpa using hi)
      have e2 : ((i :: l).filter fun i ↦ ¬ supp i ⊆ B) = l.filter fun i ↦ ¬ supp i ⊆ B :=
        List.filter_cons_of_neg (by simpa using hi)
      rw [e2] at hl
      rw [e1, e2, List.cons_append, run_cons, run_cons]
      exact ih hl _
    · have e1 : ((i :: l).filter fun i ↦ supp i ⊆ B) = l.filter fun i ↦ supp i ⊆ B :=
        List.filter_cons_of_neg (by simpa using hi)
      have e2 : ((i :: l).filter fun i ↦ ¬ supp i ⊆ B) = i :: l.filter fun i ↦ ¬ supp i ⊆ B :=
        List.filter_cons_of_pos (by simpa using hi)
      rw [e2] at hl
      rw [e1, e2, run_cons, ih fun a ha ↦ hl a (List.mem_cons_of_mem _ ha)]
      rw [run_append, run_append, run_cons,
        move_run_comm hh hR (hl i List.mem_cons_self) (l.filter fun i ↦ supp i ⊆ B) fun a ha ↦ by
          simpa using (List.mem_filter.1 ha).2]

omit [DecidableEq V] [Fintype I] in
/-- Rings inside `B` leave the heights outside `B` alone. -/
theorem agree_run_inside (hR : IsLocal adj ht R supp) (u : List I) (hu : ∀ i ∈ u, supp i ⊆ B)
    (h : Ω) : AgreeOff ht B (R.run h u) h := by
  induction u generalizing h with
  | nil => exact fun _ _ ↦ rfl
  | cons i u ih =>
    intro y hy
    rw [run_cons, ih (fun a ha ↦ hu a (List.mem_cons_of_mem _ ha)) _ y hy]
    exact hR.off i h y fun hyi ↦ hy (hu i List.mem_cons_self hyi)

omit [Fintype I] in
/-- For rings outside `B`, the state outside `B` depends only on the start outside `B`. -/
theorem agree_run_outer (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) (v : List I)
    (hv : ∀ i ∈ v, Outer adj supp B i) {h g : Ω} (hg : AgreeOff ht B h g) :
    AgreeOff ht B (R.run h v) (R.run g v) := by
  induction v generalizing h g with
  | nil => exact hg
  | cons i v ih =>
    refine ih (fun a ha ↦ hv a (List.mem_cons_of_mem _ ha)) (h := R.move i h) (g := R.move i g) ?_
    intro y hy
    have hi := hv i List.mem_cons_self
    by_cases hyi : y ∈ supp i
    · refine hR.loc i h g (fun z hz ↦ hg z fun hzB ↦ ?_) y hyi
      rcases hz with hz | ⟨x, hx, hxz⟩
      · exact (hi z hz).1 hzB
      · exact (hi x hx).2 z hzB (hh.symm _ _ hxz)
    · rw [hR.off i h y hyi, hR.off i g y hyi, hg y hy]

omit [DecidableEq V] [Fintype I] in
/-- The rings keep the order. -/
theorem run_mono (hR : IsLocal adj ht R supp) (l : List I) {h g : Ω} (hg : ht h ≤ ht g) :
    ht (R.run h l) ≤ ht (R.run g l) := by
  induction l generalizing h g with
  | nil => exact hg
  | cons i l ih => exact ih (h := R.move i h) (g := R.move i g) (hR.mono i h g hg)

omit [DecidableEq V] [Fintype I] in
/-- The rings commute with raising everything by two. -/
theorem run_shift (hR : IsLocal adj ht R supp) (l : List I) {h g : Ω}
    (hg : ∀ y, ht g y = ht h y + 2) : ∀ y, ht (R.run g l) y = ht (R.run h l) y + 2 := by
  induction l generalizing h g with
  | nil => exact hg
  | cons i l ih => exact ih (h := R.move i h) (g := R.move i g) (hR.shift i h g hg)

omit [Fintype I] in
/-- Two states at distance at most two stay at distance at most two. -/
theorem run_le_add_two (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) (l : List I) {h g : Ω}
    (hg : ∀ y, ht g y ≤ ht h y + 2) (y : V) : ht (R.run g l) y ≤ ht (R.run h l) y + 2 := by
  obtain ⟨k, hk⟩ := hh.shift h
  rw [← run_shift hR l hk y]
  exact run_mono hR l (fun z ↦ (hg z).trans (hk z).ge) y

end Run

end FiniteRangeExclusion.Growth.Compare
