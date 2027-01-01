/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Glue
public import ColdIsingBox.Stepped.Field

/-!
# The walls of a glued field

The finite walls of a glued field are the finite walls of the first field before the junction and
those of the second one after it, and the base of the glued field is the glue of the bases.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b c : Cell 2 → Col} {r N₀ : ℕ} {g : Cell 2 → ℤ}
  {D : Finset (Finset (Cell 2))} {w : Set (Piece 2)}

/-- A time without excess has one bad piece. -/
theorem eq_of_texc (h : NearPath s σ a) {t : ℤ} (hz : texc s a t = 0) {p q : Piece 2}
    (hp : p ∈ bad a) (hq : q ∈ bad a) (tp : ptime s p = t) (tq : ptime s q = t) : p = q := by
  by_contra ne
  have := sum_le_texc h t (T := {p, q}) fun x hx ↦ by
    rcases mem_insert.1 hx with e | e
    · rw [e]
      exact ⟨hp, tp⟩
    · rw [mem_singleton.1 e]
      exact ⟨hq, tq⟩
  rw [sum_pair ne] at this
  have := one_le_pexc h hp
  have := one_le_pexc h hq
  omega

/-- The base of a configuration near a path is near a path. -/
theorem nearPath_rest (hg : Tame g) (ha : IsConfig g a) (h : NearPath s σ a) :
    NearPath s σ (rest a) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have hr := P.config_rest ha (hg a ha)
  refine ⟨hr.column, ((ha.finite.union hr.finite).union h.finite).subset fun x hx ↦ ?_⟩
  by_contra c
  rw [Set.mem_union, Set.mem_union, not_or, not_or] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  exact hx ((not_not.1 c2).trans ((not_not.1 c1).symm.trans (not_not.1 c3)))

/-- **A straight time belongs to infinite walls.** -/
theorem infinite_of_straight (hg : Tame g) (ha : IsConfig g a) (h : NearPath s σ a)
    (hw : IsWall (bad a) w) {p : Piece 2} (hp : p ∈ w) (hz : texc s a (ptime s p) = 0) :
    w.Infinite := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨x, i, hq, tq⟩ := exists_face (nearPath_rest hg ha h) (ptime s p)
  obtain ⟨w', hw', hq'⟩ := P.exists_wall hq
  obtain ⟨hw'', inf⟩ := (P.wall_rest ha (hg a ha)).1 hw'
  have e : p = .face x i := eq_of_texc h hz (P.subset hw hp) (P.subset hw'' hq') rfl tq
  rw [Decompose.eq_class hw hp, e, ← Decompose.eq_class hw'' hq']
  exact inf

/-- **A finite wall is on one side of a clear time.** -/
theorem wall_side (hg : Tame g) (ha : IsConfig g a) (h : NearPath s σ a) (room : 3 ≤ r)
    (hc : Clear r N₀ s a D j) (hw : IsWall (bad a) w) (fin : w.Finite) :
    (∀ p ∈ w, ptime s p < j - r) ∨ (∀ p ∈ w, j + r ≤ ptime s p) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have out : ∀ p ∈ w, ptime s p < j - r ∨ j + r ≤ ptime s p := by
    intro p hp
    by_contra c
    rw [not_or] at c
    exact infinite_of_straight hg ha h hw hp (hc.straight _ (by omega) (by omega)) fin
  obtain ⟨p₀, hp₀, e⟩ := hw
  have mem : p₀ ∈ w := by
    rw [e]
    exact .refl
  have step : ∀ q ∈ w, (ptime s q < j - r ↔ ptime s p₀ < j - r) := by
    intro q hq
    rw [e] at hq
    induction hq with
    | refl => exact Iff.rfl
    | @tail x y reach l ih =>
      have hx : x ∈ w := by
        rw [e]
        exact reach
      have hy : y ∈ w := by
        rw [e]
        exact reach.tail l
      obtain ⟨-, -, v, v1, v2⟩ := l
      have c1 := ptime_close (s := s) v1 v2
      have c2 := ptime_close (s := s) v2 v1
      have o1 := out x hx
      have o2 := out y hy
      omega
  rcases out p₀ mem with c | c
  · exact Or.inl fun q hq ↦ (step q hq).2 c
  · refine Or.inr fun q hq ↦ ?_
    have := step q hq
    have := out q hq
    omega

/-! ## Moving a wall between two fields which agree on one side -/

theorem cells_agree_left (e : ∀ x, tm s x ≤ j → c x = a x) {p : Piece 2}
    (hp : ptime s p < j) : ∀ x ∈ cellsOf p, c x = a x := fun x hx ↦ by
  have := tm_cellsOf (s := s) hx
  exact e x (by omega)

theorem cells_agree_right (e : ∀ x, j ≤ tm s x → c x = a x) {p : Piece 2}
    (hp : j ≤ ptime s p) : ∀ x ∈ cellsOf p, c x = a x := fun x hx ↦ by
  have := tm_cellsOf (s := s) hx
  exact e x (by omega)

theorem wall_of_agree (same : ∀ p : Piece 2, (∀ q ∈ w, ∃ v, v ∈ q.verts ∧ v ∈ p.verts) →
    True) (hw : IsWall (bad a) w) (inside : ∀ p ∈ w, p ∈ bad c)
    (around : ∀ p ∈ w, ∀ q v, v ∈ p.verts → v ∈ q.verts → q ∈ bad c → q ∈ bad a) :
    IsWall (bad c) w := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨p₀, hp₀, e⟩ := hw
  have mem : p₀ ∈ w := by
    rw [e]
    exact .refl
  refine ⟨p₀, inside p₀ mem, Set.ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩
  · rw [e] at hq
    change Relation.ReflTransGen (Linked (bad c)) p₀ q
    induction hq with
    | refl => exact .refl
    | @tail x y reach l ih =>
      have hx : x ∈ w := by
        rw [e]
        exact reach
      have hy : y ∈ w := by
        rw [e]
        exact reach.tail l
      exact ih.tail ⟨inside x hx, inside y hy, l.2.2⟩
  · change Relation.ReflTransGen (Linked (bad c)) p₀ q at hq
    induction hq with
    | refl => exact mem
    | @tail x y _ l ih =>
      obtain ⟨-, hy, v, v1, v2⟩ := l
      have hyA := around x ih y v v1 v2 hy
      rw [e] at ih ⊢
      have hx : x ∈ bad a := by
        have : x ∈ w := by
          rw [e]
          exact ih
        exact P.subset ⟨p₀, hp₀, e⟩ this
      exact Relation.ReflTransGen.tail ih ⟨hx, hyA, v, v1, v2⟩

theorem wall_left (room : 3 ≤ r) (e : ∀ x, tm s x ≤ j → c x = a x) (hw : IsWall (bad a) w)
    (side : ∀ p ∈ w, ptime s p < j - r) : IsWall (bad c) w := by
  have P : Facts 2 := facts_of_two_le le_rfl
  refine wall_of_agree (fun _ _ ↦ trivial) hw (fun p hp ↦ ?_) fun p hp q v v1 v2 hq ↦ ?_
  · have := side p hp
    exact (bad_congr (cells_agree_left e (by omega))).2 (P.subset hw hp)
  · have := side p hp
    have := ptime_close (s := s) v1 v2
    exact (bad_congr (cells_agree_left e (by omega))).1 hq

theorem wall_right (room : 3 ≤ r) (e : ∀ x, j ≤ tm s x → c x = a x) (hw : IsWall (bad a) w)
    (side : ∀ p ∈ w, j + r ≤ ptime s p) : IsWall (bad c) w := by
  have P : Facts 2 := facts_of_two_le le_rfl
  refine wall_of_agree (fun _ _ ↦ trivial) hw (fun p hp ↦ ?_) fun p hp q v v1 v2 hq ↦ ?_
  · have := side p hp
    exact (bad_congr (cells_agree_right e (by omega))).2 (P.subset hw hp)
  · have := side p hp
    have := ptime_close (s := s) v2 v1
    exact (bad_congr (cells_agree_right e (by omega))).1 hq

theorem cut_agree {p : ℤ → Prop} (side : ∀ q ∈ w, p (ptime s q))
    (e : ∀ q : Piece 2, p (ptime s q) → ∀ x ∈ cellsOf q, c x = a x) :
    cut w (diff c) = cut w (diff a) := by
  funext x i
  unfold cut
  split_ifs with m
  · have ag := e _ (side _ m)
    unfold diff
    rw [ag x (mem_insert_self _ _), ag _ (mem_insert_of_mem (mem_singleton_self _))]
  · rfl

/-- A finite wall near a cell. -/
theorem tm_of_near {x : Cell 2} (hx : x ∈ Walls.near w) :
    ∃ p ∈ w, tm s x - 3 ≤ ptime s p ∧ ptime s p ≤ tm s x + 2 := by
  obtain ⟨p, hp, h⟩ := Groups.mem_near_iff.1 hx
  exact ⟨p, hp, ptime_near h⟩

theorem single_agree (part_eq : part w c = part w a) (e : ∀ x ∈ Walls.near w, c x = a x) :
    single c w = single a w := by
  have l : level c w = level a w := by
    unfold level
    have iff : (fun t : ℤ ↦ ∀ x ∈ Walls.near w, c x = flat t + part w c x) =
        fun t : ℤ ↦ ∀ x ∈ Walls.near w, a x = flat t + part w a x := by
      funext t
      refine propext (forall₂_congr fun x hx ↦ ?_)
      rw [e x hx, part_eq]
    simp only [iff]
  unfold single
  rw [l, part_eq]

/-- What a wall before `j` contributes does not reach the times after `j - r`. -/
theorem part_zero_left (ha : IsConfig g a) (hw : IsWall (bad a) w) (fin : w.Finite)
    (side : ∀ p ∈ w, ptime s p < j - r) {x : Cell 2} (hx : j - r + 1 ≤ tm s x) :
    part w a x = 0 := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have out : ∀ y i, Piece.face y i ∉ bad a → a y = a (y + dir i) := fun y i h ↦ eq_of_notMem h
  have sup := P.part_finite hw fin out
  have dp := P.diff_part hw fin out
  have step : ∀ y, j - r + 1 ≤ tm s y → part w a y = part w a (y + dir 0) := by
    intro y hy
    have nm : Piece.face y 0 ∉ w := fun m ↦ by
      have := side _ m
      rw [ptime_zero] at this
      omega
    have := congrFun (congrFun dp y) 0
    unfold diff cut at this
    rw [if_neg nm, sub_eq_zero] at this
    exact this.symm
  have iter : ∀ n : ℕ, part w a x = part w a (x + Pi.single 0 (n : ℤ)) ∧
      tm s (x + Pi.single 0 (n : ℤ)) = tm s x + n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, Pi.single_zero, add_zero, add_zero]
      exact ⟨rfl, rfl⟩
    | succ n ih =>
      have e : x + Pi.single 0 ((n + 1 : ℕ) : ℤ) = x + Pi.single 0 (n : ℤ) + dir 0 := by
        rw [add_assoc, dir, ← Pi.single_add, Nat.cast_add, Nat.cast_one]
      rw [e, tm_add_dir_zero, ih.2]
      refine ⟨ih.1.trans (step _ (by rw [ih.2]; omega)), by push_cast; ring⟩
  have inj : Function.Injective fun n : ℕ ↦ x + Pi.single 0 (n : ℤ) := fun p q e ↦ by
    have := congrFun e 0
    simpa using this
  obtain ⟨n, hn⟩ := (sup.preimage inj.injOn).exists_notMem
  rw [(iter n).1]
  exact not_not.1 hn

/-- What a wall after `j` contributes does not reach the times before `j + r`. -/
theorem part_zero_right (ha : IsConfig g a) (hw : IsWall (bad a) w) (fin : w.Finite)
    (side : ∀ p ∈ w, j + r ≤ ptime s p) {x : Cell 2} (hx : tm s x ≤ j + r - 1) :
    part w a x = 0 := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have out : ∀ y i, Piece.face y i ∉ bad a → a y = a (y + dir i) := fun y i h ↦ eq_of_notMem h
  have sup := P.part_finite hw fin out
  have dp := P.diff_part hw fin out
  have step : ∀ y, tm s y ≤ j + r - 1 → part w a y = part w a (y + dir 1) := by
    intro y hy
    have nm : Piece.face y 1 ∉ w := fun m ↦ by
      have := side _ m
      rw [ptime_one] at this
      omega
    have := congrFun (congrFun dp y) 1
    unfold diff cut at this
    rw [if_neg nm, sub_eq_zero] at this
    exact this.symm
  have iter : ∀ n : ℕ, part w a x = part w a (x + Pi.single 1 (n : ℤ)) ∧
      tm s (x + Pi.single 1 (n : ℤ)) = tm s x - n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, Pi.single_zero, add_zero, sub_zero]
      exact ⟨rfl, rfl⟩
    | succ n ih =>
      have e : x + Pi.single 1 ((n + 1 : ℕ) : ℤ) = x + Pi.single 1 (n : ℤ) + dir 1 := by
        rw [add_assoc, dir, ← Pi.single_add, Nat.cast_add, Nat.cast_one]
      rw [e, tm_add_dir_one, ih.2]
      refine ⟨ih.1.trans (step _ (by rw [ih.2]; omega)), by push_cast; ring⟩
  have inj : Function.Injective fun n : ℕ ↦ x + Pi.single 1 (n : ℤ) := fun p q e ↦ by
    have := congrFun e 1
    simpa using this
  obtain ⟨n, hn⟩ := (sup.preimage inj.injOn).exists_notMem
  rw [(iter n).1]
  exact not_not.1 hn

/-! ## The finite walls and the base of the glued field -/

/-- A junction of two configurations with the ground state `g`. -/
structure Joint (g : Cell 2 → ℤ) (r N₀ : ℕ) (s j : ℤ) (σ τ : ℤ → ℤ) (a b : Cell 2 → Col) : Prop
    extends Junction r N₀ s j σ τ a b where
  tame : Tame g
  config_left : IsConfig g a
  config_right : IsConfig g b

/-- The finite walls of `a` before `j`. -/
noncomputable def lwalls (s j : ℤ) (a : Cell 2 → Col) : Finset (Set (Piece 2)) :=
  (finWalls a).filter fun w ↦ ∀ p ∈ w, ptime s p < j

/-- The finite walls of `a` from `j` on. -/
noncomputable def rwalls (s j : ℤ) (a : Cell 2 → Col) : Finset (Set (Piece 2)) :=
  (finWalls a).filter fun w ↦ ¬∀ p ∈ w, ptime s p < j

namespace Joint

variable (h : Joint g r N₀ s j σ τ a b)
include h

theorem config : IsConfig g (glue s j a b) := by
  constructor
  · exact h.toJunction.near.column
  · refine (h.config_left.finite.union h.config_right.finite).subset fun x hx ↦ ?_
    change glue s j a b x ≠ _ at hx
    unfold glue at hx
    split_ifs at hx
    · exact Or.inl hx
    · exact Or.inr hx

theorem mem_lwalls_data {c : Cell 2 → Col} {σ : ℤ → ℤ} (hc : IsConfig g c) (hn : NearPath s σ c)
    (cl : Clear r N₀ s c ∅ j) {w : Set (Piece 2)} (hw : w ∈ lwalls s j c) :
    IsWall (bad c) w ∧ w.Finite ∧ ∀ p ∈ w, ptime s p < j - r := by
  have P : Facts 2 := facts_of_two_le le_rfl
  rw [lwalls, mem_filter, P.mem_finWalls (h.tame c hc)] at hw
  obtain ⟨⟨hw, fin⟩, lt⟩ := hw
  refine ⟨hw, fin, (wall_side h.tame hc hn (r := r) (by have := h.room; omega) cl hw
    fin).resolve_right fun out ↦ ?_⟩
  obtain ⟨p, hp⟩ := P.nonempty hw
  have := lt p hp
  have := out p hp
  have := h.room
  omega

theorem mem_rwalls_data {c : Cell 2 → Col} {σ : ℤ → ℤ} (hc : IsConfig g c)
    (hn : NearPath s σ c) (cl : Clear r N₀ s c ∅ j) {w : Set (Piece 2)} (hw : w ∈ rwalls s j c) :
    IsWall (bad c) w ∧ w.Finite ∧ ∀ p ∈ w, j + r ≤ ptime s p := by
  have P : Facts 2 := facts_of_two_le le_rfl
  rw [rwalls, mem_filter, P.mem_finWalls (h.tame c hc)] at hw
  obtain ⟨⟨hw, fin⟩, lt⟩ := hw
  refine ⟨hw, fin, (wall_side h.tame hc hn (r := r) (by have := h.room; omega) cl hw
    fin).resolve_left fun out ↦ ?_⟩
  refine lt fun p hp ↦ ?_
  have := out p hp
  omega

theorem lwalls_glue : lwalls s j (glue s j a b) = lwalls s j a := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have room := h.room
  ext w
  constructor
  · intro hw
    obtain ⟨w1, fin, side⟩ := h.mem_lwalls_data h.config h.toJunction.near
      h.toJunction.clear_junction hw
    have := wall_left (c := a) (r := r) (by omega) (fun x hx ↦ (h.toJunction.glue_left hx).symm) w1 side
    rw [lwalls, mem_filter, P.mem_finWalls (h.tame a h.config_left)]
    exact ⟨⟨this, fin⟩, fun p hp ↦ by have := side p hp; omega⟩
  · intro hw
    obtain ⟨w1, fin, side⟩ := h.mem_lwalls_data h.config_left h.left h.clear_left hw
    have := wall_left (c := glue s j a b) (r := r) (by omega) (fun x hx ↦ h.toJunction.glue_left hx) w1 side
    rw [lwalls, mem_filter, P.mem_finWalls (h.tame _ h.config)]
    exact ⟨⟨this, fin⟩, fun p hp ↦ by have := side p hp; omega⟩

theorem rwalls_glue : rwalls s j (glue s j a b) = rwalls s j b := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have room := h.room
  have ne : ∀ w : Set (Piece 2), w.Nonempty → (∀ p ∈ w, j + r ≤ ptime s p) →
      ¬∀ p ∈ w, ptime s p < j := by
    rintro w ⟨p, hp⟩ side lt
    have := side p hp
    have := lt p hp
    omega
  ext w
  constructor
  · intro hw
    obtain ⟨w1, fin, side⟩ := h.mem_rwalls_data h.config h.toJunction.near
      h.toJunction.clear_junction hw
    have := wall_right (c := b) (r := r) (by omega) (fun x hx ↦ (h.toJunction.glue_right hx).symm) w1 side
    rw [rwalls, mem_filter, P.mem_finWalls (h.tame b h.config_right)]
    exact ⟨⟨this, fin⟩, ne w (P.nonempty w1) side⟩
  · intro hw
    obtain ⟨w1, fin, side⟩ := h.mem_rwalls_data h.config_right h.right h.clear_right hw
    have := wall_right (c := glue s j a b) (r := r) (by omega) (fun x hx ↦ h.toJunction.glue_right hx) w1
      side
    rw [rwalls, mem_filter, P.mem_finWalls (h.tame _ h.config)]
    exact ⟨⟨this, fin⟩, ne w (P.nonempty w1) side⟩

/-- A wall of `a` before `j` is a wall of the glued field in every respect. -/
theorem left_data {w : Set (Piece 2)} (hw : w ∈ lwalls s j a) :
    part w (glue s j a b) = part w a ∧ single (glue s j a b) w = single a w ∧
      ∀ x, j - r + 1 ≤ tm s x → part w a x = 0 := by
  obtain ⟨w1, fin, side⟩ := h.mem_lwalls_data h.config_left h.left h.clear_left hw
  have room := h.room
  have pe : part w (glue s j a b) = part w a := by
    unfold part
    rw [cut_agree (p := fun t ↦ t < j - r) side fun q hq ↦
      cells_agree_left (fun x hx ↦ h.toJunction.glue_left hx) (by omega)]
  refine ⟨pe, single_agree pe fun x hx ↦ ?_, fun x hx ↦
    part_zero_left h.config_left w1 fin side hx⟩
  obtain ⟨p, hp, t1, t2⟩ := tm_of_near (s := s) hx
  have := side p hp
  exact h.toJunction.glue_left (by omega)

theorem right_data {w : Set (Piece 2)} (hw : w ∈ rwalls s j b) :
    part w (glue s j a b) = part w b ∧ single (glue s j a b) w = single b w ∧
      ∀ x, tm s x ≤ j + r - 1 → part w b x = 0 := by
  obtain ⟨w1, fin, side⟩ := h.mem_rwalls_data h.config_right h.right h.clear_right hw
  have room := h.room
  have pe : part w (glue s j a b) = part w b := by
    unfold part
    rw [cut_agree (p := fun t ↦ j + r ≤ t) side fun q hq ↦
      cells_agree_right (fun x hx ↦ h.toJunction.glue_right hx) (by omega)]
  refine ⟨pe, single_agree pe fun x hx ↦ ?_, fun x hx ↦
    part_zero_right h.config_right w1 fin side hx⟩
  obtain ⟨p, hp, t1, t2⟩ := tm_of_near (s := s) hx
  have := side p hp
  exact h.toJunction.glue_right (by omega)

theorem finWalls_glue :
    finWalls (glue s j a b) = lwalls s j a ∪ rwalls s j b := by
  rw [← h.lwalls_glue, ← h.rwalls_glue]
  exact (filter_union_filter_not_eq _ _).symm

theorem family_glue : family (glue s j a b) =
    (lwalls s j a).image (single a) ∪ (rwalls s j b).image (single b) := by
  unfold family
  rw [h.finWalls_glue, image_union]
  congr 1
  · exact image_congr fun w hw ↦ (h.left_data hw).2.1
  · exact image_congr fun w hw ↦ (h.right_data hw).2.1

theorem disjoint_walls : Disjoint (lwalls s j a) (rwalls s j b) := by
  rw [← h.lwalls_glue, ← h.rwalls_glue]
  exact disjoint_filter_filter_not _ _ _

/-- **The base of the glued field is the glue of the bases.** -/
theorem rest_glue : rest (glue s j a b) = glue s j (rest a) (rest b) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have room := h.room
  funext x
  have sum : ∑ w ∈ finWalls (glue s j a b), part w (glue s j a b) x =
      ∑ w ∈ lwalls s j a, part w a x + ∑ w ∈ rwalls s j b, part w b x := by
    rw [h.finWalls_glue, sum_union h.disjoint_walls]
    congr 1
    · exact sum_congr rfl fun w hw ↦ by rw [(h.left_data hw).1]
    · exact sum_congr rfl fun w hw ↦ by rw [(h.right_data hw).1]
  have split : ∀ c : Cell 2 → Col, ∑ w ∈ finWalls c, part w c x =
      ∑ w ∈ lwalls s j c, part w c x + ∑ w ∈ rwalls s j c, part w c x := fun c ↦
    (sum_filter_add_sum_filter_not _ _ _).symm
  change glue s j a b x - ∑ w ∈ finWalls (glue s j a b), part w (glue s j a b) x = _
  rw [sum]
  by_cases hx : tm s x < j
  · have z1 : ∑ w ∈ rwalls s j b, part w b x = 0 :=
      sum_eq_zero fun w hw ↦ (h.right_data hw).2.2 x (by omega)
    have z2 : ∑ w ∈ rwalls s j a, part w a x = 0 := by
      refine sum_eq_zero fun w hw ↦ ?_
      obtain ⟨w1, fin, side⟩ := h.mem_rwalls_data h.config_left h.left h.clear_left hw
      exact part_zero_right h.config_left w1 fin side (by omega)
    have e1 : glue s j a b x = a x := if_pos hx
    have e2 : glue s j (rest a) (rest b) x = rest a x := if_pos hx
    rw [e1, e2, z1, add_zero]
    change _ = a x - ∑ w ∈ finWalls a, part w a x
    rw [split a, z2, add_zero]
  · have z1 : ∑ w ∈ lwalls s j a, part w a x = 0 :=
      sum_eq_zero fun w hw ↦ (h.left_data hw).2.2 x (by omega)
    have z2 : ∑ w ∈ lwalls s j b, part w b x = 0 := by
      refine sum_eq_zero fun w hw ↦ ?_
      obtain ⟨w1, fin, side⟩ := h.mem_lwalls_data h.config_right h.right h.clear_right hw
      exact part_zero_left h.config_right w1 fin side (by omega)
    have e1 : glue s j a b x = b x := if_neg hx
    have e2 : glue s j (rest a) (rest b) x = rest b x := if_neg hx
    rw [e1, e2, z1, zero_add]
    change _ = b x - ∑ w ∈ finWalls b, part w b x
    rw [split b, z2, zero_add]

end Joint

end ColdIsing.Stepped
