/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockData
public import ColdIsingBox.Stepped.Anchored

/-!
# The cells around a normal block

The union of the squares of side about `2 √N` around the loaded cells of a normal block is
connected up to the tails, and its number of cells is linear in the excess and the duration.  All
finite walls have a vertex in it.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ} {B : Block r N₀ s} {c₁ c₂ K R : ℤ}

/-- The neighbours of a cell. -/
noncomputable def nbC (u : Cell 2) : Finset (Cell 2) := Groups.cube u 1

theorem card_nbC (u : Cell 2) : (nbC u).card ≤ 9 := by
  unfold nbC
  rw [Groups.card_cube]
  norm_num

theorem mem_square {u x : Cell 2} {p : ℕ} :
    x ∈ Groups.cube u p ↔ ∀ i, u i - (p : ℤ) ≤ x i ∧ x i ≤ u i + p := by
  rw [Groups.mem_cube, Groups.gap_le_iff]
  exact forall_congr' fun i ↦ by omega

theorem nbC_symm (u x : Cell 2) (h : x ∈ nbC u) : u ∈ nbC x := by
  unfold nbC at h ⊢
  rw [mem_square] at h ⊢
  intro i
  have := h i
  omega

variable {U : Finset (Cell 2)}

theorem inside_symm {u x : Cell 2} (hu : u ∈ U)
    (h : Relation.ReflTransGen (Inside nbC U) u x) :
    Relation.ReflTransGen (Inside nbC U) x u ∧ x ∈ U := by
  induction h with
  | refl => exact ⟨.refl, hu⟩
  | tail _ l ih => exact ⟨.head ⟨nbC_symm _ _ l.1, ih.2⟩ ih.1, l.2⟩

/-- A square inside `U` is connected. -/
theorem inside_square {u x : Cell 2} {p : ℕ} (sub : Groups.cube u p ⊆ U)
    (hx : x ∈ Groups.cube u p) : Relation.ReflTransGen (Inside nbC U) u x := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Cell 2, ∀ k i, c k i = max (u i - k) (min (x i) (u i + k)) :=
    ⟨fun k i ↦ max (u i - k) (min (x i) (u i + k)), fun _ _ ↦ rfl⟩
  rw [mem_square] at hx
  have c0 : c 0 = u := by
    funext i
    rw [hc]
    omega
  have cp : c p = x := by
    funext i
    have := hx i
    rw [hc]
    omega
  have path : ∀ k ≤ p, Relation.ReflTransGen (Inside nbC U) u (c k) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ c0 ▸ .refl
    | succ k ih =>
      intro h
      refine (ih (by omega)).tail ⟨?_, sub ?_⟩
      · unfold nbC
        rw [mem_square]
        intro i
        rw [hc, hc]
        have := hx i
        push_cast
        omega
      · rw [mem_square]
        intro i
        rw [hc]
        have := hx i
        omega
  exact cp ▸ path p le_rfl

/-- Two squares inside `U` which meet are connected. -/
theorem inside_join {u u' : Cell 2} {p p' : ℕ} (sub : Groups.cube u p ⊆ U)
    (sub' : Groups.cube u' p' ⊆ U) (meet : ∀ i, |u i - u' i| ≤ (p : ℤ) + p') :
    Relation.ReflTransGen (Inside nbC U) u u' := by
  obtain ⟨w, hw⟩ : ∃ w : Cell 2, ∀ i, w i = max (u i - p) (u' i - p') :=
    ⟨fun i ↦ max (u i - p) (u' i - p'), fun _ ↦ rfl⟩
  have m : w ∈ Groups.cube u p := by
    rw [mem_square]
    intro i
    have := abs_le.1 (meet i)
    rw [hw]
    omega
  have m' : w ∈ Groups.cube u' p' := by
    rw [mem_square]
    intro i
    have := abs_le.1 (meet i)
    rw [hw]
    omega
  have center : u' ∈ U := sub' (by
    rw [mem_square]
    intro i
    omega)
  exact (inside_square sub m).trans (inside_symm center (inside_square sub' m')).1

/-- The radius of the square around a loaded cell. -/
noncomputable def rad (B : Block r N₀ s) (u : Cell 2) : ℕ :=
  Nat.sqrt (Groups.plaqs B.b u) + 2

/-- The window of times for the cells. -/
def halfWin (E : ℕ) : ℤ := 4 * E + 150

/-- The loaded cells next to a bad piece of the window. -/
noncomputable def loaded (B : Block r N₀ s) (E : ℕ) : Finset (Cell 2) :=
  ((winP B (-halfWin E) (B.n + halfWin E)).biUnion fun q ↦ Groups.cube (Walls.base q) 1).filter
    fun u ↦ Groups.plaqs B.b u ≠ 0 ∧ ∃ q ∈ winP B (-halfWin E) (B.n + halfWin E), u ∈ near {q}

/-- The cells around the block. -/
noncomputable def cellsU (B : Block r N₀ s) (E : ℕ) : Finset (Cell 2) :=
  (loaded B E).biUnion fun u ↦ Groups.cube u (rad B u)

theorem mem_loaded {E : ℕ} {u : Cell 2} :
    u ∈ loaded B E ↔ Groups.plaqs B.b u ≠ 0 ∧
      ∃ q ∈ winP B (-halfWin E) (B.n + halfWin E), u ∈ near {q} := by
  unfold loaded
  rw [mem_filter, mem_biUnion]
  constructor
  · exact fun h ↦ h.2
  · intro h
    obtain ⟨q, hq, hu⟩ := h.2
    refine ⟨⟨q, hq, ?_⟩, h⟩
    obtain ⟨v, ⟨p, hp, hv⟩, hx⟩ := hu
    rw [Set.mem_singleton_iff.1 hp] at hv
    rw [mem_square]
    intro i
    have a := Walls.base_le hv i
    have b : u i ≤ v i ∧ v i ≤ u i + 1 := hx i
    omega

theorem square_sub_cellsU {E : ℕ} {u : Cell 2} (h : u ∈ loaded B E) :
    Groups.cube u (rad B u) ⊆ cellsU B E := by
  unfold cellsU
  exact fun x hx ↦ mem_biUnion.2 ⟨u, h, hx⟩

theorem center_cellsU {E : ℕ} {u : Cell 2} (h : u ∈ loaded B E) : u ∈ cellsU B E :=
  square_sub_cellsU h (by
    rw [mem_square]
    intro i
    omega)

/-- The base of a piece has a vertex in common with it. -/
theorem base_near (p : Piece 2) : Walls.base p ∈ near {p} := by
  obtain ⟨v, hv⟩ : ∃ v, v ∈ p.verts := by
    cases p with
    | cell x => exact ⟨x, fun j ↦ ⟨le_rfl, by omega⟩⟩
    | face x i =>
      refine ⟨x + dir i, by simp [dir], fun j ↦ ?_⟩
      simp only [Pi.add_apply, dir, Pi.single_apply]
      split_ifs <;> omega
  exact ⟨v, ⟨p, rfl, hv⟩, fun j ↦ Walls.base_le hv j⟩

/-- A bad piece of the window has a loaded base. -/
theorem base_loaded {E : ℕ} {p : Piece 2}
    (hp : p ∈ winP B (-halfWin E) (B.n + halfWin E)) : Walls.base p ∈ loaded B E := by
  have bp := (mem_winP.1 hp).1
  refine mem_loaded.2 ⟨?_, p, hp, base_near p⟩
  rw [plaqs_eq_sum B.good.near]
  have m : p ∈ badAround B.b (Walls.base p) := mem_badAround.2 ⟨bp, base_near p⟩
  have one := (plates_bounds B bp).1
  have le := single_le_sum (f := platesOver B.b) (fun _ _ ↦ Nat.zero_le _) m
  omega

/-- The places where the cells around a block meet the edge of the window. -/
noncomputable def slabC (s c₁ c₂ : ℤ) (n E : ℕ) : Finset (Cell 2) :=
  (Icc (-halfWin E) (-halfWin E + 8)).image (fun t ↦ tcell s t (c₁ - 1)) ∪
    (Icc ((n : ℤ) + halfWin E - 8) (n + halfWin E)).image (fun t ↦ tcell s t (c₂ - 1))

theorem card_slabC_le (s c₁ c₂ : ℤ) (n E : ℕ) : (slabC s c₁ c₂ n E).card ≤ 18 := by
  have a : (Icc (-halfWin E) (-halfWin E + 8)).card = 9 := by
    rw [Int.card_Icc]
    omega
  have b : (Icc ((n : ℤ) + halfWin E - 8) (n + halfWin E)).card = 9 := by
    rw [Int.card_Icc]
    omega
  have c := card_image_le (s := Icc (-halfWin E) (-halfWin E + 8))
    (f := fun t ↦ tcell s t (c₁ - 1))
  have d := card_image_le (s := Icc ((n : ℤ) + halfWin E - 8) (n + halfWin E))
    (f := fun t ↦ tcell s t (c₂ - 1))
  have e := card_union_le
    ((Icc (-halfWin E) (-halfWin E + 8)).image fun t ↦ tcell s t (c₁ - 1))
    ((Icc ((n : ℤ) + halfWin E - 8) (n + halfWin E)).image fun t ↦ tcell s t (c₂ - 1))
  unfold slabC
  omega

/-- Joined, inside the cells around the block, to the slab. -/
def Joined (B : Block r N₀ s) (E : ℕ) (c₁ c₂ : ℤ) (u : Cell 2) : Prop :=
  ∃ z ∈ slabC s c₁ c₂ B.n E, z ∈ cellsU B E ∧
    Relation.ReflTransGen (Inside nbC (cellsU B E)) z u

theorem joined_trans {E : ℕ} {u u' : Cell 2} (h : Joined B E c₁ c₂ u)
    (p : Relation.ReflTransGen (Inside nbC (cellsU B E)) u u') : Joined B E c₁ c₂ u' := by
  obtain ⟨z, hz, zU, q⟩ := h
  exact ⟨z, hz, zU, q.trans p⟩

/-- Loaded cells whose squares meet. -/
theorem joined_of_meet {E : ℕ} {u u' : Cell 2} (h : Joined B E c₁ c₂ u) (m : u ∈ loaded B E)
    (m' : u' ∈ loaded B E) (meet : ∀ i, |u i - u' i| ≤ (rad B u : ℤ) + rad B u') :
    Joined B E c₁ c₂ u' :=
  joined_trans h (inside_join (square_sub_cellsU m) (square_sub_cellsU m') meet)

theorem joined_of_close {E : ℕ} {u u' : Cell 2} (h : Joined B E c₁ c₂ u) (m : u ∈ loaded B E)
    (m' : u' ∈ loaded B E) (meet : ∀ i, |u i - u' i| ≤ 4) : Joined B E c₁ c₂ u' := by
  refine joined_of_meet h m m' fun i ↦ (meet i).trans ?_
  have a : 2 ≤ rad B u := Nat.le_add_left _ _
  have b : 2 ≤ rad B u' := Nat.le_add_left _ _
  omega

/-- The bases of linked window pieces are joined together. -/
theorem joined_of_linked {E : ℕ} {S : Set (Piece 2)} {p q : Piece 2} (l : Walls.Linked S p q)
    (h : Joined B E c₁ c₂ (Walls.base p))
    (wp : p ∈ winP B (-halfWin E) (B.n + halfWin E))
    (wq : q ∈ winP B (-halfWin E) (B.n + halfWin E)) : Joined B E c₁ c₂ (Walls.base q) :=
  joined_of_close h (base_loaded wp) (base_loaded wq) fun i ↦
    (abs_base_sub_le l i).trans (by omega)

/-- **The bases of the window pieces of the base field are joined to the slab.** -/
theorem joined_rest (h : B.Normal) (F : Frame B c₁ c₂ K R) {E : ℕ} {p : Piece 2}
    (hp : p ∈ bad (rest B.b)) (wp : p ∈ winP B (-halfWin E) (B.n + halfWin E)) :
    Joined B E c₁ c₂ (Walls.base p) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨W, -, tl, -⟩ := base_wall h F
  have sub : bad (rest B.b) ⊆ bad B.b := P.subset W
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have hw0 : halfWin E = 4 * E + 150 := rfl
  obtain ⟨z, hz⟩ : ∃ z, z = lface c₁ (c₁ + s - halfWin E - 20) := ⟨_, rfl⟩
  have zb : z ∈ bad (rest B.b) := hz ▸ tl _ (by omega)
  have zt : ptime s z = -halfWin E - 20 := by
    rw [hz]
    change tm s ![c₁ + s - halfWin E - 20, c₁ - 1] - 1 = _
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have symm : ∀ x y : Piece 2, Walls.Linked (bad B.b) x y → Walls.Linked (bad B.b) y x := by
    rintro x y ⟨hx, hy, v, vx, vy⟩
    exact ⟨hy, hx, v, vy, vx⟩
  have path : Relation.ReflTransGen (Walls.Linked (bad B.b)) p z := by
    obtain ⟨p₀, -, hw⟩ := W
    have from₀ : ∀ q ∈ bad (rest B.b), Relation.ReflTransGen (Walls.Linked (bad B.b)) p₀ q := by
      intro q hq
      rw [hw] at hq
      exact hq
    refine Relation.ReflTransGen.trans ?_ (from₀ z zb)
    have a := from₀ p hp
    clear hp wp
    induction a with
    | refl => exact .refl
    | tail _ l ih => exact .head (symm _ _ l) ih
  clear hp
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have := (mem_winP.1 wp).2.1
    omega
  | @head a c l _ ih =>
    by_cases cw : c ∈ winP B (-halfWin E) (B.n + halfWin E)
    · exact joined_of_linked (symm _ _ l) (ih cw) cw wp
    -- the next piece is outside the window: `a` is in a tail
    have am := mem_winP.1 wp
    have tt : |ptime s a - ptime s c| ≤ 4 := by
      have d := fun i ↦ abs_base_sub_le l i
      have a1 := (abs_base_coords (s := s) (p := a) (q := c) (D := 1) d).2
      have a2 := abs_le.1 (abs_ptime_base (s := s) a)
      have a3 := abs_le.1 (abs_ptime_base (s := s) c)
      rw [abs_le] at a1 ⊢
      omega
    rw [abs_le] at tt
    have out : ¬(-halfWin E ≤ ptime s c ∧ ptime s c < B.n + halfWin E) :=
      fun q ↦ cw (mem_winP.2 ⟨l.2.1, q⟩)
    have here : Walls.base a ∈ slabC s c₁ c₂ B.n E := by
      unfold slabC
      rw [mem_union, mem_image, mem_image]
      have pt := abs_le.1 (abs_ptime_base (s := s) a)
      rcases (by omega : ptime s a ≤ -halfWin E + 4 ∨ (B.n : ℤ) + halfWin E - 5 ≤ ptime s a)
        with t | t
      · obtain ⟨m, -, e⟩ := left_piece F am.1 (by omega)
        have y : (Walls.base a) 1 = c₁ - 1 := by
          rw [e]
          rfl
        refine Or.inl ⟨tm s (Walls.base a), Finset.mem_Icc.2 (by omega), ?_⟩
        rw [← y, ← eq_tcell]
      · obtain ⟨m, -, e⟩ := right_piece F am.1 (by omega)
        have y : (Walls.base a) 1 = c₂ - 1 := by
          rw [e]
          rfl
        refine Or.inr ⟨tm s (Walls.base a), Finset.mem_Icc.2 (by omega), ?_⟩
        rw [← y, ← eq_tcell]
    exact ⟨_, here, center_cellsU (base_loaded wp), .refl⟩

/-- A loaded cell of a wall is next to one of its pieces. -/
theorem near_of_plaqs {b : Cell 2 → Col} {u : Cell 2} (h : Groups.plaqs b u ≠ 0) :
    ∃ p ∈ bad b, u ∈ near {p} := by
  obtain ⟨q, -, hb, hn⟩ := Set.nonempty_of_ncard_ne_zero h
  exact ⟨q.under, hb, hn⟩

theorem abs_near_base {u : Cell 2} {p : Piece 2} (h : u ∈ near {p}) (i : Fin 2) :
    |u i - Walls.base p i| ≤ 1 := by
  obtain ⟨v, ⟨q, hq, hv⟩, hx⟩ := h
  rw [Set.mem_singleton_iff.1 hq] at hv
  have a := Walls.base_le hv i
  have b : u i ≤ v i ∧ v i ≤ u i + 1 := hx i
  rw [abs_le]
  omega

/-- The load of a standard wall of the block is at most the load of the block. -/
theorem plaqs_family_le {c : Cell 2 → Col} (hc : c ∈ insert (rest B.b) (family B.b))
    (u : Cell 2) : Groups.plaqs c u ≤ Groups.plaqs B.b u := by
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  rw [← load_config ha B.good.few u]
  unfold Groups.load
  exact single_le_sum (f := fun c ↦ Groups.plaqs c u) (fun _ _ ↦ Nat.zero_le _) hc

/-- The loaded cells of a finite wall are loaded cells of the block, and joined together. -/
theorem wall_cells {E : ℕ} {w : Set (Piece 2)} (hw : w ∈ finWalls B.b) :
    (∀ p ∈ w, p ∈ winP B (-halfWin E) (B.n + halfWin E)) ∧
      ∀ u u', Groups.plaqs (single B.b w) u ≠ 0 → Groups.plaqs (single B.b w) u' ≠ 0 →
        Joined B E c₁ c₂ u → Joined B E c₁ c₂ u' := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have fw := B.good.few
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have hw' := (P.mem_finWalls fw).1 hw
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have hw0 : halfWin E = 4 * E + 150 := rfl
  have win : ∀ p ∈ w, p ∈ winP B (-halfWin E) (B.n + halfWin E) := by
    intro p hp
    have m := mem_winP.1 (finite_window hw'.1 hw'.2 hp)
    exact mem_winP.2 ⟨m.1, by omega, by omega⟩
  have e : bad (single B.b w) = w := P.bad_single ha hw'.1 hw'.2
  have mem : single B.b w ∈ insert (rest B.b) (family B.b) := by
    refine mem_insert_of_mem ?_
    unfold family
    exact mem_image_of_mem _ hw
  have cell : ∀ u, Groups.plaqs (single B.b w) u ≠ 0 →
      ∃ p ∈ w, u ∈ loaded B E ∧ ∀ i, |u i - Walls.base p i| ≤ 1 := by
    intro u hu
    obtain ⟨p, hp, hn⟩ := near_of_plaqs hu
    rw [e] at hp
    have le := plaqs_family_le (B := B) mem u
    exact ⟨p, hp, mem_loaded.2 ⟨by omega, p, win p hp, hn⟩, abs_near_base hn⟩
  refine ⟨win, fun u u' hu hu' j ↦ ?_⟩
  obtain ⟨p, hp, lu, du⟩ := cell u hu
  obtain ⟨p', hp', lu', du'⟩ := cell u' hu'
  have jp : Joined B E c₁ c₂ (Walls.base p) :=
    joined_of_close j lu (base_loaded (win p hp)) fun i ↦ (du i).trans (by omega)
  have path : Relation.ReflTransGen (Walls.Linked (bad B.b)) p p' := by
    obtain ⟨p₀, -, hwe⟩ := hw'.1
    have from₀ : ∀ q ∈ w, Relation.ReflTransGen (Walls.Linked (bad B.b)) p₀ q := by
      intro q hq
      rw [hwe] at hq
      exact hq
    refine Relation.ReflTransGen.trans ?_ (from₀ p' hp')
    have a := from₀ p hp
    clear hp du jp
    induction a with
    | refl => exact .refl
    | tail _ l ih =>
      obtain ⟨hx, hy, v, vx, vy⟩ := l
      exact .head ⟨hy, hx, v, vy, vx⟩ ih
  have all : ∀ q, Relation.ReflTransGen (Walls.Linked (bad B.b)) p q →
      q ∈ w ∧ Joined B E c₁ c₂ (Walls.base q) := by
    intro q path
    induction path with
    | refl => exact ⟨hp, jp⟩
    | tail _ l ih =>
      obtain ⟨hx, hy, v, vx, vy⟩ := l
      have m := P.mem_wall hw'.1 hy vy ⟨_, ih.1, vx⟩
      exact ⟨m, joined_of_linked ⟨hx, hy, v, vx, vy⟩ ih.2 (win _ ih.1) (win _ m)⟩
  refine joined_of_close (all p' path).2 (base_loaded (win p' hp')) lu' fun i ↦ ?_
  rw [abs_sub_comm]
  exact (du' i).trans (by omega)

/-- **All the pieces of finite walls have their bases joined to the slab.** -/
theorem joined_finite (h : B.Normal) (F : Frame B c₁ c₂ K R) {E : ℕ} (hE : B.exc + B.n ≤ E)
    {w : Set (Piece 2)} (hw : w ∈ finWalls B.b) :
    ∀ u, Groups.plaqs (single B.b w) u ≠ 0 → Joined B E c₁ c₂ u := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have fw := B.good.few
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have hw0 : halfWin E = 4 * E + 150 := rfl
  obtain ⟨W, -, -, -⟩ := base_wall h F
  have sub : bad (rest B.b) ⊆ bad B.b := P.subset W
  -- every standard wall of the block is reached from the base
  have mem : single B.b w ∈ family B.b := by
    unfold family
    exact mem_image_of_mem _ hw
  have reach := (oneGroup_iff.1 B.good.group) _ mem
  have good : ∀ c, Relation.ReflTransGen
      (Groups.Link Groups.plaqs (Groups.root 2) (insert (rest B.b) (family B.b))) (rest B.b) c →
      c ≠ rest B.b → ∀ u, Groups.plaqs c u ≠ 0 → Joined B E c₁ c₂ u := by
    intro c path
    induction path with
    | refl => exact fun ne ↦ (ne rfl).elim
    | @tail m m' _ l ih =>
      intro ne u hu
      obtain ⟨hm, hm', a, a', na, na', d⟩ := l
      have fam : m' ∈ family B.b := (mem_insert.1 hm').resolve_left ne
      unfold family at fam
      obtain ⟨w', hw', e'⟩ := mem_image.1 fam
      subst e'
      -- the linked cells
      have cu := (wall_cells (B := B) (E := E) (c₁ := c₁) (c₂ := c₂) hw').2
      refine cu a' u na' hu ?_
      have wm' := (P.mem_finWalls fw).1 hw'
      have e : bad (single B.b w') = w' := P.bad_single ha wm'.1 wm'.2
      obtain ⟨p', hp', hn'⟩ := near_of_plaqs na'
      rw [e] at hp'
      have wp' := finite_window wm'.1 wm'.2 hp'
      have t' := mem_winP.1 wp'
      have la' : a' ∈ loaded B E := by
        have le := plaqs_family_le (B := B) hm' a'
        exact mem_loaded.2 ⟨by omega, p', (wall_cells (c₁ := c₁) (c₂ := c₂) hw').1 p' hp', hn'⟩
      -- they are within the sum of the radii
      have lm : ∀ x, Groups.load Groups.plaqs (insert (rest B.b) (family B.b)) x =
          Groups.plaqs B.b x := fun x ↦ load_config ha fw x
      rw [lm, lm, root_two, root_two] at d
      have near : ∀ i, |a i - a' i| ≤ (rad B a : ℤ) + rad B a' := by
        intro i
        have sq : ∀ n : ℕ, Real.sqrt n ≤ (Nat.sqrt n : ℝ) + 1 := by
          intro n
          rw [Real.sqrt_le_left (by positivity)]
          exact_mod_cast (Nat.lt_succ_sqrt' n).le
        have one : (|a i - a' i| : ℝ) ≤ dist a a' := by
          have := dist_le_pi_dist a a' i
          rwa [Int.dist_eq] at this
        have two := one.trans (d.trans (add_le_add (sq _) (sq _)))
        have : |a i - a' i| ≤ (Nat.sqrt (Groups.plaqs B.b a) : ℤ) + 1 +
            ((Nat.sqrt (Groups.plaqs B.b a') : ℤ) + 1) := by exact_mod_cast two
        unfold rad
        push_cast
        omega
      -- the cell on the side of the earlier wall
      have small : ∀ x, rad B x ≤ E + 35 := by
        intro x
        have p := plaqs_block_le B x
        have q : Groups.plaqs B.b x ≤ E + 33 := by omega
        have := (Nat.sqrt_le_self (Groups.plaqs B.b x)).trans q
        unfold rad
        omega
      have ta : -halfWin E + 5 ≤ tm s a ∧ tm s a ≤ B.n + halfWin E - 5 := by
        have c0 := abs_le.1 ((near 0).trans (add_le_add (Int.ofNat_le.2 (small a))
          (Int.ofNat_le.2 (small a'))))
        have c1 := abs_le.1 ((near 1).trans (add_le_add (Int.ofNat_le.2 (small a))
          (Int.ofNat_le.2 (small a'))))
        have tq := ptime_near (s := s) hn'
        unfold tm at tq ⊢
        push_cast at c0 c1
        omega
      obtain ⟨p, hp, hn⟩ := near_of_plaqs na
      have tp := ptime_near (s := s) hn
      have la : a ∈ loaded B E := by
        have le := plaqs_family_le (B := B) hm a
        have bp : p ∈ bad B.b := by
          rcases mem_insert.1 hm with rfl | fm
          · exact sub hp
          unfold family at fm
          obtain ⟨v, hv, rfl⟩ := mem_image.1 fm
          have vm := (P.mem_finWalls fw).1 hv
          rw [P.bad_single ha vm.1 vm.2] at hp
          exact P.subset vm.1 hp
        exact mem_loaded.2 ⟨by omega, p, mem_winP.2 ⟨bp, by omega, by omega⟩, hn⟩
      have ja : Joined B E c₁ c₂ a := by
        by_cases r0 : m = rest B.b
        · rw [r0] at hp
          have wp : p ∈ winP B (-halfWin E) (B.n + halfWin E) :=
            mem_winP.2 ⟨sub hp, by omega, by omega⟩
          exact joined_of_close (joined_rest h F hp wp) (base_loaded wp) la fun i ↦ by
            rw [abs_sub_comm]
            exact (abs_near_base hn i).trans (by omega)
        · exact ih r0 a na
      exact joined_of_meet ja la la' near
  have ne : single B.b w ≠ rest B.b := by
    intro e
    have wm := (P.mem_finWalls fw).1 hw
    have b := P.bad_single ha wm.1 wm.2
    rw [e] at b
    have := W
    obtain ⟨-, inf, -, -⟩ := base_wall h F
    exact inf (b ▸ wm.2)
  exact good _ reach ne

end ColdIsing.Stepped
