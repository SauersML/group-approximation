import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import GroupApproximation.Ising.Walls.Defs

/-!
# From a configuration to its walls

`facts` proves the statements collected in `Facts`, for a base `ℤ^k` with `k ≥ 2`.

The main tool is a difference equation on the base: a function `δ` on the faces that is zero at all
but finitely many of them and adds up to zero around each unit square is the difference of exactly
one function with finite support (`exists_solution`, `eq_of_diff`).  If `f` changes only across the
faces in `S`, then the changes of `f` across the faces of one class of `S` still add up to zero
around each square (`closed_cut`), because the four faces around a square have a common vertex.  So
each finite wall contributes its own function `part w f`.  A function that does not change across
the faces that meet a wall is constant near this wall (`const_near`).  Therefore a configuration is
near each of its finite walls equal to the standard wall, shifted by one number.

No planar topology is used, and no induction over walls inside walls.
-/

set_option autoImplicit false

namespace ColdIsing.Walls.Decompose

/-! ## Columns -/

theorem flat_of_lt {h z : ℤ} (hz : z < h) : flat h z = 1 := by
  change (if z < h then (1 : ℤ) else 0) = 1
  exact if_pos hz

theorem flat_of_le {h z : ℤ} (hz : h ≤ z) : flat h z = 0 := by
  change (if z < h then (1 : ℤ) else 0) = 0
  exact if_neg (not_lt.2 hz)

theorem flat_inj {h h' : ℤ} (e : flat h = flat h') : h = h' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h₁ := congrFun e h
    rw [flat_of_le le_rfl, flat_of_lt hlt] at h₁
    exact absurd h₁ (by decide)
  · have h₁ := congrFun e h'
    rw [flat_of_lt hlt, flat_of_le le_rfl] at h₁
    exact absurd h₁ (by decide)

theorem column_flat (h : ℤ) : IsColumn (flat h) where
  zero_or_one z := by
    rcases lt_or_ge z h with hz | hz
    · exact Or.inr (flat_of_lt hz)
    · exact Or.inl (flat_of_le hz)
  below := ⟨h, fun _ hz ↦ flat_of_lt hz⟩
  above := ⟨h, fun _ hz ↦ flat_of_le hz⟩

theorem shift_flat (t h : ℤ) : shift t (flat h) = flat (h + t) := by
  funext z
  change (if z - t < h then (1 : ℤ) else 0) = if z < h + t then 1 else 0
  exact if_congr sub_lt_iff_lt_add rfl rfl

theorem shift_neg_shift (t : ℤ) (a : Col) : shift (-t) (shift t a) = a := by
  funext z
  change a (z - -t - t) = a z
  rw [sub_neg_eq_add, add_sub_cancel_right]

theorem shift_injective (t : ℤ) {a b : Col} (h : shift t a = shift t b) : a = b := by
  rw [← shift_neg_shift t a, h, shift_neg_shift]

theorem shift_zero (t : ℤ) : shift t 0 = 0 := funext fun _ ↦ rfl

theorem regular_shift (t : ℤ) {a : Col} : Regular (shift t a) ↔ Regular a := by
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h + -t, ?_⟩
    rw [← shift_neg_shift t a, e, shift_flat]
  · rintro ⟨h, e⟩
    refine ⟨h + t, ?_⟩
    rw [e, shift_flat]

theorem column_shift (t : ℤ) {a : Col} (h : IsColumn a) : IsColumn (shift t a) where
  zero_or_one z := h.zero_or_one (z - t)
  below := by
    obtain ⟨m, hm⟩ := h.below
    exact ⟨m + t, fun z hz ↦ hm (z - t) (by omega)⟩
  above := by
    obtain ⟨m, hm⟩ := h.above
    exact ⟨m + t, fun z hz ↦ hm (z - t) (by omega)⟩

theorem column_of_regular {a : Col} (h : Regular a) : IsColumn a := by
  obtain ⟨t, e⟩ := h
  rw [e]
  exact column_flat t

/-- A piece of height `0`, shifted to the height `t`. -/
theorem shift_single (t : ℤ) (p : Col) : shift t (flat 0 + shift (-t) p) = flat t + p := by
  funext z
  have h₁ : flat 0 (z - t) = flat t z := by
    have h := congrFun (shift_flat t 0) z
    rw [zero_add] at h
    exact h
  change flat 0 (z - t) + p (z - t - -t) = flat t z + p z
  rw [h₁, sub_neg_eq_add, sub_add_cancel]

theorem single_shift (t : ℤ) (p : Col) : flat 0 + shift (-t) p = shift (-t) (flat t + p) := by
  rw [← shift_single t p, shift_neg_shift]

variable {k : ℕ}

/-! ## Vertices -/

theorem dir_same (x : Cell k) (i : Fin k) : (x + dir i) i = x i + 1 := by
  change x i + (Pi.single i 1 : Fin k → ℤ) i = x i + 1
  rw [Pi.single_eq_same]

theorem dir_ne (x : Cell k) {i j : Fin k} (h : j ≠ i) : (x + dir i) j = x j := by
  change x j + (Pi.single i 1 : Fin k → ℤ) j = x j
  rw [Pi.single_eq_of_ne h, add_zero]

theorem mem_cell {x v : Cell k} :
    v ∈ (Piece.cell x).verts ↔ ∀ j, x j ≤ v j ∧ v j ≤ x j + 1 := Iff.rfl

theorem mem_face_iff {x v : Cell k} {i : Fin k} :
    v ∈ (Piece.face x i).verts ↔ v i = x i + 1 ∧ ∀ j, x j ≤ v j ∧ v j ≤ x j + 1 := Iff.rfl

theorem mem_face {x v : Cell k} {i : Fin k} : v ∈ (Piece.face x i).verts ↔
    v ∈ (Piece.cell x).verts ∧ v ∈ (Piece.cell (x + dir i)).verts := by
  constructor
  · intro hv
    obtain ⟨hi, h⟩ := mem_face_iff.1 hv
    refine ⟨mem_cell.2 h, mem_cell.2 fun j ↦ ?_⟩
    by_cases hj : j = i
    · rw [hj, dir_same, hi]
      exact ⟨le_rfl, (lt_add_one _).le⟩
    · rw [dir_ne x hj]
      exact h j
  · rintro ⟨h, h'⟩
    have h₁ := mem_cell.1 h' i
    rw [dir_same] at h₁
    exact mem_face_iff.2 ⟨le_antisymm (mem_cell.1 h i).2 h₁.1, mem_cell.1 h⟩

theorem self_mem (x : Cell k) : x ∈ (Piece.cell x).verts :=
  mem_cell.2 fun _ ↦ ⟨le_rfl, (lt_add_one _).le⟩

theorem corner_mem (x : Cell k) (i : Fin k) : x + dir i ∈ (Piece.face x i).verts := by
  refine mem_face.2 ⟨mem_cell.2 fun j ↦ ?_, self_mem _⟩
  by_cases hj : j = i
  · rw [hj, dir_same]
    exact ⟨(lt_add_one _).le, le_rfl⟩
  · rw [dir_ne x hj]
    exact ⟨le_rfl, (lt_add_one _).le⟩

theorem square_mem (x : Cell k) {i j : Fin k} (h : i ≠ j) :
    x + dir i + dir j ∈ (Piece.face x i).verts := by
  refine mem_face.2 ⟨mem_cell.2 fun l ↦ ?_, mem_cell.2 fun l ↦ ?_⟩
  · by_cases hl : l = j
    · rw [hl, dir_same, dir_ne x h.symm]
      exact ⟨(lt_add_one _).le, le_rfl⟩
    · rw [dir_ne _ hl]
      by_cases hl' : l = i
      · rw [hl', dir_same]
        exact ⟨(lt_add_one _).le, le_rfl⟩
      · rw [dir_ne x hl']
        exact ⟨le_rfl, (lt_add_one _).le⟩
  · by_cases hl : l = j
    · rw [hl, dir_same]
      exact ⟨(lt_add_one _).le, le_rfl⟩
    · rw [dir_ne _ hl]
      exact ⟨le_rfl, (lt_add_one _).le⟩

/-- The four faces around a unit square have a common vertex. -/
theorem square (x : Cell k) {i j : Fin k} (h : i ≠ j) :
    x + dir i + dir j ∈ (Piece.face x i).verts ∧
      x + dir i + dir j ∈ (Piece.face (x + dir i) j).verts ∧
      x + dir i + dir j ∈ (Piece.face x j).verts ∧
      x + dir i + dir j ∈ (Piece.face (x + dir j) i).verts := by
  refine ⟨square_mem x h, corner_mem _ j, ?_, ?_⟩
  · rw [add_right_comm]
    exact square_mem x h.symm
  · rw [add_right_comm]
    exact corner_mem _ i

theorem verts_nonempty (p : Piece k) : ∃ v, v ∈ p.verts := by
  cases p with
  | cell x => exact ⟨x, self_mem x⟩
  | face x i => exact ⟨x + dir i, corner_mem x i⟩

theorem verts_finite (p : Piece k) : p.verts.Finite := by
  have h : ∀ x : Cell k, (Piece.cell x).verts.Finite := fun x ↦
    (Set.finite_Icc x (fun j ↦ x j + 1)).subset fun v hv ↦
      ⟨fun j ↦ (mem_cell.1 hv j).1, fun j ↦ (mem_cell.1 hv j).2⟩
  cases p with
  | cell x => exact h x
  | face x i => exact (h x).subset fun v hv ↦ (mem_face.1 hv).1

theorem near_cell {w : Set (Piece k)} {x : Cell k} (h : Piece.cell x ∈ w) : x ∈ near w :=
  ⟨x, ⟨_, h, self_mem x⟩, self_mem x⟩

theorem near_face {w : Set (Piece k)} {x : Cell k} {i : Fin k} (h : Piece.face x i ∈ w) :
    x ∈ near w ∧ x + dir i ∈ near w :=
  ⟨⟨x + dir i, ⟨_, h, corner_mem x i⟩, (mem_face.1 (corner_mem x i)).1⟩,
    ⟨x + dir i, ⟨_, h, corner_mem x i⟩, self_mem _⟩⟩

/-! ## Functions that do not change -/

theorem single_eq (i : Fin k) (n : ℤ) : (Pi.single i n : Cell k) = n • dir i := by
  funext j
  change (Pi.single i n : Fin k → ℤ) j = n • (Pi.single i 1 : Fin k → ℤ) j
  by_cases hj : j = i
  · rw [hj, Pi.single_eq_same, Pi.single_eq_same]
    simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero]

/-- A function that does not change across any face is constant. -/
theorem const {B : Type*} {f : Cell k → B} (h : ∀ x i, f x = f (x + dir i)) (x y : Cell k) :
    f x = f y := by
  -- the shifts that do not change `f` form a group
  have hzero : ∀ z, f (z + 0) = f z := fun z ↦ by rw [add_zero]
  have hadd : ∀ s t : Cell k, (∀ z, f (z + s) = f z) → (∀ z, f (z + t) = f z) →
      ∀ z, f (z + (s + t)) = f z := by
    intro s t hs ht z
    rw [← add_assoc, ht, hs]
  have hneg : ∀ t : Cell k, (∀ z, f (z + t) = f z) → ∀ z, f (z + -t) = f z := by
    intro t ht z
    have h₁ := ht (z + -t)
    rw [neg_add_cancel_right] at h₁
    exact h₁.symm
  obtain ⟨H, hHmem⟩ : ∃ H : AddSubgroup (Cell k), ∀ t, t ∈ H ↔ ∀ z, f (z + t) = f z :=
    ⟨{ carrier := {t | ∀ z, f (z + t) = f z}
       zero_mem' := hzero
       add_mem' := fun {s t} hs ht ↦ hadd s t hs ht
       neg_mem' := fun {t} ht ↦ hneg t ht }, fun _ ↦ Iff.rfl⟩
  have hdir : ∀ i : Fin k, dir i ∈ H := fun i ↦ (hHmem _).2 fun z ↦ (h z i).symm
  have hH : ∀ t : Cell k, t ∈ H := by
    intro t
    have h₁ : (∑ i, (Pi.single i (t i) : Cell k)) ∈ H := by
      refine sum_mem fun i _ ↦ ?_
      rw [single_eq]
      exact H.zsmul_mem (hdir i) (t i)
    rwa [Finset.univ_sum_single] at h₁
  have h₂ : ∀ z, f (z + (y - x)) = f z := (hHmem _).1 (hH (y - x))
  have h₃ := h₂ x
  rw [add_sub_cancel] at h₃
  exact h₃.symm

/-- A function that does not change across the faces with the vertex `v` has the same value on all
cells with the vertex `v`. -/
theorem const_vertex {B : Type*} {f : Cell k → B} {v : Cell k}
    (h : ∀ x i, v ∈ (Piece.face x i).verts → f x = f (x + dir i)) (s : Finset (Fin k)) :
    ∀ x : Cell k, (∀ j ∈ s, x j = v j - 1) → (∀ j ∉ s, x j = v j) → f x = f v := by
  induction s using Finset.induction_on with
  | empty =>
    intro x _ h₁
    have e : x = v := funext fun j ↦ h₁ j (Finset.notMem_empty j)
    rw [e]
  | insert i s hi ih =>
    intro x h₀ h₁
    have hxi : x i = v i - 1 := h₀ i (Finset.mem_insert_self i s)
    have hv : v ∈ (Piece.face x i).verts := by
      refine mem_face_iff.2 ⟨by omega, fun j ↦ ?_⟩
      by_cases hj : j ∈ insert i s
      · have h₂ := h₀ j hj
        constructor <;> omega
      · have h₂ := h₁ j hj
        constructor <;> omega
    rw [h x i hv]
    refine ih (x + dir i) (fun j hj ↦ ?_) fun j hj ↦ ?_
    · have hji : j ≠ i := by
        intro e
        rw [e] at hj
        exact hi hj
      rw [dir_ne x hji]
      exact h₀ j (Finset.mem_insert_of_mem hj)
    · by_cases hji : j = i
      · rw [hji, dir_same, hxi, sub_add_cancel]
      · rw [dir_ne x hji]
        exact h₁ j fun h' ↦ (Finset.mem_insert.1 h').elim hji hj

/-! ## Walls as classes -/

section Classes

variable {S S' w w' : Set (Piece k)}

theorem linked_symm {p q : Piece k} (h : Linked S p q) : Linked S q p := by
  obtain ⟨hp, hq, v, hv, hv'⟩ := h
  exact ⟨hq, hp, v, hv', hv⟩

theorem joined_symm {p q : Piece k} (h : Relation.ReflTransGen (Linked S) p q) :
    Relation.ReflTransGen (Linked S) q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (linked_symm hbc) ih

theorem joined_mem {p q : Piece k} (hp : p ∈ S) (h : Relation.ReflTransGen (Linked S) p q) :
    q ∈ S := by
  induction h with
  | refl => exact hp
  | tail _ hbc _ => exact hbc.2.1

theorem wall_subset (hw : IsWall S w) : w ⊆ S := by
  obtain ⟨p, hp, e⟩ := hw
  intro q hq
  rw [e] at hq
  exact joined_mem hp hq

theorem wall_nonempty (hw : IsWall S w) : w.Nonempty := by
  obtain ⟨p, _, e⟩ := hw
  rw [e]
  exact ⟨p, Relation.ReflTransGen.refl⟩

/-- A wall is the class of each of its pieces. -/
theorem eq_class (hw : IsWall S w) {p : Piece k} (hp : p ∈ w) :
    w = {q | Relation.ReflTransGen (Linked S) p q} := by
  obtain ⟨p₀, _, e⟩ := hw
  rw [e] at hp
  have hp' : Relation.ReflTransGen (Linked S) p₀ p := hp
  rw [e]
  ext q
  constructor
  · intro h
    have h' : Relation.ReflTransGen (Linked S) p₀ q := h
    exact (joined_symm hp').trans h'
  · intro h
    have h' : Relation.ReflTransGen (Linked S) p q := h
    exact hp'.trans h'

/-- A piece of `S` that has a vertex in common with a wall belongs to it. -/
theorem mem_wall {p : Piece k} {v : Cell k} (hw : IsWall S w) (hp : p ∈ S) (hv : v ∈ p.verts)
    (hvw : v ∈ vset w) : p ∈ w := by
  obtain ⟨q, hq, hvq⟩ := hvw
  rw [eq_class hw hq]
  exact Relation.ReflTransGen.single ⟨wall_subset hw hq, hp, v, hvq, hv⟩

theorem exists_wall {p : Piece k} (hp : p ∈ S) : ∃ w, IsWall S w ∧ p ∈ w :=
  ⟨{q | Relation.ReflTransGen (Linked S) p q}, ⟨p, hp, rfl⟩, Relation.ReflTransGen.refl⟩

theorem wall_disjoint (hw : IsWall S w) (hw' : IsWall S w') (hne : w ≠ w') :
    Disjoint (vset w) (vset w') := by
  refine Set.disjoint_left.2 fun v hv hv' ↦ hne ?_
  obtain ⟨p, hp, hvp⟩ := hv
  have hp' : p ∈ w' := mem_wall hw' (wall_subset hw hp) hvp hv'
  exact (eq_class hw hp).trans (eq_class hw' hp').symm

/-- A wall of `S` that lies in a part `S'` of `S` is a wall of `S'`. -/
theorem wall_restrict (hS : S' ⊆ S) (hw : IsWall S w) (hwS : w ⊆ S') : IsWall S' w := by
  obtain ⟨p, hp⟩ := wall_nonempty hw
  refine ⟨p, hwS hp, ?_⟩
  have e := eq_class hw hp
  ext q
  constructor
  · intro hq
    have hq' : Relation.ReflTransGen (Linked S) p q := by
      rw [e] at hq
      exact hq
    change Relation.ReflTransGen (Linked S') p q
    clear hq
    induction hq' with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      refine Relation.ReflTransGen.tail ih ⟨hwS ?_, hwS ?_, hbc.2.2⟩
      · rw [e]
        exact hab
      · rw [e]
        exact Relation.ReflTransGen.tail hab hbc
  · intro hq
    have hq' : Relation.ReflTransGen (Linked S') p q := hq
    rw [e]
    change Relation.ReflTransGen (Linked S) p q
    clear hq
    induction hq' with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hS hbc.1, hS hbc.2.1, hbc.2.2⟩

/-- A function that does not change across the faces that meet a wall is constant on the cells near
the wall. -/
theorem const_near {B : Type*} {f : Cell k → B} (hw : IsWall S w)
    (h : ∀ x i, ∀ v ∈ (Piece.face x i).verts, v ∈ vset w → f x = f (x + dir i)) :
    ∀ x ∈ near w, ∀ y ∈ near w, f x = f y := by
  -- all cells around a vertex
  have h₁ : ∀ v ∈ vset w, ∀ x, v ∈ (Piece.cell x).verts → f x = f v := by
    intro v hv x hx
    refine const_vertex (fun y i hy ↦ h y i v hy hv) (Finset.univ.filter fun j ↦ x j ≠ v j) x
      (fun j hj ↦ ?_) fun j hj ↦ ?_
    · have h₂ : x j ≠ v j := (Finset.mem_filter.1 hj).2
      have h₃ := mem_cell.1 hx j
      omega
    · by_contra hne
      exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
  -- two vertices of one piece
  have h₂ : ∀ p ∈ w, ∀ v ∈ p.verts, ∀ v' ∈ p.verts, f v = f v' := by
    intro p hp v hv v' hv'
    obtain ⟨x, hx, hx'⟩ : ∃ x, v ∈ (Piece.cell x).verts ∧ v' ∈ (Piece.cell x).verts := by
      cases p with
      | cell x => exact ⟨x, hv, hv'⟩
      | face x i => exact ⟨x, (mem_face.1 hv).1, (mem_face.1 hv').1⟩
    exact (h₁ v ⟨p, hp, hv⟩ x hx).symm.trans (h₁ v' ⟨p, hp, hv'⟩ x hx')
  -- along the class
  obtain ⟨p₀, hp₀⟩ := wall_nonempty hw
  have e := eq_class hw hp₀
  have hmem : ∀ p, Relation.ReflTransGen (Linked S) p₀ p → p ∈ w := by
    intro p hp
    rw [e]
    exact hp
  obtain ⟨v₀, hv₀⟩ := verts_nonempty p₀
  have h₃ : ∀ p, Relation.ReflTransGen (Linked S) p₀ p → ∀ v ∈ p.verts, f v₀ = f v := by
    intro p hp
    induction hp with
    | refl => exact fun v hv ↦ h₂ p₀ hp₀ v₀ hv₀ v hv
    | tail hab hbc ih =>
      intro v hv
      have hc := hmem _ (Relation.ReflTransGen.tail hab hbc)
      obtain ⟨_, _, u, hu, hu'⟩ := hbc
      exact (ih u hu).trans (h₂ _ hc u hu' v hv)
  have h₄ : ∀ x ∈ near w, f x = f v₀ := by
    intro x hx
    obtain ⟨v, ⟨p, hp, hvp⟩, hvx⟩ := hx
    have hp' : Relation.ReflTransGen (Linked S) p₀ p := by
      rw [e] at hp
      exact hp
    exact (h₁ v ⟨p, hp, hvp⟩ x hvx).trans (h₃ p hp' v hvp).symm
  exact fun x hx y hy ↦ (h₄ x hx).trans (h₄ y hy).symm

end Classes

/-! ## The difference equation -/

section Equation

variable {A : Type} [AddCommGroup A]

theorem closed_diff (f : Cell k → A) : Closed (diff f) := by
  intro x i j
  change f (x + dir i) - f x + (f (x + dir i + dir j) - f (x + dir i)) =
    f (x + dir j) - f x + (f (x + dir j + dir i) - f (x + dir j))
  rw [add_right_comm x (dir j) (dir i)]
  abel

theorem cut_of_mem {w : Set (Piece k)} {δ : Cell k → Fin k → A} {x : Cell k} {i : Fin k}
    (h : Piece.face x i ∈ w) : cut w δ x i = δ x i := by
  unfold cut
  exact if_pos h

theorem cut_of_notMem {w : Set (Piece k)} {δ : Cell k → Fin k → A} {x : Cell k} {i : Fin k}
    (h : Piece.face x i ∉ w) : cut w δ x i = 0 := by
  unfold cut
  exact if_neg h

/-- The restriction of a closed function to the faces of one wall is closed. -/
theorem closed_cut {S w : Set (Piece k)} {δ : Cell k → Fin k → A} (hw : IsWall S w)
    (hδ : Closed δ) (h : ∀ x i, Piece.face x i ∉ S → δ x i = 0) : Closed (cut w δ) := by
  intro x i j
  by_cases hij : i = j
  · rw [hij]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := square x hij
    by_cases hv : x + dir i + dir j ∈ vset w
    · have key : ∀ y l, x + dir i + dir j ∈ (Piece.face y l).verts → cut w δ y l = δ y l := by
        intro y l hy
        by_cases hS : Piece.face y l ∈ S
        · exact cut_of_mem (mem_wall hw hS hy hv)
        · rw [cut_of_notMem (δ := δ) fun h' ↦ hS (wall_subset hw h'), h y l hS]
      rw [key _ _ h₁, key _ _ h₂, key _ _ h₃, key _ _ h₄]
      exact hδ x i j
    · have key : ∀ y l, x + dir i + dir j ∈ (Piece.face y l).verts → cut w δ y l = 0 :=
        fun y l hy ↦ cut_of_notMem fun h' ↦ hv ⟨_, h', hy⟩
      rw [key _ _ h₁, key _ _ h₂, key _ _ h₃, key _ _ h₄]

/-- A finite set of cells lies in a cube. -/
theorem exists_bound {s : Set (Cell k)} (hs : s.Finite) :
    ∃ R : ℤ, 0 < R ∧ ∀ x ∈ s, ∀ j, |x j| < R := by
  have hnn : ∀ x : Cell k, 0 ≤ ∑ j, |x j| := fun x ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hnn' : 0 ≤ ∑ x ∈ hs.toFinset, ∑ j, |x j| := Finset.sum_nonneg fun x _ ↦ hnn x
  refine ⟨(∑ x ∈ hs.toFinset, ∑ j, |x j|) + 1, Int.lt_add_one_iff.2 hnn', fun x hx j ↦ ?_⟩
  have h₁ : |x j| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (f := fun j ↦ |x j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h₂ : ∑ j, |x j| ≤ ∑ x ∈ hs.toFinset, ∑ j, |x j| :=
    Finset.single_le_sum (f := fun x : Cell k ↦ ∑ j, |x j|) (fun x _ ↦ hnn x)
      (hs.mem_toFinset.2 hx)
  exact Int.lt_add_one_iff.2 (h₁.trans h₂)

/-- `m` steps in the direction `i`. -/
def steps (i : Fin k) (m : ℕ) : Cell k := Pi.single i (m : ℤ)

theorem steps_zero (i : Fin k) : steps i 0 = 0 := by
  unfold steps
  rw [Nat.cast_zero, Pi.single_zero]

theorem steps_succ (i : Fin k) (m : ℕ) : steps i (m + 1) = steps i m + dir i := by
  unfold steps dir
  rw [Nat.cast_add, Nat.cast_one, Pi.single_add]

theorem steps_same (i : Fin k) (m : ℕ) : steps i m i = m := by
  unfold steps
  rw [Pi.single_eq_same]

theorem steps_ne {i j : Fin k} (h : j ≠ i) (m : ℕ) : steps i m j = 0 := by
  unfold steps
  rw [Pi.single_eq_of_ne h]

theorem add_steps_same (x : Cell k) (i : Fin k) (m : ℕ) : (x + steps i m) i = x i + m := by
  rw [Pi.add_apply, steps_same]

theorem add_steps_ne (x : Cell k) {i j : Fin k} (h : j ≠ i) (m : ℕ) :
    (x + steps i m) j = x j := by
  rw [Pi.add_apply, steps_ne h, add_zero]

theorem sub_steps_same (x : Cell k) (i : Fin k) (m : ℕ) : (x - steps i m) i = x i - m := by
  rw [Pi.sub_apply, steps_same]

theorem sub_steps_ne (x : Cell k) {i j : Fin k} (h : j ≠ i) (m : ℕ) :
    (x - steps i m) j = x j := by
  rw [Pi.sub_apply, steps_ne h, sub_zero]

/-- The sum of `δ` over the `n` faces before `x` on a line in the direction `e`. -/
def lineSum (δ : Cell k → Fin k → A) (e : Fin k) (n : ℕ) (x : Cell k) : A :=
  ∑ m ∈ Finset.range n, δ (x - steps e (m + 1)) e

theorem lineSum_step (δ : Cell k → Fin k → A) (e : Fin k) (n : ℕ) (x : Cell k) :
    lineSum δ e (n + 1) (x + dir e) = lineSum δ e n x + δ x e := by
  unfold lineSum
  rw [Finset.sum_range_succ']
  have h₀ : x + dir e - steps e (0 + 1) = x := by
    rw [steps_succ, steps_zero, zero_add, add_sub_cancel_right]
  have h₁ : ∀ m : ℕ, x + dir e - steps e (m + 1 + 1) = x - steps e (m + 1) := by
    intro m
    rw [steps_succ e (m + 1), add_sub_add_right_eq_sub]
  rw [h₀]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [h₁ m]

/-- A step in another direction: the sum telescopes. -/
theorem lineSum_side {δ : Cell k → Fin k → A} (hδ : Closed δ) (e i : Fin k) (n : ℕ) (x : Cell k) :
    lineSum δ e n (x + dir i) - lineSum δ e n x = δ x i - δ (x - steps e n) i := by
  unfold lineSum
  rw [← Finset.sum_sub_distrib]
  have h₁ : ∀ m : ℕ, δ (x + dir i - steps e (m + 1)) e - δ (x - steps e (m + 1)) e =
      δ (x - steps e m) i - δ (x - steps e (m + 1)) i := by
    intro m
    have h := hδ (x - steps e (m + 1)) e i
    have e₁ : x - steps e (m + 1) + dir e = x - steps e m := by
      rw [steps_succ, sub_add_eq_sub_sub, sub_add_cancel]
    have e₂ : x - steps e (m + 1) + dir i = x + dir i - steps e (m + 1) := by
      rw [sub_add_eq_add_sub]
    rw [e₁, e₂] at h
    exact sub_eq_sub_iff_add_eq_add.2 ((add_comm _ _).trans (h.symm.trans (add_comm _ _)))
  refine (Finset.sum_congr rfl fun m _ ↦ h₁ m).trans ?_
  refine (Finset.sum_range_sub' (fun m : ℕ ↦ δ (x - steps e m) i) n).trans ?_
  rw [steps_zero, sub_zero x]

/-- Two differences with the same change. -/
theorem sub_eq_of_step {a b c d : A} (h : b - a = d - c) : a - c = b - d := by
  rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub b a, h, neg_sub]

/-- **The difference equation has a solution.** -/
theorem exists_solution [Nontrivial (Fin k)] {δ : Cell k → Fin k → A} (hδ : Closed δ)
    (hfin : {p : Cell k × Fin k | δ p.1 p.2 ≠ 0}.Finite) :
    ∃ f : Cell k → A, (Function.support f).Finite ∧ diff f = δ := by
  obtain ⟨e, i₀, hei⟩ := exists_pair_ne (Fin k)
  obtain ⟨R, _, hR⟩ := exists_bound (hfin.image Prod.fst)
  have hzero : ∀ (y : Cell k) (i j : Fin k), R ≤ |y j| → δ y i = 0 := by
    intro y i j hj
    by_contra hne
    exact absurd (hR y ⟨(y, i), hne, rfl⟩ j) (not_lt.2 hj)
  -- far to the left all terms are zero, so the number of terms does not matter
  have hleft : ∀ (y : Cell k) (i : Fin k), y e ≤ -R → δ y i = 0 := fun y i hy ↦
    hzero y i e (le_abs.2 (Or.inr (by omega)))
  obtain ⟨N, hN⟩ : ∃ N : Cell k → ℕ, ∀ x, N x = (x e + R).toNat := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Cell k → A, ∀ x, f x = lineSum δ e (N x) x := ⟨_, fun _ ↦ rfl⟩
  have hstable : ∀ x n, N x ≤ n → lineSum δ e n x = f x := by
    intro x n hn
    induction n, hn using Nat.le_induction with
    | base => exact (hf x).symm
    | succ n hn ih =>
      have h₁ : δ (x - steps e (n + 1)) e = 0 := by
        refine hleft _ e ?_
        have h₂ := hN x
        rw [sub_steps_same, Nat.cast_add, Nat.cast_one]
        omega
      rw [← ih]
      unfold lineSum
      rw [Finset.sum_range_succ, h₁, add_zero]
  have hdiff : ∀ x i, f (x + dir i) - f x = δ x i := by
    intro x i
    by_cases hi : i = e
    · rw [hi]
      have hle : N (x + dir e) ≤ N x + 1 := by
        rw [hN, hN, dir_same]
        omega
      rw [← hstable (x + dir e) (N x + 1) hle, lineSum_step, hstable x (N x) le_rfl,
        add_sub_cancel_left]
    · have hle : N (x + dir i) = N x := by
        rw [hN, hN, dir_ne x (Ne.symm hi)]
      have h₁ : δ (x - steps e (N x)) i = 0 := by
        refine hleft _ i ?_
        have h₂ := hN x
        rw [sub_steps_same]
        omega
      rw [← hstable (x + dir i) (N x) hle.le, ← hstable x (N x) le_rfl, lineSum_side hδ, h₁,
        sub_zero]
  refine ⟨f, ?_, funext fun x ↦ funext fun i ↦ hdiff x i⟩
  -- the support
  have hside : ∀ (x : Cell k) (l : Fin k), l ≠ e → R ≤ |x l| → f x = 0 := by
    intro x l hl hx
    rw [hf]
    unfold lineSum
    refine Finset.sum_eq_zero fun m _ ↦ hzero _ e l ?_
    rw [sub_steps_ne x hl]
    exact hx
  have hsupp : ∀ x, f x ≠ 0 → ∀ j, |x j| < R := by
    intro x hx j
    by_contra hj
    have hj' : R ≤ |x j| := not_lt.1 hj
    by_cases hje : j = e
    · rw [hje] at hj'
      rcases le_abs.1 hj' with _ | h
      · -- far to the right: go along the direction `i₀`
        have h₁ : ∀ m : ℕ, f (x + steps i₀ m) = f x := by
          intro m
          induction m with
          | zero => rw [steps_zero, add_zero]
          | succ m ih =>
            rw [← ih, steps_succ, ← add_assoc]
            refine sub_eq_zero.1 ((hdiff (x + steps i₀ m) i₀).trans (hzero _ i₀ e ?_))
            rw [add_steps_ne x hei]
            exact hj'
        refine hx ((h₁ (R - x i₀).toNat).symm.trans (hside _ i₀ hei.symm ?_))
        rw [add_steps_same]
        exact le_abs.2 (Or.inl (by omega))
      · -- far to the left there is no term
        refine hx ?_
        have h₁ : N x = 0 := by
          rw [hN]
          omega
        rw [hf, h₁]
        exact Finset.sum_range_zero _
    · exact hx (hside x j hje hj')
  refine (Set.finite_Icc (fun _ ↦ -R : Cell k) (fun _ ↦ R)).subset fun x hx ↦ ?_
  have hx' := hsupp x hx
  exact ⟨fun j ↦ (abs_lt.1 (hx' j)).1.le, fun j ↦ (abs_lt.1 (hx' j)).2.le⟩

/-- There are cells outside each finite set. -/
theorem exists_far [Nontrivial (Fin k)] {s : Set (Cell k)} (hs : s.Finite) : ∃ x, x ∉ s := by
  obtain ⟨R, _, hR⟩ := exists_bound hs
  obtain ⟨j, _, _⟩ := exists_pair_ne (Fin k)
  refine ⟨fun _ ↦ R, fun h ↦ ?_⟩
  have h₁ : |R| < R := hR _ h j
  exact absurd (le_abs_self R) (not_le.2 h₁)

/-- The solution is unique. -/
theorem eq_of_diff [Nontrivial (Fin k)] {f f' : Cell k → A} (hf : (Function.support f).Finite)
    (hf' : (Function.support f').Finite) (h : diff f = diff f') : f = f' := by
  have h₁ : ∀ x i, f x - f' x = f (x + dir i) - f' (x + dir i) := by
    intro x i
    have h₂ : f (x + dir i) - f x = f' (x + dir i) - f' x := congrFun (congrFun h x) i
    exact sub_eq_of_step h₂
  obtain ⟨x₀, hx₀⟩ := exists_far (hf.union hf')
  have h₃ : f x₀ - f' x₀ = 0 := by
    have h₄ : f x₀ = 0 := by
      by_contra hne
      exact hx₀ (Or.inl hne)
    have h₅ : f' x₀ = 0 := by
      by_contra hne
      exact hx₀ (Or.inr hne)
    rw [h₄, h₅, sub_zero]
  funext x
  exact sub_eq_zero.1 ((const (f := fun x ↦ f x - f' x) h₁ x x₀).trans h₃)

theorem solve_spec {δ : Cell k → Fin k → A}
    (h : ∃ f : Cell k → A, (Function.support f).Finite ∧ diff f = δ) :
    (Function.support (solve δ)).Finite ∧ diff (solve δ) = δ := by
  have e : solve δ = h.choose := by
    unfold solve
    exact dif_pos h
  rw [e]
  exact h.choose_spec

end Equation

/-! ## The contribution of a finite wall -/

section Part

variable {A : Type} [AddCommGroup A] {S w w' : Set (Piece k)} {f : Cell k → A}

theorem finite_faces (hw : w.Finite) :
    {p : Cell k × Fin k | Piece.face p.1 p.2 ∈ w}.Finite := by
  refine Set.Finite.preimage (f := fun p : Cell k × Fin k ↦ Piece.face p.1 p.2) ?_ hw
  intro p _ q _ h
  have h' : Piece.face p.1 p.2 = Piece.face q.1 q.2 := h
  obtain ⟨h₁, h₂⟩ := Piece.face.inj h'
  exact Prod.ext h₁ h₂

theorem part_spec [Nontrivial (Fin k)] (hw : IsWall S w) (hwf : w.Finite)
    (hf : ∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) :
    (Function.support (part w f)).Finite ∧ diff (part w f) = cut w (diff f) := by
  change (Function.support (solve (cut w (diff f)))).Finite ∧
    diff (solve (cut w (diff f))) = cut w (diff f)
  refine solve_spec (exists_solution (closed_cut hw (closed_diff f) fun x i h ↦ ?_) ?_)
  · exact sub_eq_zero.2 (hf x i h).symm
  · refine (finite_faces hwf).subset fun p hp ↦ ?_
    by_contra hn
    exact hp (cut_of_notMem hn)

theorem part_step [Nontrivial (Fin k)] (hw : IsWall S w) (hwf : w.Finite)
    (hf : ∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) {x : Cell k} {i : Fin k}
    (h : Piece.face x i ∉ w) : part w f x = part w f (x + dir i) := by
  have h₁ : part w f (x + dir i) - part w f x = cut w (diff f) x i :=
    congrFun (congrFun (part_spec hw hwf hf).2 x) i
  rw [cut_of_notMem (δ := diff f) h] at h₁
  exact (sub_eq_zero.1 h₁).symm

theorem part_step_mem [Nontrivial (Fin k)] (hw : IsWall S w) (hwf : w.Finite)
    (hf : ∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) {x : Cell k} {i : Fin k}
    (h : Piece.face x i ∈ w) : part w f (x + dir i) - part w f x = f (x + dir i) - f x := by
  have h₁ : part w f (x + dir i) - part w f x = cut w (diff f) x i :=
    congrFun (congrFun (part_spec hw hwf hf).2 x) i
  rw [cut_of_mem (δ := diff f) h] at h₁
  exact h₁

/-- Near its wall, `part w f` is `f` up to a constant. -/
theorem sub_part [Nontrivial (Fin k)] (hw : IsWall S w) (hwf : w.Finite)
    (hf : ∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) :
    ∀ x ∈ near w, ∀ y ∈ near w, f x - part w f x = f y - part w f y := by
  refine const_near (f := fun x ↦ f x - part w f x) hw fun x i v hv hvw ↦ ?_
  by_cases h : Piece.face x i ∈ w
  · exact sub_eq_of_step (part_step_mem hw hwf hf h).symm
  · rw [hf x i fun hS ↦ h (mem_wall hw hS hv hvw), part_step hw hwf hf h]

/-- Near another wall, `part w f` is constant. -/
theorem part_near [Nontrivial (Fin k)] (hw : IsWall S w) (hwf : w.Finite)
    (hf : ∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) (hw' : IsWall S w') (hne : w' ≠ w) :
    ∀ x ∈ near w', ∀ y ∈ near w', part w f x = part w f y := by
  refine const_near hw' fun x i v hv hvw ↦ part_step hw hwf hf fun h ↦ ?_
  exact Set.disjoint_left.1 (wall_disjoint hw' hw hne) hvw ⟨_, h, hv⟩

/-- There are infinitely many cells near an infinite set of pieces. -/
theorem near_infinite (h : w.Infinite) : (near w).Infinite := by
  intro hn
  refine h (((hn.image Piece.cell).union ((hn.prod (Set.finite_univ (α := Fin k))).image
    fun p : Cell k × Fin k ↦ Piece.face p.1 p.2)).subset fun p hp ↦ ?_)
  cases p with
  | cell x => exact Or.inl ⟨x, near_cell hp, rfl⟩
  | face x i => exact Or.inr ⟨(x, i), Set.mk_mem_prod (near_face hp).1 (Set.mem_univ i), rfl⟩

/-- Near an infinite wall, `part w f` is zero. -/
theorem part_infinite [Nontrivial (Fin k)] (hw : IsWall S w) (hwf : w.Finite)
    (hf : ∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) (hw' : IsWall S w')
    (hinf : w'.Infinite) : ∀ x ∈ near w', part w f x = 0 := by
  intro x hx
  by_contra hne
  have hww : w' ≠ w := by
    intro e
    rw [e] at hinf
    exact hinf hwf
  refine near_infinite hinf ((part_spec hw hwf hf).1.subset fun y hy ↦ ?_)
  intro h₀
  exact hne ((part_near hw hwf hf hw' hww x hx y hy).trans h₀)

end Part

/-! ## The top cell -/

section Top

variable {S w : Set (Piece k)}

theorem vset_finite (hwf : w.Finite) : (vset w).Finite := by
  refine (hwf.biUnion fun p _ ↦ verts_finite p).subset fun v hv ↦ ?_
  obtain ⟨p, hp, hvp⟩ := hv
  exact Set.mem_biUnion hp hvp

theorem top_spec [Nontrivial (Fin k)] (hw : IsWall S w) (hwf : w.Finite) :
    top w ∈ vset w ∧ ∃ i : Fin k, ∀ v ∈ vset w, v i ≤ top w i := by
  have h : ∃ v ∈ vset w, ∃ i : Fin k, ∀ v' ∈ vset w, v' i ≤ v i := by
    obtain ⟨i, _, _⟩ := exists_pair_ne (Fin k)
    obtain ⟨p, hp⟩ := wall_nonempty hw
    obtain ⟨v, hv⟩ := verts_nonempty p
    obtain ⟨u, hu, hmax⟩ :=
      Set.exists_max_image (vset w) (fun v ↦ v i) (vset_finite hwf) ⟨v, p, hp, hv⟩
    exact ⟨u, hu, i, hmax⟩
  have e : top w = h.choose := by
    unfold top
    exact dif_pos h
  rw [e]
  exact h.choose_spec

theorem top_near [Nontrivial (Fin k)] (hw : IsWall S w) (hwf : w.Finite) : top w ∈ near w :=
  ⟨top w, (top_spec hw hwf).1, self_mem _⟩

theorem top_notMem [Nontrivial (Fin k)] (hw : IsWall S w) (hwf : w.Finite) :
    Piece.cell (top w) ∉ S := by
  intro h
  obtain ⟨hv, i, hi⟩ := top_spec hw hwf
  have h₁ : Piece.cell (top w) ∈ w := mem_wall hw h (self_mem _) hv
  have h₂ := hi (top w + dir i) ⟨_, h₁, (mem_face.1 (corner_mem _ i)).1⟩
  rw [dir_same] at h₂
  omega

theorem part_top [Nontrivial (Fin k)] {A : Type} [AddCommGroup A] {f : Cell k → A}
    (hw : IsWall S w) (hwf : w.Finite) (hf : ∀ x i, Piece.face x i ∉ S → f x = f (x + dir i)) :
    part w f (top w) = 0 := by
  obtain ⟨_, i, hi⟩ := top_spec hw hwf
  obtain ⟨j, hj⟩ := exists_ne i
  have hstep : ∀ m : ℕ, part w f (top w + steps j m) = part w f (top w) := by
    intro m
    induction m with
    | zero => rw [steps_zero, add_zero]
    | succ m ih =>
      rw [← ih, steps_succ, ← add_assoc]
      refine (part_step hw hwf hf fun h ↦ ?_).symm
      have h₁ := hi _ ⟨_, h, square_mem (top w + steps j m) hj⟩
      rw [dir_same, dir_ne _ hj.symm, add_steps_ne _ hj.symm] at h₁
      omega
  obtain ⟨R, _, hR⟩ := exists_bound (part_spec hw hwf hf).1
  rw [← hstep (R - top w j).toNat]
  by_contra hne
  have h₁ := (abs_lt.1 (hR _ hne j)).2
  rw [add_steps_same] at h₁
  omega

end Top

/-! ## One wall alone -/

section Walls

variable {g : Cell k → ℤ} {a : Cell k → Col} {w : Set (Piece k)}

theorem cell_mem_bad {x : Cell k} : Piece.cell x ∈ bad a ↔ ¬ Regular (a x) := Iff.rfl

theorem face_mem_bad {x : Cell k} {i : Fin k} :
    Piece.face x i ∈ bad a ↔ a x ≠ a (x + dir i) := Iff.rfl

theorem eq_of_notMem_bad (x : Cell k) (i : Fin k) (h : Piece.face x i ∉ bad a) :
    a x = a (x + dir i) := by
  by_contra hne
  exact h (face_mem_bad.2 hne)

/-- Let `W` be a part of the bad pieces of `a` that contains with each piece all bad pieces that
meet it, and let `F` agree with `a` near `W` and change only across faces in `W`.  If `F` is regular
at one cell away from `W`, or if there is a cell near `W`, then the bad pieces of `F` are those in
`W`, and away from `W` all columns of `F` are regular. -/
theorem bad_eq {W : Set (Piece k)} {F : Cell k → Col} (hsub : W ⊆ bad a)
    (hsat : ∀ p ∈ bad a, ∀ v ∈ p.verts, v ∈ vset W → p ∈ W) (hF : ∀ x ∈ near W, F x = a x)
    (hstep : ∀ x i, Piece.face x i ∉ W → F x = F (x + dir i)) {x₀ : Cell k}
    (hx₀ : x₀ ∈ near W ∨ Regular (F x₀)) :
    bad F = W ∧ ∀ x, x ∈ near W ∨ Regular (F x) := by
  -- at the edge of the region near `W` the columns are regular
  have hedge : ∀ x y v : Cell k, v ∈ (Piece.cell x).verts → v ∈ (Piece.cell y).verts →
      x ∈ near W → y ∉ near W → Regular (F x) := by
    intro x y v hvx hvy hx hy
    rw [hF x hx]
    by_contra hr
    obtain ⟨u, hu, hux⟩ := hx
    exact hy ⟨v, ⟨_, hsat _ (cell_mem_bad.2 hr) u hux hu, hvx⟩, hvy⟩
  have hQ : ∀ x, x ∈ near W ∨ Regular (F x) := by
    have h₁ : ∀ (x : Cell k) (i : Fin k), (x ∈ near W ∨ Regular (F x)) =
        (x + dir i ∈ near W ∨ Regular (F (x + dir i))) := by
      intro x i
      obtain ⟨hv, hv'⟩ := mem_face.1 (corner_mem x i)
      refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · by_cases hy : x + dir i ∈ near W
        · exact Or.inl hy
        · refine Or.inr ?_
          rw [← hstep x i fun h' ↦ hy (near_face h').2]
          exact h.elim (fun hx ↦ hedge _ _ _ hv hv' hx hy) id
      · by_cases hy : x ∈ near W
        · exact Or.inl hy
        · refine Or.inr ?_
          rw [hstep x i fun h' ↦ hy (near_face h').1]
          exact h.elim (fun hx ↦ hedge _ _ _ hv' hv hx hy) id
    intro x
    have h₂ := const (f := fun x ↦ (x ∈ near W ∨ Regular (F x))) h₁ x₀ x
    exact cast h₂ hx₀
  refine ⟨?_, hQ⟩
  ext p
  cases p with
  | cell x =>
    constructor
    · intro h
      have hr : ¬ Regular (F x) := cell_mem_bad.1 h
      have hx : x ∈ near W := (hQ x).resolve_right hr
      rw [hF x hx] at hr
      obtain ⟨u, hu, hux⟩ := hx
      exact hsat _ (cell_mem_bad.2 hr) u hux hu
    · intro h
      refine cell_mem_bad.2 ?_
      rw [hF x (near_cell h)]
      exact cell_mem_bad.1 (hsub h)
  | face x i =>
    constructor
    · intro h
      by_contra hn
      exact face_mem_bad.1 h (hstep x i hn)
    · intro h
      refine face_mem_bad.2 ?_
      rw [hF x (near_face h).1, hF _ (near_face h).2]
      exact face_mem_bad.1 (hsub h)

/-- A finite wall stands at one height. -/
theorem eq_level [Nontrivial (Fin k)] (hw : IsWall (bad a) w) (hwf : w.Finite) :
    ∀ x ∈ near w, a x = flat (level a w) + part w a x := by
  have h : ∃ t : ℤ, ∀ x ∈ near w, a x = flat t + part w a x := by
    have hr : Regular (a (top w)) := by
      by_contra hr
      exact top_notMem hw hwf (cell_mem_bad.2 hr)
    obtain ⟨t, ht⟩ := hr
    refine ⟨t, fun x hx ↦ ?_⟩
    have h₁ := sub_part hw hwf eq_of_notMem_bad x hx (top w) (top_near hw hwf)
    rw [part_top hw hwf eq_of_notMem_bad, sub_zero, ht] at h₁
    exact sub_eq_iff_eq_add.1 h₁
  have e : level a w = h.choose := by
    unfold level
    exact dif_pos h
  rw [e]
  exact h.choose_spec

theorem apply_top [Nontrivial (Fin k)] (hw : IsWall (bad a) w) (hwf : w.Finite) :
    a (top w) = flat (level a w) := by
  have h := eq_level hw hwf (top w) (top_near hw hwf)
  rw [part_top hw hwf eq_of_notMem_bad, add_zero] at h
  exact h

/-- Near a finite wall, `a` is the standard wall, shifted. -/
theorem eq_shift [Nontrivial (Fin k)] (hw : IsWall (bad a) w) (hwf : w.Finite) :
    ∀ x ∈ near w, a x = shift (level a w) (single a w x) := by
  intro x hx
  change a x = shift (level a w) (flat 0 + shift (-level a w) (part w a x))
  rw [shift_single]
  exact eq_level hw hwf x hx

/-- The wall `w` alone, at its own height. -/
theorem raised [Nontrivial (Fin k)] (hw : IsWall (bad a) w) (hwf : w.Finite) :
    bad (fun x ↦ flat (level a w) + part w a x) = w ∧
      ∀ x, x ∈ near w ∨ Regular (flat (level a w) + part w a x) := by
  refine bad_eq (a := a) (F := fun x ↦ flat (level a w) + part w a x) (x₀ := top w)
    (wall_subset hw) (fun p hp v hv hvw ↦ mem_wall hw hp hv hvw)
    (fun x hx ↦ (eq_level hw hwf x hx).symm) (fun x i h ↦ ?_) (Or.inl (top_near hw hwf))
  rw [part_step hw hwf eq_of_notMem_bad h]

theorem single_apply (x : Cell k) :
    single a w x = shift (-level a w) (flat (level a w) + part w a x) :=
  single_shift (level a w) (part w a x)

theorem bad_single [Nontrivial (Fin k)] (hw : IsWall (bad a) w) (hwf : w.Finite) :
    bad (single a w) = w := by
  have h := (raised hw hwf).1
  have h' : bad (single a w) = bad (fun x ↦ flat (level a w) + part w a x) := by
    ext p
    cases p with
    | cell x =>
      change ¬ Regular (single a w x) ↔ ¬ Regular (flat (level a w) + part w a x)
      rw [single_apply, regular_shift]
    | face x i =>
      change single a w x ≠ single a w (x + dir i) ↔
        flat (level a w) + part w a x ≠ flat (level a w) + part w a (x + dir i)
      rw [single_apply, single_apply]
      exact not_congr ⟨fun e ↦ shift_injective _ e, fun e ↦ congrArg (shift (-level a w)) e⟩
  exact h'.trans h

theorem standard_single [Nontrivial (Fin k)] (ha : IsConfig g a) (hw : IsWall (bad a) w)
    (hwf : w.Finite) : IsStandard (single a w) where
  config :=
    { column := by
        intro x
        rw [single_apply]
        refine column_shift _ ?_
        rcases (raised hw hwf).2 x with h | h
        · rw [← eq_level hw hwf x h]
          exact ha.column x
        · exact column_of_regular h
      finite := by
        refine (part_spec hw hwf eq_of_notMem_bad).1.subset fun x hx ↦ ?_
        intro h₀
        refine hx ?_
        change flat 0 + shift (-level a w) (part w a x) = flat 0
        rw [h₀, shift_zero, add_zero] }
  wall := by
    rw [bad_single hw hwf]
    exact wall_restrict (wall_subset hw) hw (Set.Subset.refl w)

/-! ## The base -/

theorem mem_finWalls (h : FewWalls a) : w ∈ finWalls a ↔ IsWall (bad a) w ∧ w.Finite := by
  have e : finWalls a = Set.Finite.toFinset h := by
    unfold finWalls
    exact dif_pos h
  rw [e]
  exact Set.Finite.mem_toFinset h

/-- The pieces of the infinite walls. -/
def infinitePart (a : Cell k → Col) : Set (Piece k) :=
  {p | ∃ w, IsWall (bad a) w ∧ w.Infinite ∧ p ∈ w}

theorem near_infinitePart {x : Cell k} (hx : x ∈ near (infinitePart a)) :
    ∃ w, IsWall (bad a) w ∧ w.Infinite ∧ x ∈ near w := by
  obtain ⟨v, ⟨p, ⟨w, hw, hinf, hp⟩, hvp⟩, hvx⟩ := hx
  exact ⟨w, hw, hinf, v, ⟨p, hp, hvp⟩, hvx⟩

/-- Near the infinite walls, `a` is its base. -/
theorem eq_rest [Nontrivial (Fin k)] (hfew : FewWalls a) (hw : IsWall (bad a) w)
    (hinf : w.Infinite) : ∀ x ∈ near w, a x = rest a x := by
  intro x hx
  have h : ∑ w' ∈ finWalls a, part w' a x = 0 := by
    refine Finset.sum_eq_zero fun w' hw' ↦ ?_
    obtain ⟨h₁, h₂⟩ := (mem_finWalls hfew).1 hw'
    exact part_infinite h₁ h₂ eq_of_notMem_bad hw hinf x hx
  change a x = a x - ∑ w' ∈ finWalls a, part w' a x
  rw [h, sub_zero]

/-- The base changes only across the faces of the infinite walls. -/
theorem rest_step [Nontrivial (Fin k)] (hfew : FewWalls a) (x : Cell k) (i : Fin k)
    (h : Piece.face x i ∉ infinitePart a) : rest a x = rest a (x + dir i) := by
  change a x - ∑ w ∈ finWalls a, part w a x = a (x + dir i) - ∑ w ∈ finWalls a, part w a (x + dir i)
  have hsum : ∑ w ∈ finWalls a, part w a (x + dir i) - ∑ w ∈ finWalls a, part w a x =
      a (x + dir i) - a x := by
    rw [← Finset.sum_sub_distrib]
    by_cases hb : Piece.face x i ∈ bad a
    · obtain ⟨w₁, hw₁, hp⟩ := exists_wall hb
      have hfin : w₁.Finite := by
        by_contra hinf
        exact h ⟨w₁, hw₁, hinf, hp⟩
      rw [Finset.sum_eq_single w₁]
      · exact part_step_mem hw₁ hfin eq_of_notMem_bad hp
      · intro w hw hne
        obtain ⟨h₁, h₂⟩ := (mem_finWalls hfew).1 hw
        refine sub_eq_zero.2 (part_step h₁ h₂ eq_of_notMem_bad fun hp' ↦ hne ?_).symm
        exact (eq_class h₁ hp').trans (eq_class hw₁ hp).symm
      · intro hn
        exact absurd ((mem_finWalls hfew).2 ⟨hw₁, hfin⟩) hn
    · rw [← eq_of_notMem_bad x i hb, sub_self]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      obtain ⟨h₁, h₂⟩ := (mem_finWalls hfew).1 hw
      exact sub_eq_zero.2
        (part_step h₁ h₂ eq_of_notMem_bad fun hp ↦ hb (wall_subset h₁ hp)).symm
  exact sub_eq_of_step hsum.symm

/-- The cells at which the base is not known to be the ground state. -/
theorem exists_exceptions [Nontrivial (Fin k)] (ha : IsConfig g a) (hfew : FewWalls a) :
    ∃ s : Set (Cell k), s.Finite ∧ ∀ x, x ∉ s → rest a x = flat (g x) := by
  refine ⟨{x | a x ≠ flat (g x)} ∪
    (⋃ w ∈ (finWalls a : Set (Set (Piece k))), Function.support (part w a)),
    ha.finite.union ?_, fun x hx ↦ ?_⟩
  · refine (finWalls a).finite_toSet.biUnion fun w hw ↦ ?_
    obtain ⟨h₁, h₂⟩ := (mem_finWalls hfew).1 (Finset.mem_coe.1 hw)
    exact (part_spec h₁ h₂ eq_of_notMem_bad).1
  · have h₁ : a x = flat (g x) := by
      by_contra hne
      exact hx (Or.inl hne)
    have h₂ : ∑ w ∈ finWalls a, part w a x = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      by_contra hne
      exact hx (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hw) hne))
    change a x - ∑ w ∈ finWalls a, part w a x = flat (g x)
    rw [h₂, sub_zero, h₁]

theorem bad_rest [Nontrivial (Fin k)] (ha : IsConfig g a) (hfew : FewWalls a) :
    bad (rest a) = infinitePart a ∧ ∀ x, x ∈ near (infinitePart a) ∨ Regular (rest a x) := by
  obtain ⟨s, hs, hsg⟩ := exists_exceptions ha hfew
  obtain ⟨x₀, hx₀⟩ := exists_far hs
  refine bad_eq (a := a) (F := rest a) (x₀ := x₀) ?_ ?_ (fun x hx ↦ ?_) (rest_step hfew)
    (Or.inr ⟨g x₀, hsg x₀ hx₀⟩)
  · rintro p ⟨w, hw, _, hp⟩
    exact wall_subset hw hp
  · rintro p hp v hv ⟨q, ⟨w, hw, hinf, hq⟩, hvq⟩
    exact ⟨w, hw, hinf, mem_wall hw hp hv ⟨q, hq, hvq⟩⟩
  · obtain ⟨w, hw, hinf, hxw⟩ := near_infinitePart hx
    exact (eq_rest hfew hw hinf x hxw).symm

theorem config_rest [Nontrivial (Fin k)] (ha : IsConfig g a) (hfew : FewWalls a) :
    IsConfig g (rest a) where
  column := by
    intro x
    rcases (bad_rest ha hfew).2 x with h | h
    · obtain ⟨w, hw, hinf, hxw⟩ := near_infinitePart h
      rw [← eq_rest hfew hw hinf x hxw]
      exact ha.column x
    · exact column_of_regular h
  finite := by
    obtain ⟨s, hs, hsg⟩ := exists_exceptions ha hfew
    refine hs.subset fun x hx ↦ ?_
    by_contra hn
    exact hx (hsg x hn)

/-- The walls of the base are the infinite walls. -/
theorem wall_rest [Nontrivial (Fin k)] (ha : IsConfig g a) (hfew : FewWalls a) :
    IsWall (bad (rest a)) w ↔ IsWall (bad a) w ∧ w.Infinite := by
  rw [(bad_rest ha hfew).1]
  have hsub : infinitePart a ⊆ bad a := by
    rintro p ⟨w', hw', _, hp⟩
    exact wall_subset hw' hp
  have h₁ : ∀ w', IsWall (bad a) w' → w'.Infinite → IsWall (infinitePart a) w' :=
    fun w' hw' hinf ↦ wall_restrict hsub hw' fun p hp ↦ ⟨w', hw', hinf, hp⟩
  constructor
  · intro hw
    obtain ⟨p, hp⟩ := wall_nonempty hw
    obtain ⟨w', hw', hinf, hp'⟩ := wall_subset hw hp
    have e : w = w' := (eq_class hw hp).trans (eq_class (h₁ w' hw' hinf) hp').symm
    rw [e]
    exact ⟨hw', hinf⟩
  · rintro ⟨hw, hinf⟩
    exact h₁ w hw hinf

/-! ## The flat ground state -/

theorem bad_finite (ha : IsConfig 0 a) : (bad a).Finite := by
  have hT : {x | a x ≠ flat 0}.Finite := ha.finite
  refine (((hT.image Piece.cell).union ((hT.prod (Set.finite_univ (α := Fin k))).image
    fun p : Cell k × Fin k ↦ Piece.face p.1 p.2)).union
      ((hT.prod (Set.finite_univ (α := Fin k))).image
        fun p : Cell k × Fin k ↦ Piece.face (p.1 - dir p.2) p.2)).subset fun p hp ↦ ?_
  cases p with
  | cell x =>
    have hx : a x ≠ flat 0 := fun e ↦ cell_mem_bad.1 hp ⟨0, e⟩
    exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
  | face x i =>
    by_cases hx : a x = flat 0
    · have hy : a (x + dir i) ≠ flat 0 := fun e ↦ face_mem_bad.1 hp (hx.trans e.symm)
      refine Or.inr ⟨(x + dir i, i), Set.mk_mem_prod hy (Set.mem_univ i), ?_⟩
      change Piece.face (x + dir i - dir i) i = Piece.face x i
      rw [add_sub_cancel_right]
    · exact Or.inl (Or.inr ⟨(x, i), Set.mk_mem_prod hx (Set.mem_univ i), rfl⟩)

theorem tame_zero : Tame (0 : Cell k → ℤ) := fun _ ha ↦
  (bad_finite ha).finite_subsets.subset fun _ hw ↦ wall_subset hw.1

theorem rest_zero [Nontrivial (Fin k)] (ha : IsConfig 0 a) : rest a = fun _ ↦ flat 0 := by
  have hfew : FewWalls a := tame_zero a ha
  have hbad : ∀ p, p ∉ bad (rest a) := by
    intro p hp
    obtain ⟨w, hw, _⟩ := exists_wall hp
    obtain ⟨h₁, h₂⟩ := (wall_rest ha hfew).1 hw
    exact h₂ ((bad_finite ha).subset (wall_subset h₁))
  obtain ⟨s, hs, hsg⟩ := exists_exceptions ha hfew
  obtain ⟨x₀, hx₀⟩ := exists_far hs
  funext x
  exact (const (fun y i ↦ eq_of_notMem_bad y i (hbad _)) x x₀).trans (hsg x₀ hx₀)

end Walls

/-- **The first part.**  All statements that the other two parts use. -/
theorem facts [Nontrivial (Fin k)] : Facts k where
  flat_inj := flat_inj
  column_flat := column_flat
  shift_flat := shift_flat
  mem_face := mem_face
  square := square
  near_cell := near_cell
  near_face := near_face
  const := const
  subset := wall_subset
  nonempty := wall_nonempty
  mem_wall := mem_wall
  exists_wall := exists_wall
  disjoint := wall_disjoint
  const_near := const_near
  closed_diff := closed_diff
  closed_cut := closed_cut
  part_finite := fun hw hwf hf ↦ (part_spec hw hwf hf).1
  diff_part := fun hw hwf hf ↦ (part_spec hw hwf hf).2
  eq_of_diff := eq_of_diff
  sub_part := sub_part
  part_near := part_near
  part_infinite := part_infinite
  top_near := top_near
  top_notMem := top_notMem
  part_top := part_top
  mem_finWalls := mem_finWalls
  eq_level := fun _ hw hwf ↦ eq_level hw hwf
  apply_top := fun _ hw hwf ↦ apply_top hw hwf
  eq_shift := fun _ hw hwf ↦ eq_shift hw hwf
  standard_single := standard_single
  bad_single := fun _ hw hwf ↦ bad_single hw hwf
  config_rest := config_rest
  wall_rest := wall_rest
  eq_rest := fun _ hfew hw hinf ↦ eq_rest hfew hw hinf
  tame_zero := tame_zero
  rest_zero := rest_zero

end ColdIsing.Walls.Decompose
