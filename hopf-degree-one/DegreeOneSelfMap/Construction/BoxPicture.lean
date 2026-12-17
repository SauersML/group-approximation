/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Cells
public import DegreeOneSelfMap.Construction.ConvexMaps

/-!
# The complex of a finite presentation as a union of boxes in `ℝ⁵`

The pieces of the complex of a finite presentation (`Cells.piece`) are matched with boxes in `ℝ⁵`
that meet each other in the same way.  By `ConvexMaps` the two unions are homotopy equivalent
(`Cells.exists_boxes`).  The dimension five does not depend on the presentation.

The coordinates of `ℝ⁵` are `x, y` (a picture of the wedge of circles), `u, v` (a plane that
contains the squares of all discs, side by side) and `h` (the depth in a disc).

**The wedge in the plane.**  All loops of the wedge meet in one point, and only few boxes in the
plane can do that with their ends alone.  Instead we let the two ends of each loop be large boxes
with the common corner `0`.  Let `m` be the number of letters and `M = 2 m`.  The box of the end
number `i` is `[0, i + 1] × [0, M - i]`, for `i = 0, …, M - 1`.  Its corner `(i + 1, M - i)` lies in
no other of these boxes.  The letter number `n` has the ends `a = 2 n` and `a + 1`.  Its loop leaves
the first box at the corner to the right, goes down by one, and comes back to the corner of the
second box.

**The discs.**  The disc number `n` has the square `[4 n - 1, 4 n + 1] × [-1, 1]` in the plane of
`u, v`.  So different discs do not meet.  The pieces of the wedge get a box in this plane that
contains all squares.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DegreeOneSelfMap.Construction.Cells

open ContinuousMap Triangulate

/-! ## Numbers -/

section Num

variable {I : Type} [Fintype I]

/-- The number of an element of a finite type, as a real number. -/
def num (i : I) : ℝ := ((Fintype.equivFin I i : ℕ) : ℝ)

theorem num_nonneg (i : I) : 0 ≤ num i := Nat.cast_nonneg _

theorem num_add_one_le (i : I) : num i + 1 ≤ Fintype.card I := by
  have h : (Fintype.equivFin I i : ℕ) + 1 ≤ Fintype.card I := (Fintype.equivFin I i).2
  unfold num
  exact_mod_cast h

theorem num_sep {i i' : I} (h : i ≠ i') : num i + 1 ≤ num i' ∨ num i' + 1 ≤ num i := by
  have h0 : (Fintype.equivFin I i : ℕ) ≠ (Fintype.equivFin I i' : ℕ) := fun h' ↦
    h ((Fintype.equivFin I).injective (Fin.ext h'))
  unfold num
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · left
    exact_mod_cast Nat.succ_le_of_lt h1
  · right
    exact_mod_cast Nat.succ_le_of_lt h1

end Num

theorem single_eq_single {I N : Type} [DecidableEq I] [Zero N] {i i' : I} {v v' : N}
    (h : (Pi.single i' v' : I → N) = Pi.single i v) (hv : v ≠ 0) : i' = i ∧ v' = v := by
  have h1 : (Pi.single i' v' : I → N) i = v :=
    (congrFun h i).trans (Pi.single_eq_same (M := fun _ : I ↦ N) i v)
  by_cases hi : i' = i
  · subst hi
    exact ⟨rfl, (Pi.single_eq_same (M := fun _ : I ↦ N) i' v').symm.trans h1⟩
  · exact absurd (h1.symm.trans (Pi.single_eq_of_ne (M := fun _ : I ↦ N) (Ne.symm hi) v')) hv

/-! ## The five segments of a letter and their boxes in the plane -/

/-- The point `(x, y)` lies on the segment number `i` of the triangle. -/
def OnArm : Fin 5 → ℝ → ℝ → Prop :=
  ![fun x y ↦ 0 ≤ x ∧ x ≤ 1 / 4 ∧ y = 0,
    fun x y ↦ 1 / 4 ≤ x ∧ x ≤ 1 / 2 ∧ y = 0,
    fun x y ↦ 0 ≤ y ∧ y ≤ 1 / 2 ∧ x = 1 / 2 - y / 2,
    fun x y ↦ 1 / 8 ≤ x ∧ x ≤ 1 / 4 ∧ y = 2 * x,
    fun x y ↦ 0 ≤ x ∧ x ≤ 1 / 8 ∧ y = 2 * x]

/-- The point `(x, y)` lies in the box that belongs to the segment number `i`, for the letter with
the ends `a` and `a + 1`. -/
def InBox (a M : ℝ) : Fin 5 → ℝ → ℝ → Prop :=
  ![fun x y ↦ 0 ≤ x ∧ x ≤ a + 1 ∧ 0 ≤ y ∧ y ≤ M - a,
    fun x y ↦ a + 1 ≤ x ∧ x ≤ a + 5 / 2 ∧ M - a ≤ y ∧ y ≤ M - a,
    fun x y ↦ a + 5 / 2 ≤ x ∧ x ≤ a + 5 / 2 ∧ M - a - 1 ≤ y ∧ y ≤ M - a,
    fun x y ↦ a + 2 ≤ x ∧ x ≤ a + 5 / 2 ∧ M - a - 1 ≤ y ∧ y ≤ M - a - 1,
    fun x y ↦ 0 ≤ x ∧ x ≤ a + 2 ∧ 0 ≤ y ∧ y ≤ M - a - 1]

theorem mem_segment_prod {a₁ a₂ b₁ b₂ : ℝ} {v : ℝ × ℝ} :
    v ∈ segment ℝ (a₁, a₂) (b₁, b₂) ↔ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      v.1 = (1 - θ) * a₁ + θ * b₁ ∧ v.2 = (1 - θ) * a₂ + θ * b₂ := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨θ, h0, h1, rfl, rfl⟩
  · rintro ⟨θ, h0, h1, h2, h3⟩
    exact ⟨θ, ⟨h0, h1⟩, Prod.ext h2.symm h3.symm⟩

theorem mem_segment_knot (i : Fin 5) (v : ℝ × ℝ) :
    v ∈ segment ℝ (knot i.castSucc) (knot i.succ) ↔ OnArm i v.1 v.2 := by
  have h0 : v ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) (1 / 4, 0) ↔ OnArm 0 v.1 v.2 := by
    rw [mem_segment_prod]
    constructor
    · rintro ⟨θ, h0, h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨4 * v.1, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h1 : v ∈ segment ℝ ((1 / 4 : ℝ), (0 : ℝ)) (1 / 2, 0) ↔ OnArm 1 v.1 v.2 := by
    rw [mem_segment_prod]
    constructor
    · rintro ⟨θ, h0, h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨4 * v.1 - 1, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h2 : v ∈ segment ℝ ((1 / 2 : ℝ), (0 : ℝ)) (1 / 4, 1 / 2) ↔ OnArm 2 v.1 v.2 := by
    rw [mem_segment_prod]
    constructor
    · rintro ⟨θ, h0, h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨2 * v.2, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h3 : v ∈ segment ℝ ((1 / 4 : ℝ), (1 / 2 : ℝ)) (1 / 8, 1 / 4) ↔ OnArm 3 v.1 v.2 := by
    rw [mem_segment_prod]
    constructor
    · rintro ⟨θ, h0, h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨2 - 8 * v.1, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h4 : v ∈ segment ℝ ((1 / 8 : ℝ), (1 / 4 : ℝ)) (0, 0) ↔ OnArm 4 v.1 v.2 := by
    rw [mem_segment_prod]
    constructor
    · rintro ⟨θ, h0, h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨1 - 8 * v.1, ?_, ?_, ?_, ?_⟩ <;> linarith
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

/-- From the triangle to the plane: a point of the plane that lies in the box of every segment
through `(x, y)`. -/
theorem exists_inBox {a M : ℝ} (ha : 0 ≤ a) (hM : a + 2 ≤ M) (x y : ℝ) :
    ∃ x' y', (x = 0 → y = 0 → x' = 0 ∧ y' = 0) ∧ ∀ i, OnArm i x y → InBox a M i x' y' := by
  by_cases hy : y = 0
  · rcases lt_trichotomy x (1 / 4) with hx | hx | hx
    · refine ⟨0, 0, fun _ _ ↦ ⟨rfl, rfl⟩, fun i ↦ ?_⟩
      fin_cases i <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨a + 1, M - a, fun h _ ↦ by linarith, fun i ↦ ?_⟩
      fin_cases i <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨a + 5 / 2, M - a, fun h _ ↦ by linarith, fun i ↦ ?_⟩
      fin_cases i <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · by_cases hxy : y = 2 * x
    · rcases lt_trichotomy x (1 / 8) with hx | hx | hx
      · refine ⟨0, 0, fun _ h ↦ absurd h hy, fun i ↦ ?_⟩
        fin_cases i <;> rintro ⟨h1, h2, h3⟩
        · exact absurd h3 hy
        · exact absurd h3 hy
        all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · refine ⟨a + 2, M - a - 1, fun _ h ↦ absurd h hy, fun i ↦ ?_⟩
        fin_cases i <;> rintro ⟨h1, h2, h3⟩
        · exact absurd h3 hy
        · exact absurd h3 hy
        all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · refine ⟨a + 5 / 2, M - a - 1, fun _ h ↦ absurd h hy, fun i ↦ ?_⟩
        fin_cases i <;> rintro ⟨h1, h2, h3⟩
        · exact absurd h3 hy
        · exact absurd h3 hy
        all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨a + 5 / 2, M - a, fun _ h ↦ absurd h hy, fun i ↦ ?_⟩
      fin_cases i <;> rintro ⟨h1, h2, h3⟩
      · exact absurd h3 hy
      · exact absurd h3 hy
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · exact absurd h3 hxy
      · exact absurd h3 hxy

/-- All boxes of a letter lie to the left of `a + 5/2` and below `M - a`. -/
theorem InBox.le {a M x y : ℝ} {i : Fin 5} (h : InBox a M i x y) :
    x ≤ a + 5 / 2 ∧ y ≤ M - a := by
  revert h
  fin_cases i <;> rintro ⟨h1, h2, h3, h4⟩ <;> constructor <;> linarith

theorem InBox.nonneg {a M x y : ℝ} (ha : 0 ≤ a) (hM : a + 2 ≤ M) {i : Fin 5}
    (h : InBox a M i x y) : 0 ≤ x ∧ 0 ≤ y := by
  revert h
  fin_cases i <;> rintro ⟨h1, h2, h3, h4⟩ <;> constructor <;> linarith

/-- The three boxes in the middle of a loop. -/
def InMiddle (a M x y : ℝ) : Prop := InBox a M 1 x y ∨ InBox a M 2 x y ∨ InBox a M 3 x y

theorem InMiddle.ge {a M x y : ℝ} (h : InMiddle a M x y) : a + 1 ≤ x ∧ M - a - 1 ≤ y := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> constructor <;> linarith

/-- From the plane to the triangle, for points in the middle of a loop. -/
theorem exists_onArm {a M x y : ℝ} (h : InMiddle a M x y) :
    ∃ x' y', ∀ i, InBox a M i x y → OnArm i x' y' := by
  by_cases h2 : InBox a M 2 x y
  · obtain ⟨h5, h6, h7, h8⟩ := h2
    by_cases hy : y = M - a
    · refine ⟨1 / 2, 0, fun i ↦ ?_⟩
      fin_cases i <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    · by_cases hy' : y = M - a - 1
      · refine ⟨1 / 4, 1 / 2, fun i ↦ ?_⟩
        fin_cases i <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
      · refine ⟨3 / 8, 1 / 4, fun i ↦ ?_⟩
        fin_cases i <;> rintro ⟨h1, h2, h3, h4⟩
        · exfalso
          linarith
        · exact absurd (le_antisymm h4 h3) hy
        · refine ⟨?_, ?_, ?_⟩ <;> linarith
        · exact absurd (le_antisymm h4 h3) hy'
        · exfalso
          linarith
  · rcases h with ⟨h5, h6, h7, h8⟩ | h | ⟨h5, h6, h7, h8⟩
    · by_cases hx : x = a + 1
      · refine ⟨1 / 4, 0, fun i ↦ ?_⟩
        fin_cases i <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
      · refine ⟨3 / 8, 0, fun i ↦ ?_⟩
        fin_cases i <;> intro h9
        · obtain ⟨h1, h2, h3, h4⟩ := h9
          exact absurd (le_antisymm h2 h5) hx
        · refine ⟨?_, ?_, ?_⟩ <;> linarith
        · exact absurd h9 h2
        · obtain ⟨h1, h2, h3, h4⟩ := h9
          exfalso
          linarith
        · obtain ⟨h1, h2, h3, h4⟩ := h9
          exfalso
          linarith
    · exact absurd h h2
    · by_cases hx : x = a + 2
      · refine ⟨1 / 8, 1 / 4, fun i ↦ ?_⟩
        fin_cases i <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
      · refine ⟨3 / 16, 3 / 8, fun i ↦ ?_⟩
        fin_cases i <;> intro h9
        · obtain ⟨h1, h2, h3, h4⟩ := h9
          exfalso
          linarith
        · obtain ⟨h1, h2, h3, h4⟩ := h9
          exfalso
          linarith
        · exact absurd h9 h2
        · refine ⟨?_, ?_, ?_⟩ <;> linarith
        · obtain ⟨h1, h2, h3, h4⟩ := h9
          exact absurd (le_antisymm h2 h5) hx

/-! ## The wedge and its picture in the plane -/

section Wedge

variable {S : Type} [Fintype S] [DecidableEq S]

omit [Fintype S] in
theorem mem_arm_some {s : S} {i : Fin 5} {X : S → ℝ × ℝ} :
    X ∈ arm (some (s, i)) ↔ ∃ v : ℝ × ℝ, OnArm i v.1 v.2 ∧ (Pi.single s v : S → ℝ × ℝ) = X := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, (mem_segment_knot i v).mp hv, h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v, (mem_segment_knot i v).mpr hv, h⟩

/-- The point `(x, y)` lies in the box of the piece `e` of the wedge. -/
def InArmBox : Arm S → ℝ → ℝ → Prop
  | none, x, y => 0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0
  | some (s, i), x, y => InBox (2 * num s) (2 * Fintype.card S) i x y

omit [DecidableEq S] in
theorem two_num_nonneg (s : S) : 0 ≤ 2 * num s := by
  linarith [num_nonneg s]

omit [DecidableEq S] in
theorem two_num_le (s : S) : 2 * num s + 2 ≤ 2 * Fintype.card S := by
  linarith [num_add_one_le s]

omit [DecidableEq S] in
theorem InArmBox.bounds {e : Arm S} {x y : ℝ} (h : InArmBox e x y) :
    0 ≤ x ∧ x ≤ 2 * Fintype.card S + 5 / 2 ∧ 0 ≤ y ∧ y ≤ 2 * Fintype.card S := by
  have h0 : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
  rcases e with _ | ⟨s, i⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, ?_, h3, ?_⟩ <;> linarith
  · have h1 := two_num_nonneg s
    have h2 := two_num_le s
    have h3 : InBox (2 * num s) (2 * Fintype.card S) i x y := h
    obtain ⟨h4, h5⟩ := h3.le
    obtain ⟨h6, h7⟩ := h3.nonneg h1 h2
    refine ⟨h6, ?_, h7, ?_⟩ <;> linarith

/-- From the wedge to the plane: a point that lies in the box of every piece through `X`. -/
theorem exists_inArmBox (X : S → ℝ × ℝ) : ∃ x y, ∀ e, X ∈ arm e → InArmBox e x y := by
  by_cases h0 : X = 0
  · refine ⟨0, 0, ?_⟩
    rintro (_ | ⟨s, i⟩) he
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    · obtain ⟨v, hv, hX⟩ := mem_arm_some.mp he
      have hv0 : v = 0 := by
        have h1 : (Pi.single s v : S → ℝ × ℝ) s = 0 := congrFun (hX.trans h0) s
        exact (Pi.single_eq_same (M := fun _ : S ↦ ℝ × ℝ) s v).symm.trans h1
      obtain ⟨x', y', h1, h2⟩ := exists_inBox (two_num_nonneg s) (two_num_le s) v.1 v.2
      obtain ⟨h3, h4⟩ := h1 (congrArg Prod.fst hv0) (congrArg Prod.snd hv0)
      have h5 := h2 i hv
      rw [h3, h4] at h5
      exact h5
  · by_cases h : ∃ (s : S) (i : Fin 5), X ∈ arm (some (s, i))
    · obtain ⟨s, i, hs⟩ := h
      obtain ⟨v, -, hX⟩ := mem_arm_some.mp hs
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact h0 (hX.symm.trans (Pi.single_zero s))
      obtain ⟨x', y', -, h2⟩ := exists_inBox (two_num_nonneg s) (two_num_le s) v.1 v.2
      refine ⟨x', y', ?_⟩
      rintro (_ | ⟨s', i'⟩) he
      · exact absurd he h0
      · obtain ⟨v', hv', hX'⟩ := mem_arm_some.mp he
        obtain ⟨rfl, rfl⟩ := single_eq_single (hX'.trans hX.symm) hv0
        exact h2 i' hv'
    · refine ⟨0, 0, ?_⟩
      rintro (_ | ⟨s, i⟩) he
      · exact absurd he h0
      · exact absurd ⟨s, i, he⟩ h

/-- From the plane to the wedge: a point that lies in every piece whose box contains `(x, y)`. -/
theorem exists_mem_arm (x y : ℝ) : ∃ X : S → ℝ × ℝ, ∀ e, InArmBox e x y → X ∈ arm e := by
  by_cases h : ∃ s : S, InMiddle (2 * num s) (2 * Fintype.card S) x y
  · obtain ⟨s, hs⟩ := h
    obtain ⟨x', y', h1⟩ := exists_onArm hs
    obtain ⟨h2, h3⟩ := hs.ge
    have h4 := two_num_nonneg s
    refine ⟨Pi.single s (x', y'), ?_⟩
    rintro (_ | ⟨s', i⟩) he
    · obtain ⟨h5, h6, h7, h8⟩ := he
      exfalso
      linarith
    · have he' : InBox (2 * num s') (2 * Fintype.card S) i x y := he
      obtain ⟨h5, h6⟩ := he'.le
      -- the middle of a loop meets no box of another letter
      have hss : s' = s := by
        by_contra hne
        rcases num_sep hne with h7 | h7 <;> linarith
      subst hss
      exact mem_arm_some.mpr ⟨(x', y'), h1 i he', rfl⟩
  · refine ⟨0, ?_⟩
    rintro (_ | ⟨s, i⟩) he
    · rfl
    · refine mem_arm_some.mpr ⟨(0, 0), ?_, Pi.single_zero s⟩
      have hne : ¬ InMiddle (2 * num s) (2 * Fintype.card S) x y := fun h' ↦ h ⟨s, h'⟩
      have he' : InBox (2 * num s) (2 * Fintype.card S) i x y := he
      clear he
      revert he'
      fin_cases i <;> intro he'
      · refine ⟨?_, ?_, ?_⟩ <;> norm_num
      · exact absurd (Or.inl he') hne
      · exact absurd (Or.inr (Or.inl he')) hne
      · exact absurd (Or.inr (Or.inr he')) hne
      · refine ⟨?_, ?_, ?_⟩ <;> norm_num

end Wedge

/-! ## Points of the pieces -/

section Points

variable {S R : Type} [Fintype R] [DecidableEq R]

theorem sum_single (r : R) (k : ℝ × (ℝ × ℝ)) :
    ∑ r', ((Pi.single r k : R → ℝ × (ℝ × ℝ)) r').1 = k.1 := by
  rw [Finset.sum_eq_single r]
  · rw [single_same]
  · intro r' _ h
    rw [single_ne h]
    rfl
  · intro h
    exact absurd (Finset.mem_univ r) h

omit [Fintype R] in
theorem join_injective {r r' : R} {s s' : ℝ} {x x' : S → ℝ × ℝ} {p p' : ℝ × ℝ}
    (h : join r' s' x' p' = join r s x p) (hs : s < 1) :
    r' = r ∧ s' = s ∧ p' = p ∧ s • x' = s • x := by
  have h1 : s' • x' = s • x := congrArg Prod.fst h
  have h2 : (Pi.single r' (1 - s', (1 - s') • p') : R → ℝ × (ℝ × ℝ)) =
      Pi.single r (1 - s, (1 - s) • p) := congrArg Prod.snd h
  have hs' : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  obtain ⟨hr, h3⟩ := single_eq_single h2 fun h0 ↦ hs' (congrArg Prod.fst h0)
  have h4 : 1 - s' = 1 - s := congrArg Prod.fst h3
  have h5 : (1 - s') • p' = (1 - s) • p := congrArg Prod.snd h3
  have h6 : s' = s := by linarith
  subst h6
  exact ⟨hr, rfl, smul_right_injective _ hs' h5, h1⟩

omit [Fintype R] in
theorem mem_plate {r : R} {z : Ambient S R} :
    z ∈ plate S r (Metric.closedBall 0 1) ↔
      ∃ p : ℝ × ℝ, ‖p‖ ≤ 1 ∧ z = ((0, Pi.single r (1, p)) : Ambient S R) := by
  constructor
  · rintro ⟨h1, ⟨a, p⟩, ⟨h2, h3⟩, h4⟩
    have h5 : a = 1 := h2
    refine ⟨p, mem_closedBall_zero_iff.mp h3, Prod.ext h1 ?_⟩
    rw [← h5]
    exact h4.symm
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rfl, (1, p), ⟨rfl, mem_closedBall_zero_iff.mpr hp⟩, rfl⟩

theorem abs_le_of_norm {p : ℝ × ℝ} (h : ‖p‖ ≤ 1) : -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_fst_le h)
  obtain ⟨h3, h4⟩ := abs_le.mp (abs_snd_le h)
  exact ⟨h1, h2, h3, h4⟩

theorem norm_le_of_abs {p : ℝ × ℝ} (h : -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) : ‖p‖ ≤ 1 :=
  norm_le_one (abs_le.mpr ⟨h.1, h.2.1⟩) (abs_le.mpr ⟨h.2.2.1, h.2.2.2⟩)

end Points

/-! ## The squares of the discs in the plane -/

section Squares

variable {R : Type} [Fintype R]

/-- The point `w` of the plane lies in the square of the disc number `r`. -/
def InSquare (r : R) (w : ℝ × ℝ) : Prop :=
  4 * num r - 1 ≤ w.1 ∧ w.1 ≤ 4 * num r + 1 ∧ -1 ≤ w.2 ∧ w.2 ≤ 1

/-- The point `p` of the square `‖p‖ ≤ 1`, moved to the square of the disc number `r`. -/
def put (r : R) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + 4 * num r, p.2)

/-- The point `w`, moved back. -/
def take (r : R) (w : ℝ × ℝ) : ℝ × ℝ := (w.1 - 4 * num r, w.2)

theorem take_put (r : R) (p : ℝ × ℝ) : take r (put r p) = p :=
  Prod.ext (add_sub_cancel_right p.1 (4 * num r)) rfl

theorem put_take (r : R) (w : ℝ × ℝ) : put r (take r w) = w :=
  Prod.ext (sub_add_cancel w.1 (4 * num r)) rfl

theorem inSquare_put (r : R) {p : ℝ × ℝ} (h : ‖p‖ ≤ 1) : InSquare r (put r p) := by
  obtain ⟨h1, h2, h3, h4⟩ := abs_le_of_norm h
  refine ⟨?_, ?_, h3, h4⟩
  · change 4 * num r - 1 ≤ p.1 + 4 * num r
    linarith
  · change p.1 + 4 * num r ≤ 4 * num r + 1
    linarith

theorem InSquare.norm_take {r : R} {w : ℝ × ℝ} (h : InSquare r w) : ‖take r w‖ ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine norm_le_of_abs ⟨?_, ?_, h3, h4⟩
  · change -1 ≤ w.1 - 4 * num r
    linarith
  · change w.1 - 4 * num r ≤ 1
    linarith

/-- Different squares do not meet. -/
theorem InSquare.eq {r r' : R} {w : ℝ × ℝ} (h : InSquare r w) (h' : InSquare r' w) : r = r' := by
  by_contra hne
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨h3, h4, -⟩ := h'
  rcases num_sep hne with h5 | h5 <;> linarith

/-- One box contains all squares. -/
theorem InSquare.bounds {r : R} {w : ℝ × ℝ} (h : InSquare r w) :
    -1 ≤ w.1 ∧ w.1 ≤ 4 * Fintype.card R + 1 ∧ -1 ≤ w.2 ∧ w.2 ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 := num_nonneg r
  have h6 := num_add_one_le r
  exact ⟨by linarith, by linarith, h3, h4⟩

end Squares

/-! ## The boxes in `ℝ⁵` -/

section Boxes

variable {S R : Type} [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]
  {rel : R → List (S × Bool)} (q : Sides rel)

/-- The point `w` of the plane lies in the box of the piece `k` of the boundary of a disc. -/
def InSide (k : q.K) (w : ℝ × ℝ) : Prop :=
  (q.lo k).1 + 4 * num (q.place k) ≤ w.1 ∧ w.1 ≤ (q.hi k).1 + 4 * num (q.place k) ∧
    (q.lo k).2 ≤ w.2 ∧ w.2 ≤ (q.hi k).2

omit [Fintype S] [DecidableEq R] in
theorem inSide_iff {k : q.K} {w : ℝ × ℝ} :
    InSide q k w ↔ take (q.place k) w ∈ Set.Icc (q.lo k) (q.hi k) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, h3⟩, ?_, h4⟩
    · change (q.lo k).1 ≤ w.1 - 4 * num (q.place k)
      linarith
    · change w.1 - 4 * num (q.place k) ≤ (q.hi k).1
      linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have h5 : (q.lo k).1 ≤ w.1 - 4 * num (q.place k) := h1
    have h6 : w.1 - 4 * num (q.place k) ≤ (q.hi k).1 := h3
    exact ⟨by linarith, by linarith, h2, h4⟩

omit [Fintype S] [DecidableEq R] in
theorem inSide_put {k : q.K} {p : ℝ × ℝ} (hp : p ∈ Set.Icc (q.lo k) (q.hi k)) :
    InSide q k (put (q.place k) p) := by
  rw [inSide_iff, take_put]
  exact hp

variable {q} in
omit [Fintype S] [DecidableEq R] in
theorem InSide.inSquare {k : q.K} {w : ℝ × ℝ} (h : InSide q k w) : InSquare (q.place k) w := by
  have h1 := inSquare_put (q.place k) (q.norm_eq k _ ((inSide_iff q).mp h)).le
  rwa [put_take] at h1

/-- The point with the coordinates `x, y, w, h` lies in the box of the piece `j`. -/
def InNameBox : Name q → ℝ → ℝ → ℝ × ℝ → ℝ → Prop
  | .inl e, x, y, w, h => InArmBox e x y ∧
      (-1 ≤ w.1 ∧ w.1 ≤ 4 * Fintype.card R + 1 ∧ -1 ≤ w.2 ∧ w.2 ≤ 1) ∧ 0 ≤ h ∧ h ≤ 0
  | .inr (.inl k), x, y, w, h => InArmBox (q.target k) x y ∧ InSide q k w ∧ 0 ≤ h ∧ h ≤ 1
  | .inr (.inr r), x, y, w, h =>
      (0 ≤ x ∧ x ≤ 2 * Fintype.card S + 5 / 2 ∧ 0 ≤ y ∧ y ≤ 2 * Fintype.card S) ∧
        InSquare r w ∧ 1 ≤ h ∧ h ≤ 1

/-- From the pieces to the boxes. -/
theorem exists_inNameBox (z : Ambient S R) :
    ∃ x y w h, ∀ j, z ∈ piece q j → InNameBox q j x y w h := by
  by_cases hinner : ∃ k, z ∈ inner q k
  · obtain ⟨k, s, x₀, p, h0, h1, hx, hp, rfl⟩ := hinner
    have hsum : ∑ r, ((join (q.place k) s x₀ p).2 r).1 = 1 - s :=
      sum_single (q.place k) (1 - s, (1 - s) • p)
    have hpn : InSquare (q.place k) (put (q.place k) p) :=
      inSquare_put (q.place k) (q.norm_eq k p hp).le
    have hs1 : s < 1 := by linarith
    rcases h0.eq_or_lt with hs | hs
    · -- the point lies in the flat middle of the disc
      obtain ⟨x, y, hxy⟩ := exists_inArmBox (bdry rel (q.place k) p)
      refine ⟨x, y, put (q.place k) p, 1, ?_⟩
      rintro (e | k' | r) hz
      · obtain ⟨-, h2, -⟩ := (hz : join (q.place k) s x₀ p ∈ flat e)
        rw [hsum] at h2
        exfalso
        linarith
      · obtain ⟨s', x', p', -, -, -, hp', h3⟩ := (hz : join (q.place k) s x₀ p ∈ inner q k')
        obtain ⟨h4, -, h5, -⟩ := join_injective h3.symm hs1
        rw [h5] at hp'
        have h6 := q.bdry_mem k' p hp'
        have h7 := inSide_put q hp'
        rw [h4] at h6 h7
        exact ⟨hxy _ h6, h7, zero_le_one, le_rfl⟩
      · obtain ⟨p', -, h3⟩ := mem_plate.mp (hz : join (q.place k) s x₀ p ∈ plate S r _)
        have h4 : join r 0 x₀ p' = join (q.place k) s x₀ p := by
          rw [h3, join_zero]
        obtain ⟨h5, -, -, -⟩ := join_injective h4 hs1
        rw [← h5] at hpn
        exact ⟨(hxy _ (q.bdry_mem k p hp)).bounds, by rw [← h5]; exact hpn, le_rfl, le_rfl⟩
    · -- the point lies above the point `x₀` of the wedge
      obtain ⟨x, y, hxy⟩ := exists_inArmBox x₀
      refine ⟨x, y, put (q.place k) p, 0, ?_⟩
      rintro (e | k' | r) hz
      · obtain ⟨-, -, x', hx', h3⟩ := (hz : join (q.place k) s x₀ p ∈ flat e)
        rw [hsum, sub_sub_cancel] at h3
        have h4 : x₀ = x' := smul_right_injective _ hs.ne' h3
        rw [← h4] at hx'
        exact ⟨hxy _ hx', hpn.bounds, le_rfl, le_rfl⟩
      · obtain ⟨s', x', p', -, -, hx', hp', h3⟩ := (hz : join (q.place k) s x₀ p ∈ inner q k')
        obtain ⟨h4, -, h5, h6⟩ := join_injective h3.symm hs1
        rw [h5] at hp'
        have h7 : x' = x₀ := smul_right_injective _ hs.ne' h6
        rw [h7] at hx'
        have h8 := inSide_put q hp'
        rw [h4] at h8
        exact ⟨hxy _ hx', h8, le_rfl, zero_le_one⟩
      · obtain ⟨p', -, h3⟩ := mem_plate.mp (hz : join (q.place k) s x₀ p ∈ plate S r _)
        have h4 : join r 0 x₀ p' = join (q.place k) s x₀ p := by
          rw [h3, join_zero]
        obtain ⟨-, h5, -, -⟩ := join_injective h4 hs1
        exact absurd h5 hs.ne
  · by_cases hplate : ∃ r : R, z ∈ plate S r (Metric.closedBall 0 1)
    · obtain ⟨r, hr⟩ := hplate
      obtain ⟨p, hp, rfl⟩ := mem_plate.mp hr
      have h0 : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
      refine ⟨0, 0, put r p, 1, ?_⟩
      rintro (e | k | r') hz
      · obtain ⟨-, h2, -⟩ := (hz : ((0, Pi.single r (1, p)) : Ambient S R) ∈ flat e)
        have h3 : ∑ r', ((Pi.single r (1, p) : R → ℝ × (ℝ × ℝ)) r').1 = 1 := sum_single r (1, p)
        have h4 : ∑ r', ((Pi.single r (1, p) : R → ℝ × (ℝ × ℝ)) r').1 ≤ 1 / 4 := h2
        rw [h3] at h4
        norm_num at h4
      · exact absurd ⟨k, hz⟩ hinner
      · obtain ⟨p', -, h3⟩ :=
          mem_plate.mp (hz : ((0, Pi.single r (1, p)) : Ambient S R) ∈ plate S r' _)
        have h4 : (Pi.single r' ((1 : ℝ), p') : R → ℝ × (ℝ × ℝ)) = Pi.single r (1, p) :=
          (congrArg Prod.snd h3).symm
        obtain ⟨h5, -⟩ := single_eq_single h4 fun h ↦ one_ne_zero (congrArg Prod.fst h)
        rw [h5]
        exact ⟨⟨le_rfl, by linarith, le_rfl, by linarith⟩, inSquare_put r hp, le_rfl, le_rfl⟩
    · -- the point lies only in thickened segments
      obtain ⟨x, y, hxy⟩ := exists_inArmBox ((1 - ∑ r, (z.2 r).1)⁻¹ • z.1)
      have h0 : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
      refine ⟨x, y, (0, 0), 0, ?_⟩
      rintro (e | k | r) hz
      · obtain ⟨-, h2, x', hx', h3⟩ := (hz : z ∈ flat e)
        have h4 : 0 < 1 - ∑ r, (z.2 r).1 := by linarith
        rw [h3, inv_smul_smul₀ h4.ne'] at hxy
        have h5 : (-1 : ℝ) ≤ 0 := by norm_num
        have h6 : (0 : ℝ) ≤ 4 * Fintype.card R + 1 := by linarith
        exact ⟨hxy _ hx', ⟨h5, h6, h5, zero_le_one⟩, le_rfl, le_rfl⟩
      · exact absurd ⟨k, hz⟩ hinner
      · exact absurd ⟨r, hz⟩ hplate

/-- From the boxes to the pieces. -/
theorem exists_mem_piece (x y : ℝ) (w : ℝ × ℝ) (h : ℝ) :
    ∃ z : Ambient S R, ∀ j, InNameBox q j x y w h → z ∈ piece q j := by
  obtain ⟨X, hX⟩ := exists_mem_arm (S := S) x y
  by_cases hh : h = 0
  · by_cases hk : ∃ k, InNameBox q (.inr (.inl k)) x y w h
    · -- one quarter of the way into the disc
      obtain ⟨k, -, hp, -⟩ := hk
      have hpk := q.norm_eq k _ ((inSide_iff q).mp hp)
      have hsum : ∑ r, ((join (q.place k) (3 / 4) X (take (q.place k) w)).2 r).1 = 1 - 3 / 4 :=
        sum_single (q.place k) (1 - 3 / 4, (1 - 3 / 4 : ℝ) • take (q.place k) w)
      refine ⟨join (q.place k) (3 / 4) X (take (q.place k) w), ?_⟩
      rintro (e | k' | r) hj
      · obtain ⟨h1, -, -⟩ := hj
        refine (⟨fun r ↦ ?_, ?_, X, hX e h1, ?_⟩ :
          join (q.place k) (3 / 4) X (take (q.place k) w) ∈ flat e)
        · by_cases hr : r = q.place k
          · subst hr
            have h2 : (join (q.place k) (3 / 4) X (take (q.place k) w)).2 (q.place k) =
                (1 - 3 / 4, (1 - 3 / 4 : ℝ) • take (q.place k) w) := single_same _ _
            rw [h2, norm_smul, hpk, mul_one, Real.norm_of_nonneg (by norm_num)]
          · have h2 : (join (q.place k) (3 / 4) X (take (q.place k) w)).2 r = 0 := single_ne hr _
            rw [h2]
            exact norm_zero.le
        · rw [hsum]
          norm_num
        · rw [hsum, sub_sub_cancel]
          rfl
      · obtain ⟨h1, h2, -⟩ := hj
        rw [hp.inSquare.eq h2.inSquare]
        exact (⟨3 / 4, X, _, by norm_num, le_rfl, hX _ h1, (inSide_iff q).mp h2, rfl⟩ :
          join (q.place k') (3 / 4) X (take (q.place k') w) ∈ inner q k')
      · obtain ⟨-, -, h1, -⟩ := hj
        exfalso
        linarith
    · -- the wedge
      refine ⟨(X, 0), ?_⟩
      rintro (e | k | r) hj
      · obtain ⟨h1, -, -⟩ := hj
        have hsum : ∑ r : R, ((0 : R → ℝ × (ℝ × ℝ)) r).1 = 0 := Finset.sum_eq_zero fun _ _ ↦ rfl
        refine (⟨fun _ ↦ norm_zero.le, ?_, X, hX e h1, ?_⟩ : ((X, 0) : Ambient S R) ∈ flat e)
        · rw [hsum]
          norm_num
        · rw [hsum, sub_zero, one_smul]
      · exact absurd ⟨k, hj⟩ hk
      · obtain ⟨-, -, h1, -⟩ := hj
        exfalso
        linarith
  · by_cases hr : ∃ r : R, InSquare r w
    · -- the flat middle of the disc
      obtain ⟨r, hr⟩ := hr
      refine ⟨join r 0 X (take r w), ?_⟩
      rintro (e | k | r') hj
      · obtain ⟨-, -, h1, h2⟩ := hj
        exact absurd (le_antisymm h2 h1) hh
      · obtain ⟨h1, h2, -⟩ := hj
        rw [hr.eq h2.inSquare]
        exact (⟨0, X, _, le_rfl, by norm_num, hX _ h1, (inSide_iff q).mp h2, rfl⟩ :
          join (q.place k) 0 X (take (q.place k) w) ∈ inner q k)
      · obtain ⟨-, h1, -⟩ := hj
        rw [hr.eq h1]
        exact mem_plate.mpr ⟨_, h1.norm_take, join_zero r' X _⟩
    · refine ⟨0, ?_⟩
      rintro (e | k | r) hj
      · obtain ⟨-, -, h1, h2⟩ := hj
        exact absurd (le_antisymm h2 h1) hh
      · obtain ⟨-, h2, -⟩ := hj
        exact absurd ⟨_, h2.inSquare⟩ hr
      · obtain ⟨-, h2, -⟩ := hj
        exact absurd ⟨r, h2⟩ hr

/-- A point of `ℝ⁵`. -/
def vec (x y : ℝ) (w : ℝ × ℝ) (h : ℝ) : Fin 5 → ℝ := ![x, y, w.1, w.2, h]

theorem vec_le_vec {x y h x' y' h' : ℝ} {w w' : ℝ × ℝ} :
    vec x y w h ≤ vec x' y' w' h' ↔
      x ≤ x' ∧ y ≤ y' ∧ w.1 ≤ w'.1 ∧ w.2 ≤ w'.2 ∧ h ≤ h' := by
  constructor
  · intro H
    exact ⟨H 0, H 1, H 2, H 3, H 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i
    exacts [h0, h1, h2, h3, h4]

theorem eq_vec (t : Fin 5 → ℝ) : t = vec (t 0) (t 1) (t 2, t 3) (t 4) := by
  funext i
  fin_cases i <;> rfl

/-- The lower corner of the box of a piece of the wedge. -/
def armLo : Arm S → ℝ × ℝ
  | none => (0, 0)
  | some (s, i) => (![(0, 0), (2 * num s + 1, 2 * Fintype.card S - 2 * num s),
      (2 * num s + 5 / 2, 2 * Fintype.card S - 2 * num s - 1),
      (2 * num s + 2, 2 * Fintype.card S - 2 * num s - 1), (0, 0)] : Fin 5 → ℝ × ℝ) i

/-- The upper corner of the box of a piece of the wedge. -/
def armHi : Arm S → ℝ × ℝ
  | none => (0, 0)
  | some (s, i) => (![(2 * num s + 1, 2 * Fintype.card S - 2 * num s),
      (2 * num s + 5 / 2, 2 * Fintype.card S - 2 * num s),
      (2 * num s + 5 / 2, 2 * Fintype.card S - 2 * num s),
      (2 * num s + 5 / 2, 2 * Fintype.card S - 2 * num s - 1),
      (2 * num s + 2, 2 * Fintype.card S - 2 * num s - 1)] : Fin 5 → ℝ × ℝ) i

omit [DecidableEq S] in
theorem inArmBox_iff (e : Arm S) (x y : ℝ) : InArmBox e x y ↔
    (armLo e).1 ≤ x ∧ x ≤ (armHi e).1 ∧ (armLo e).2 ≤ y ∧ y ≤ (armHi e).2 := by
  rcases e with _ | ⟨s, i⟩
  · exact Iff.rfl
  · fin_cases i <;> exact Iff.rfl

/-- The lower corners of the boxes. -/
def boxLo : Name q → Fin 5 → ℝ
  | .inl e => vec (armLo e).1 (armLo e).2 (-1, -1) 0
  | .inr (.inl k) =>
      vec (armLo (q.target k)).1 (armLo (q.target k)).2 (put (q.place k) (q.lo k)) 0
  | .inr (.inr r) => vec 0 0 (4 * num r - 1, -1) 1

/-- The upper corners of the boxes. -/
def boxHi : Name q → Fin 5 → ℝ
  | .inl e => vec (armHi e).1 (armHi e).2 (4 * Fintype.card R + 1, 1) 0
  | .inr (.inl k) =>
      vec (armHi (q.target k)).1 (armHi (q.target k)).2 (put (q.place k) (q.hi k)) 1
  | .inr (.inr r) => vec (2 * Fintype.card S + 5 / 2) (2 * Fintype.card S) (4 * num r + 1, 1) 1

omit [DecidableEq R] in
theorem vec_mem_iff (j : Name q) (x y : ℝ) (w : ℝ × ℝ) (h : ℝ) :
    vec x y w h ∈ Set.Icc (boxLo q j) (boxHi q j) ↔ InNameBox q j x y w h := by
  rcases j with e | k | r
  · refine (and_congr vec_le_vec vec_le_vec).trans ?_
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩
      exact ⟨(inArmBox_iff e x y).mpr ⟨h1, h6, h2, h7⟩, ⟨h3, h8, h4, h9⟩, h5, h10⟩
    · rintro ⟨h0, ⟨h3, h8, h4, h9⟩, h5, h10⟩
      obtain ⟨h1, h6, h2, h7⟩ := (inArmBox_iff e x y).mp h0
      exact ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩
  · refine (and_congr vec_le_vec vec_le_vec).trans ?_
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩
      exact ⟨(inArmBox_iff _ x y).mpr ⟨h1, h6, h2, h7⟩, ⟨h3, h8, h4, h9⟩, h5, h10⟩
    · rintro ⟨h0, ⟨h3, h8, h4, h9⟩, h5, h10⟩
      obtain ⟨h1, h6, h2, h7⟩ := (inArmBox_iff _ x y).mp h0
      exact ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩
  · refine (and_congr vec_le_vec vec_le_vec).trans ?_
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩
      exact ⟨⟨h1, h6, h2, h7⟩, ⟨h3, h8, h4, h9⟩, h5, h10⟩
    · rintro ⟨⟨h1, h6, h2, h7⟩, ⟨h3, h8, h4, h9⟩, h5, h10⟩
      exact ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩

/-- **The complex of a finite presentation is, up to homotopy, a finite union of boxes in `ℝ⁵`.**
This is the comparison of the pieces with the boxes. -/
theorem exists_boxes (hc : ∀ j, IsClosed (piece q j)) (hx : ∀ j, Convex ℝ (piece q j)) :
    ∃ l u : Name q → Fin 5 → ℝ, Nonempty
      ((⋃ j, piece q j : Set (Ambient S R)) ≃ₕ (⋃ j, Set.Icc (l j) (u j) : Set (Fin 5 → ℝ))) := by
  choose x y w h hω using exists_inNameBox q
  choose z hz using exists_mem_piece q
  refine ⟨boxLo q, boxHi q, ?_⟩
  refine nonempty_homotopyEquiv_of_maps (piece q) (fun j ↦ Set.Icc (boxLo q j) (boxHi q j))
    hc (fun _ ↦ isClosed_Icc) hx (fun _ ↦ convex_Icc _ _)
    (fun a ↦ vec (x a) (y a) (w a) (h a))
    (fun t ↦ z (t 0) (t 1) (t 2, t 3) (t 4)) (fun j a ha ↦ ?_) fun j t ht ↦ ?_
  · exact (vec_mem_iff q j _ _ _ _).mpr (hω a j ha)
  · refine hz _ _ _ _ j ((vec_mem_iff q j _ _ _ _).mp ?_)
    rw [← eq_vec t]
    exact ht

end Boxes

end DegreeOneSelfMap.Construction.Cells
