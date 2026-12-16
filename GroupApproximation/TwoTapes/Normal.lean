import GroupApproximation.TwoTapes.Extend
import GroupApproximation.TwoTapes.Generate
import GroupApproximation.TwoTapes.Half
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-!
# Two overlapping exchanges normally generate `2V`

Let `A`, `B`, `C` be disjoint rectangles which leave some room.  The commutator of the exchanges `(A B)` and
`(B C)` is the three-cycle `(B C)(A B)`.  All such three-cycles are conjugate, and every exchange is a product
of two of them, because it exchanges the halves of its rectangles separately.  Hence:

* `normalClosure_commutator_exch`: the commutator normally generates `2V`;
* `normalClosure_switches`, `normalClosure_half_switches`: the two switches used in the main proof, on the whole
  square and inside a half.
-/

namespace GroupApproximation
namespace TwoTapes

open BooneHigman

/-- The commutator `x y x⁻¹ y⁻¹`, written out. -/
def groupComm {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- The exchange of the rectangles of two cells. -/
noncomputable def swapCells (A B : Cell) : brinTwoV := exch A.1 A.2 B.1 B.2

theorem swapCells_comm (A B : Cell) : swapCells A B = swapCells B A := exch_comm _ _ _ _

theorem swapCells_mul_self (A B : Cell) : swapCells A B * swapCells A B = 1 := exch_mul_self _ _ _ _

theorem swapCells_inv (A B : Cell) : (swapCells A B)⁻¹ = swapCells A B := exch_inv _ _ _ _

/-- Three pairwise disjoint cells, and a fourth one disjoint from all of them. -/
structure Roomy (A B C D : Cell) : Prop where
  ab : Apart A B
  ac : Apart A C
  bc : Apart B C
  ad : Apart A D
  bd : Apart B D
  cd : Apart C D

/-- The commutator of two overlapping exchanges is a three-cycle. -/
theorem groupComm_swapCells {A B C : Cell} (hab : Apart A B) (hac : Apart A C) (hbc : Apart B C) :
    groupComm (swapCells A B) (swapCells B C) = swapCells B C * swapCells A B := by
  have h1 : swapCells A B * swapCells B C * (swapCells A B)⁻¹ = swapCells A C :=
    exch_conj (exch_right hab) (mapsRect_exch_of_disjoint hac.symm hbc.symm)
  have h2 : swapCells B C * swapCells A B * (swapCells B C)⁻¹ = swapCells A C :=
    exch_conj (mapsRect_exch_of_disjoint hab hac) (exch_left hbc)
  rw [groupComm, h1, ← h2, mul_assoc, swapCells_inv, swapCells_mul_self, mul_one]

/-- The three cells of a triple as a family. -/
def threeCells (A B C : Cell) : Fin 3 → Cell := ![A, B, C]

theorem Roomy.pairwise {A B C D : Cell} (h : Roomy A B C D) :
    Pairwise fun i j ↦ Disjoint (rect (threeCells A B C i).1 (threeCells A B C i).2)
      (rect (threeCells A B C j).1 (threeCells A B C j).2) := by
  intro i j hij
  match i, j, hij with
  | 0, 0, hij => exact absurd rfl hij
  | 0, 1, _ => exact h.ab
  | 0, 2, _ => exact h.ac
  | 1, 0, _ => exact h.ab.symm
  | 1, 1, hij => exact absurd rfl hij
  | 1, 2, _ => exact h.bc
  | 2, 0, _ => exact h.ac.symm
  | 2, 1, _ => exact h.bc.symm
  | 2, 2, hij => exact absurd rfl hij

theorem Roomy.ne_univ {A B C D : Cell} (h : Roomy A B C D) :
    (⋃ i, rect (threeCells A B C i).1 (threeCells A B C i).2) ≠ Set.univ := by
  intro hu
  have hx := prepend_mem_rect D.1 D.2 (fun _ ↦ false) fun _ ↦ false
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hu.symm ▸ Set.mem_univ
    ((prepend D.1 fun _ ↦ false, prepend D.2 fun _ ↦ false) : Square))
  match i, hi with
  | 0, hi => exact Set.disjoint_left.1 h.ad hi hx
  | 1, hi => exact Set.disjoint_left.1 h.bd hi hx
  | 2, hi => exact Set.disjoint_left.1 h.cd hi hx

variable {N : Subgroup brinTwoV}

/-- All three-cycles of rectangles which leave some room are conjugate. -/
theorem Roomy.move [N.Normal] {A B C D A' B' C' D' : Cell} (h : Roomy A B C D)
    (h' : Roomy A' B' C' D') (hN : swapCells B C * swapCells A B ∈ N) :
    swapCells B' C' * swapCells A' B' ∈ N := by
  obtain ⟨g, hg⟩ := exists_extension (fun i ↦ (threeCells A B C i).1) (fun i ↦ (threeCells A B C i).2)
    (fun i ↦ (threeCells A' B' C' i).1) (fun i ↦ (threeCells A' B' C' i).2) h.pairwise h'.pairwise
    h.ne_univ h'.ne_univ
  have h0 : MapsRect g.1 A.1 A.2 A'.1 A'.2 := hg 0
  have h1 : MapsRect g.1 B.1 B.2 B'.1 B'.2 := hg 1
  have h2 : MapsRect g.1 C.1 C.2 C'.1 C'.2 := hg 2
  have h3 : g * swapCells B C * g⁻¹ = swapCells B' C' := exch_conj h1 h2
  have h4 : g * swapCells A B * g⁻¹ = swapCells A' B' := exch_conj h0 h1
  have h5 := (inferInstance : N.Normal).conj_mem _ hN g
  rw [← h3, ← h4]
  simpa only [mul_assoc, inv_mul_cancel_left] using h5

/-- A normal subgroup which contains one three-cycle of rectangles is everything. -/
theorem Roomy.eq_top [N.Normal] {A B C D : Cell} (h : Roomy A B C D)
    (hN : swapCells B C * swapCells A B ∈ N) : N = ⊤ := by
  refine eq_top_of_exch fun p q a b ↦ ?_
  by_cases hd : Disjoint (rect p q) (rect a b)
  · have d : ∀ x y : Bool, Disjoint (rect (p ++ [x]) q) (rect (a ++ [y]) b) := fun x y ↦
      hd.mono (rect_append_fst_subset p q [x]) (rect_append_fst_subset a b [y])
    have dp := disjoint_halves_fst p q
    have da := disjoint_halves_fst a b
    have h1 : Roomy (p ++ [true], q) (a ++ [false], b) (p ++ [false], q) (a ++ [true], b) :=
      ⟨d _ _, dp.symm, (d _ _).symm, d _ _, da, d _ _⟩
    have h2 : Roomy (a ++ [true], b) (p ++ [true], q) (a ++ [false], b) (p ++ [false], q) :=
      ⟨(d _ _).symm, da.symm, d _ _, (d _ _).symm, dp.symm, (d _ _).symm⟩
    have h3 := N.mul_mem (h.move h1 hN) (h.move h2 hN)
    have h4 : exch p q a b = swapCells (a ++ [false], b) (p ++ [false], q) *
        swapCells (p ++ [true], q) (a ++ [false], b) *
        (swapCells (p ++ [true], q) (a ++ [false], b) *
          swapCells (a ++ [true], b) (p ++ [true], q)) := by
      rw [mul_assoc, ← mul_assoc (swapCells (p ++ [true], q) (a ++ [false], b)), swapCells_mul_self,
        one_mul, swapCells_comm (a ++ [false], b), swapCells_comm (a ++ [true], b)]
      exact exch_split_fst hd
    rw [h4]
    exact h3
  · exact mem_of_comparable hd

/-- **The commutator of two overlapping exchanges normally generates `2V`.** -/
theorem normalClosure_commutator_swapCells {A B C D : Cell} (h : Roomy A B C D) :
    Subgroup.normalClosure {groupComm (swapCells A B) (swapCells B C)} = ⊤ := by
  refine h.eq_top ?_
  rw [← groupComm_swapCells h.ab h.ac h.bc]
  exact Subgroup.subset_normalClosure rfl

/-- The two overlapping switches inside any rectangle have a commutator which normally generates `2V`. -/
theorem normalClosure_inside_switches (p q : List Bool) :
    Subgroup.normalClosure {groupComm (inside p q switchA) (inside p q switchB)} = ⊤ := by
  rw [switchA, switchB, inside_exch, inside_exch]
  have hd : ∀ x y : List Bool, x.length = y.length → x ≠ y →
      Apart (p ++ x, q ++ []) (p ++ y, q ++ []) := fun x y hl hne ↦
    disjoint_rect_of_ne _ _ (by simp only [List.length_append, hl])
      fun h ↦ hne (List.append_cancel_left h)
  exact normalClosure_commutator_swapCells (A := (p ++ [false, false], q ++ []))
    (B := (p ++ [false, true], q ++ [])) (C := (p ++ [true, false], q ++ []))
    (D := (p ++ [true, true], q ++ []))
    ⟨hd _ _ rfl (by decide), hd _ _ rfl (by decide), hd _ _ rfl (by decide), hd _ _ rfl (by decide),
      hd _ _ rfl (by decide), hd _ _ rfl (by decide)⟩

/-- **The commutator of the two switches of the main proof normally generates `2V`.** -/
theorem normalClosure_switches : Subgroup.normalClosure {groupComm switchA switchB} = ⊤ := by
  have h := normalClosure_inside_switches [] []
  rwa [inside_nil, inside_nil] at h

/-- The same for the two switches inside a half. -/
theorem normalClosure_half_switches (e : Bool) :
    Subgroup.normalClosure {groupComm (half e switchA) (half e switchB)} = ⊤ :=
  normalClosure_inside_switches [e] []

end TwoTapes
end GroupApproximation
