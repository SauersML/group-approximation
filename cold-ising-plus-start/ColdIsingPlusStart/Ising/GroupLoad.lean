/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.GroupCount
public import ColdIsingPlusStart.Ising.GroupSetting
public import ColdIsingPlusStart.Ising.TypicalInterfaces

/-!
# Few plaquettes near a group of a typical interface

`Ising/SweepPaths` asks for a bound of the number of plaquettes near a group of walls and near a
slice of the cells that it covers (`Setting.load`).  Here this bound is proved for typical
interfaces over the plane.

* `area_eq_sum`: the area of a surface, by its plaquettes over the pieces of the base.
* `area_raised_le`: over each cell the surface at the beginning of the lowering has at most one
  plaquette more than there are plaquettes of walls.
* `sum_le_seen`: the plaquettes near a set `J` of cells are seen from `J`.
* `seen_nearby_le`: from the cells next to `J` one sees at most a constant times as much.
* `rows`: the parts of rows of the plane.  There are only few of them, and each slice of a group is
  contained in one (`exists_row`).
* `area_near_le`: the bound.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.GroupLoad

open Walls (Cell Col Piece IsColumn IsConfig dir shift facts_of_two_le)
open Walls.Compose (platesOver flatCount jumps over_cell over_face over_compose over_of_notMem
  finite_jumps bad_const notMem_base isConfig_compose)
open Contours (Site)
open Frame (wallsOf groupsOf)
open GroupSetting (signs rise nearCells)
open GroupGas (pieces sum_flatCount sum_over_le)
open TypicalInterfaces (IsTypical seen seenBound cellsNear)

/-! ## 1. The area and the plaquettes over the pieces -/

section Area

variable {k : ℕ} {F : Finset (Cell k → Col)}

theorem signs_ne_iff {a c : Cell k → Col} (ha : ∀ x, IsColumn (a x)) (hc : ∀ x, IsColumn (c x))
    {x y : Site k} {z w : ℤ} : signs a x z ≠ signs c y w ↔ a x z ≠ c y w := by
  rw [← Columns.cast_add_ne_zero ((ha x).zero_or_one z) ((hc y).zero_or_one w)]
  exact (Slide.add_ne_iff _ _).symm

theorem cross_signs {c : Cell k → Col} (hc : ∀ x, IsColumn (c x)) (x : Site k) :
    Slide.cross (signs c x) = (platesOver c (Piece.cell x) : ℕ∞) := by
  rw [over_cell, (finite_jumps (hc x)).cast_ncard_eq]
  have h : jumps (c x) = (fun z : ℤ ↦ z + 1) '' {z | signs c x z ≠ signs c x (z + 1)} := by
    refine Set.ext fun z ↦ ⟨fun hz ↦ ⟨z - 1, ?_, sub_add_cancel z 1⟩, ?_⟩
    · change signs c x (z - 1) ≠ signs c x (z - 1 + 1)
      rw [sub_add_cancel]
      exact (signs_ne_iff hc hc).2 hz
    · rintro ⟨w, hw, e⟩
      have e' : w + 1 = z := e
      change c x (z - 1) ≠ c x z
      rw [← e', add_sub_cancel_right]
      exact (signs_ne_iff hc hc).1 hw
  rw [h, (add_left_injective (1 : ℤ)).encard_image]
  rfl

theorem gap_signs {c : Cell k → Col} (hc : ∀ x, IsColumn (c x)) (x : Site k) (i : Fin k) :
    Slide.gap (signs c x) (signs c (x + (Pi.single i 1 : Site k))) =
      (platesOver c (Piece.face x i) : ℕ∞) := by
  have hfin : {z | c x z ≠ c (x + dir i) z}.Finite := Columns.finite_ne (hc x) (hc (x + dir i))
  rw [over_face, hfin.cast_ncard_eq]
  exact congrArg Set.encard (Set.ext fun z ↦ signs_ne_iff hc hc)

theorem sum_pieces (f : Piece k → ℕ) (v : Cell k) :
    ∑ p ∈ pieces v, f p = f (Piece.cell v) + ∑ i : Fin k, f (Piece.face v i) := by
  classical
  have h₁ : Piece.cell v ∉ Finset.univ.image fun i ↦ Piece.face v i := by
    intro h
    obtain ⟨i, _, e⟩ := Finset.mem_image.1 h
    cases e
  have h₂ : pieces v = insert (Piece.cell v) (Finset.univ.image fun i ↦ Piece.face v i) := by
    ext p
    rw [GroupGas.mem_pieces, Finset.mem_insert, Finset.mem_image]
    exact or_congr Iff.rfl
      ⟨fun ⟨i, e⟩ ↦ ⟨i, Finset.mem_univ i, e.symm⟩, fun ⟨i, _, e⟩ ↦ ⟨i, e.symm⟩⟩
  rw [h₂, Finset.sum_insert h₁]
  refine congrArg (f (Piece.cell v) + ·) (Finset.sum_image fun i _ j _ e ↦ ?_)
  cases e
  rfl

/-- **The area** is the number of plaquettes over the cells of `Q` and their faces in the positive
directions. -/
theorem area_eq_sum {c : Cell k → Col} (hc : ∀ x, IsColumn (c x)) (Q : Finset (Site k)) :
    Slide.area Q (signs c) = ((∑ v ∈ Q, ∑ p ∈ pieces v, platesOver c p : ℕ) : ℕ∞) := by
  unfold Slide.area
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [sum_pieces, Nat.cast_add, Nat.cast_sum, cross_signs hc]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ gap_signs hc v i)

/-- Over each cell there are at most one plaquette and those of the walls. -/
theorem sum_platesOver_le (hk : 2 ≤ k) (hF : Groups.Separate F) (v : Cell k) :
    ∑ p ∈ pieces v, platesOver (Groups.conf F) p ≤ 1 + Groups.load Groups.plaqs F v := by
  classical
  have P := facts_of_two_le hk
  have hfam := hF.isFamily
  have h₁ : ∀ p, (platesOver (Groups.conf F) p : ℤ) =
      flatCount p + ∑ b ∈ F, ((platesOver b p : ℤ) - flatCount p) := by
    intro p
    have h₀ : p ∉ Walls.bad (fun _ : Cell k ↦ Walls.flat 0) := by
      rw [bad_const]
      exact Set.notMem_empty p
    have h : (platesOver (Groups.conf F) p : ℤ) - flatCount p =
        ∑ b ∈ insert (fun _ : Cell k ↦ Walls.flat 0) F, ((platesOver b p : ℤ) - flatCount p) :=
      over_compose P hfam p
    rw [Finset.sum_insert (notMem_base P hfam), over_of_notMem h₀, sub_self, zero_add] at h
    linarith
  have h₂ : ((∑ p ∈ pieces v, platesOver (Groups.conf F) p : ℕ) : ℤ) ≤
      ((1 + Groups.load Groups.plaqs F v : ℕ) : ℤ) := by
    calc ((∑ p ∈ pieces v, platesOver (Groups.conf F) p : ℕ) : ℤ)
        = ∑ p ∈ pieces v, (flatCount p + ∑ b ∈ F, ((platesOver b p : ℤ) - flatCount p)) := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun p _ ↦ h₁ p
      _ = 1 + ∑ b ∈ F, ∑ p ∈ pieces v, ((platesOver b p : ℤ) - flatCount p) := by
          rw [Finset.sum_add_distrib, sum_flatCount]
          exact congrArg (fun r : ℤ ↦ 1 + r) Finset.sum_comm
      _ ≤ 1 + ∑ b ∈ F, (Groups.plaqs b v : ℤ) :=
          add_le_add le_rfl (Finset.sum_le_sum fun b hb ↦ sum_over_le P (hF.1 b hb).config v)
      _ = ((1 + Groups.load Groups.plaqs F v : ℕ) : ℤ) := by
          rw [Groups.load, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  exact Nat.cast_le.1 h₂

open scoped Classical in
/-- **The surface at the beginning of the lowering.**  The hypothesis `h` says that making the
columns over the group regular adds no plaquette over any piece of the base. -/
theorem area_raised_le (hk : 2 ≤ k) (hF : Groups.Separate F) {G : Finset (Cell k → Col)}
    (h : ∀ p, platesOver (fun x ↦ shift (rise G x) (Groups.conf (F \ G) x)) p ≤
      platesOver (Groups.conf F) p) (Q : Finset (Site k)) :
    Slide.area Q (Slide.raised (signs (Groups.conf (F \ G))) (rise G)) ≤
      ((∑ v ∈ Q, (1 + Groups.load Groups.plaqs F v) : ℕ) : ℕ∞) := by
  have hcol : ∀ x, IsColumn (shift (rise G x) (Groups.conf (F \ G) x)) := fun x ↦
    Walls.Compose.isColumn_shift
      ((isConfig_compose (facts_of_two_le hk) (hF.subset Finset.sdiff_subset).isFamily).column x) _
  have e : Slide.raised (signs (Groups.conf (F \ G))) (rise G) =
      signs fun x ↦ shift (rise G x) (Groups.conf (F \ G) x) := rfl
  rw [e, area_eq_sum hcol]
  refine ENat.coe_le_coe.2 (Finset.sum_le_sum fun v _ ↦ ?_)
  exact (Finset.sum_le_sum fun p _ ↦ h p).trans (sum_platesOver_le hk hF v)

end Area

/-! ## 2. What is seen from a set of cells -/

section Seen

variable {k : ℕ} {U : Finset (Site (k + 1))}

theorem weight_nonneg (U : Finset (Site (k + 1))) (u v : Cell k) :
    0 ≤ (1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ)) * Real.exp (-dist u v) :=
  mul_nonneg (by positivity) (Real.exp_pos _).le

theorem seen_union_le (J J' W : Finset (Cell k)) :
    seen U (J ∪ J') W ≤ seen U J W + seen U J' W := by
  classical
  unfold seen
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ weight_nonneg U u v)

theorem seen_subset {J I : Finset (Cell k)} (h : J ⊆ I) (W : Finset (Cell k)) :
    seen U J W ≤ seen U I W :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun u _ _ ↦
    Finset.sum_nonneg fun v _ ↦ weight_nonneg U u v

/-- The plaquettes over the cells at distance at most three from `J` are seen from `J`. -/
theorem sum_le_seen {J Q : Finset (Cell k)} (h : ∀ v ∈ Q, ∃ u ∈ J, dist u v ≤ 3) :
    ∑ v ∈ Q, (1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ)) ≤
      Real.exp 3 * seen U J Q := by
  unfold seen
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  obtain ⟨u, hu, hd⟩ := h v hv
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ) := ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := by
    rw [ht]
    positivity
  rw [← ht]
  have h₁ : t * Real.exp (-dist u v) ≤ ∑ u ∈ J, t * Real.exp (-dist u v) :=
    Finset.single_le_sum (f := fun u ↦ t * Real.exp (-dist u v))
      (fun _ _ ↦ mul_nonneg ht₀ (Real.exp_pos _).le) hu
  have h₂ : 1 ≤ Real.exp 3 * Real.exp (-dist u v) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  calc t = t * 1 := (mul_one t).symm
    _ ≤ t * (Real.exp 3 * Real.exp (-dist u v)) := mul_le_mul_of_nonneg_left h₂ ht₀
    _ = Real.exp 3 * (t * Real.exp (-dist u v)) := by ring
    _ ≤ Real.exp 3 * ∑ u ∈ J, t * Real.exp (-dist u v) :=
        mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le

theorem sum_biUnion_le {α β : Type*} [DecidableEq β] {f : β → ℝ} (hf : ∀ b, 0 ≤ f b)
    (s : Finset α) (t : α → Finset β) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_of_eq (by rw [Finset.biUnion_empty, Finset.sum_empty, Finset.sum_empty])
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h' : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith

/-- From the cells next to those of `J` one sees at most a constant times as much as from `J`. -/
theorem seen_nearby_le (J W : Finset (Cell k)) :
    seen U (SweepPaths.nearby J 1) W ≤ 3 ^ k * Real.exp 1 * seen U J W := by
  obtain ⟨f, hf⟩ : ∃ f : Cell k → ℝ, ∀ u, f u =
      ∑ v ∈ W, (1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ)) * Real.exp (-dist u v) :=
    ⟨_, fun _ ↦ rfl⟩
  have hf₀ : ∀ u, 0 ≤ f u := fun u ↦ by
    rw [hf]
    exact Finset.sum_nonneg fun v _ ↦ weight_nonneg U u v
  have hseen : ∀ S : Finset (Cell k), seen U S W = ∑ u ∈ S, f u := fun S ↦
    Finset.sum_congr rfl fun u _ ↦ (hf u).symm
  -- the cells next to `w`
  have h₁ : ∀ w u : Cell k, (∀ j, |u j - w j| ≤ 1) → f u ≤ Real.exp 1 * f w := by
    intro w u h
    have hd : dist w u ≤ 1 := by
      refine (dist_pi_le_iff zero_le_one).2 fun j ↦ ?_
      rw [dist_comm, Int.dist_eq]
      exact_mod_cast h j
    rw [hf, hf, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h₂ : Real.exp (-dist u v) ≤ Real.exp 1 * Real.exp (-dist w v) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [dist_triangle w u v])
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq (by ring))
  have hcard : ∀ w : Cell k,
      (Fintype.piFinset fun j ↦ Finset.Icc (w j - 1) (w j + 1)).card = 3 ^ k := by
    intro w
    have h : ∀ j, (Finset.Icc (w j - 1) (w j + 1)).card = 3 := by
      intro j
      rw [Int.card_Icc]
      omega
    rw [Fintype.card_piFinset, Finset.prod_congr rfl fun j _ ↦ h j, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hseen, hseen, Finset.mul_sum]
  unfold SweepPaths.nearby
  refine (sum_biUnion_le hf₀ J _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  refine (Finset.sum_le_card_nsmul _ f (Real.exp 1 * f w) fun u hu ↦ h₁ w u fun j ↦ ?_).trans ?_
  · have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hu j)
    rw [abs_le]
    constructor <;> omega
  · rw [hcard w, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

theorem dist_le_of_nearby {J : Finset (Cell k)} {v : Cell k} (h : v ∈ SweepPaths.nearby J 3) :
    ∃ u ∈ J, dist u v ≤ 3 := by
  obtain ⟨u, hu, h'⟩ := SweepPaths.mem_nearby.1 h
  refine ⟨u, hu, (dist_pi_le_iff (by norm_num)).2 fun j ↦ ?_⟩
  rw [dist_comm, Int.dist_eq]
  exact_mod_cast h' j

end Seen

/-! ## 3. Parts of rows -/

section Rows

/-- The cells `(x, y), …, (x, y + r)` of the plane. -/
noncomputable def row (x y : ℤ) (r : ℕ) : Finset (Site 2) :=
  (Finset.Icc y (y + r)).image fun z ↦ (![x, z] : Site 2)

/-- The parts of rows that begin in the box. -/
noncomputable def rows (L r : ℕ) : Finset (Finset (Site 2)) :=
  (Finset.Icc (0 : ℤ) (L + 1) ×ˢ Finset.Icc (0 : ℤ) (L + 1)).image fun p ↦ row p.1 p.2 r

theorem card_row_le (x y : ℤ) (r : ℕ) : (row x y r).card ≤ r + 1 := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Int.card_Icc]
  omega

theorem card_rows_le (L r : ℕ) : (rows L r).card ≤ (L + 2) ^ 2 := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  have h : (Finset.Icc (0 : ℤ) ((L : ℤ) + 1)).card = L + 2 := by
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, h, sq]

/-- A set of cells in one row of the box is contained in a part of this row. -/
theorem exists_row {L r : ℕ} {J : Finset (Site 2)} (hne : J.Nonempty)
    (h₀ : ∀ v ∈ J, ∀ w ∈ J, v 0 = w 0) (h₁ : ∀ v ∈ J, ∀ w ∈ J, v 1 - w 1 ≤ r)
    (hbox : ∀ v ∈ J, ∀ i, 0 ≤ v i ∧ v i ≤ (L : ℤ) + 1) :
    ∃ I ∈ rows L r, J ⊆ I ∧ I.card ≤ r + 1 := by
  obtain ⟨v, hv, hmin⟩ := J.exists_min_image (fun v ↦ v 1) hne
  refine ⟨row (v 0) (v 1) r, Finset.mem_image.2 ⟨(v 0, v 1), Finset.mem_product.2
    ⟨Finset.mem_Icc.2 (hbox v hv 0), Finset.mem_Icc.2 (hbox v hv 1)⟩, rfl⟩, fun w hw ↦ ?_,
      card_row_le _ _ _⟩
  have h₂ : v 1 ≤ w 1 := hmin w hw
  have h₃ := h₁ w hw v hv
  refine Finset.mem_image.2 ⟨w 1, Finset.mem_Icc.2 ⟨h₂, by omega⟩, ?_⟩
  exact funext (Fin.forall_fin_two.2 ⟨h₀ v hv w hw, rfl⟩)

end Rows

/-! ## 4. The bound -/

section Bound

variable {k : ℕ} {U : Finset (Site (k + 1))} {G : Finset (Cell k → Col)}

theorem nearCells_eq (G : Finset (Cell k → Col)) : nearCells G = cellsNear G :=
  rfl

theorem seenBound_nonneg (k : ℕ) : 0 ≤ seenBound k := by
  have h := (TypicalInterfaces.nearBound_spec k).1
  unfold seenBound
  positivity

/-- What is seen from the cells near a group and from a set `J` of cells, if `J` is contained in one
of the sets for which the interface is typical. -/
theorem seen_near_le (hG : G ∈ groupsOf U) {m r s : ℝ} {𝒥 : Finset (Finset (Cell k))}
    (hT : IsTypical m r s 𝒥 U) {J I : Finset (Cell k)} (hI : I ∈ 𝒥) (hJI : J ⊆ I)
    (W : Finset (Cell k)) : seen U (nearCells G ∪ J) W ≤
      seenBound k * ((nearCells G).card + s) + seenBound k * (I.card + s) := by
  refine (seen_union_le _ _ _).trans (add_le_add ?_ ?_)
  · rw [nearCells_eq]
    exact hT.seen_near_le G hG W
  · exact (seen_subset hJI W).trans (hT.seen_le I hI W)

open scoped Classical in
/-- **Few plaquettes near a group and near a set `J` of cells**, if `J` is contained in one of the
sets for which the interface is typical. -/
theorem area_near_le (hk : 2 ≤ k) (hF : Groups.Separate (wallsOf U)) (hG : G ∈ groupsOf U)
    (h : ∀ p, platesOver (fun x ↦ shift (rise G x) (Groups.conf (wallsOf U \ G) x)) p ≤
      platesOver (Groups.conf (wallsOf U)) p)
    {m r s : ℝ} {𝒥 : Finset (Finset (Cell k))} (hT : IsTypical m r s 𝒥 U)
    {J I : Finset (Cell k)} (hI : I ∈ 𝒥) (hJI : J ⊆ I) {N : ℕ}
    (hN : Real.exp 3 * (seenBound k * ((nearCells G).card + s) + seenBound k * (I.card + s)) ≤ N)
    {Q : Finset (Site k)} (hQ : Q ⊆ SweepPaths.nearby (nearCells G ∪ J) 3) :
    Slide.area Q (Slide.raised (signs (Groups.conf (wallsOf U \ G))) (rise G)) ≤ (N : ℕ∞) := by
  refine (area_raised_le hk hF h Q).trans (ENat.coe_le_coe.2 (Nat.cast_le (α := ℝ).1 ?_))
  have h₁ : ∑ v ∈ Q, (1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ)) ≤
      Real.exp 3 * seen U (nearCells G ∪ J) Q :=
    sum_le_seen fun v hv ↦ dist_le_of_nearby (hQ hv)
  have h₂ := seen_near_le hG hT hI hJI Q
  push_cast
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans hN)

end Bound

end ColdIsing.GroupLoad
