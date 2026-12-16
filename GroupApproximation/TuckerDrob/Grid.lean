import GroupApproximation.TuckerDrob.Columns
import GroupApproximation.TuckerDrob.FiniteEntropy
import GroupApproximation.TuckerDrob.Statement

/-!
# The grid with 16 cells on the torus

Divide the torus `𝕋² = (ℝ/ℤ)²` into `4 × 4` squares; `grid x` is the square that contains `x`. All
squares have measure `1/16`, so the entropy of `grid` is `log 16`. The matrix
`(U 1)⁻¹ = (1 -2; 0 1)` maps `(x, y)` to `(x - 2 y, y)`. So the square of `x` leaves only three
possibilities for the square of `(U 1)⁻¹ x`, and the pair of the two squares has at most `48`
values. The same holds for `V 1`.
-/

set_option autoImplicit false

namespace GroupApproximation.TuckerDrob

open MeasureTheory
open scoped MatrixGroups

/-! ### Four arcs on the circle -/

/-- The number of the interval `[k/4, (k+1)/4)` that contains `r`, modulo `4`. -/
noncomputable def cellR (r : ℝ) : ZMod 4 := ((⌊4 * r⌋ : ℤ) : ZMod 4)

theorem cellR_add (r : ℝ) (k : ℤ) : cellR (r + (k : ℝ) / 4) = cellR r + k := by
  unfold cellR
  have h : 4 * (r + (k : ℝ) / 4) = 4 * r + (k : ℝ) := by ring
  rw [h, Int.floor_add_intCast, Int.cast_add]

theorem cellR_periodic : Function.Periodic cellR 1 := by
  intro r
  have h := cellR_add r 4
  have h1 : r + ((4 : ℤ) : ℝ) / 4 = r + 1 := by norm_num
  have h2 : ((4 : ℤ) : ZMod 4) = 0 := by decide
  rw [h1, h2, add_zero] at h
  exact h

/-- The number of the arc of length `1/4` that contains `x`. -/
noncomputable def cell (x : UnitAddCircle) : ZMod 4 := Function.Periodic.lift cellR_periodic x

theorem cell_coe (r : ℝ) : cell (r : UnitAddCircle) = cellR r :=
  Function.Periodic.lift_coe cellR_periodic r

theorem cell_add (x : UnitAddCircle) (k : ℤ) :
    cell (x + (((k : ℝ) / 4 : ℝ) : UnitAddCircle)) = cell x + k := by
  obtain ⟨r, _, rfl⟩ := AddCircle.eq_coe_Ico x
  rw [← AddCircle.coe_add, cell_coe, cell_coe, cellR_add]

/-- If the arcs of `x` and `y` are known, then one of the four arcs is impossible for `x - 2 y`. -/
theorem cell_shear (x y : UnitAddCircle) : cell (x - (2 : ℤ) • y) - cell x + 2 * cell y ≠ 1 := by
  obtain ⟨r, _, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨s, _, rfl⟩ := AddCircle.eq_coe_Ico y
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_sub, cell_coe, cell_coe, cell_coe]
  unfold cellR
  have h0 : 4 * (r - (2 : ℤ) • s) = 4 * r - 8 * s := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [h0]
  have a1 := Int.floor_le (4 * r)
  have a2 := Int.lt_floor_add_one (4 * r)
  have b1 := Int.floor_le (4 * s)
  have b2 := Int.lt_floor_add_one (4 * s)
  have c1 := Int.floor_le (4 * r - 8 * s)
  have c2 := Int.lt_floor_add_one (4 * r - 8 * s)
  have h1 : ⌊4 * r - 8 * s⌋ < ⌊4 * r⌋ + 1 - 2 * ⌊4 * s⌋ := by
    have h : ((⌊4 * r - 8 * s⌋ : ℤ) : ℝ) < ((⌊4 * r⌋ + 1 - 2 * ⌊4 * s⌋ : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have h2 : ⌊4 * r⌋ - 2 * ⌊4 * s⌋ - 2 < ⌊4 * r - 8 * s⌋ + 1 := by
    have h : ((⌊4 * r⌋ - 2 * ⌊4 * s⌋ - 2 : ℤ) : ℝ) < ((⌊4 * r - 8 * s⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  generalize ⌊4 * r - 8 * s⌋ = l at h1 h2 ⊢
  generalize ⌊4 * r⌋ = m at h1 h2 ⊢
  generalize ⌊4 * s⌋ = n at h1 h2 ⊢
  have h3 : ((l : ℤ) : ZMod 4) - (m : ZMod 4) + 2 * (n : ZMod 4)
      = ((l - m + 2 * n : ℤ) : ZMod 4) := by
    rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  have h4 : l - m + 2 * n = -2 ∨ l - m + 2 * n = -1 ∨ l - m + 2 * n = 0 := by omega
  rw [h3]
  rcases h4 with h | h | h
  · rw [h]
    decide
  · rw [h]
    decide
  · rw [h]
    decide

theorem measurableSet_cell (i : ZMod 4) : MeasurableSet {x : UnitAddCircle | cell x = i} := by
  have h : {x : UnitAddCircle | cell x = i}
      = (fun x : UnitAddCircle => (AddCircle.measurableEquivIco (1 : ℝ) 0 x).1) ⁻¹'
          ((fun r : ℝ => ⌊4 * r⌋) ⁻¹' {n : ℤ | (n : ZMod 4) = i}) := by
    ext x
    have h1 : (((AddCircle.equivIco (1 : ℝ) 0 x).1 : ℝ) : UnitAddCircle) = x :=
      AddCircle.coe_equivIco
    have h2 : cell x = cellR (AddCircle.equivIco (1 : ℝ) 0 x).1 := by
      rw [← cell_coe, h1]
    exact Iff.of_eq (congrArg (fun t => t = i) h2)
  rw [h]
  have hf : Measurable fun r : ℝ => ⌊4 * r⌋ :=
    Int.measurable_floor.comp (measurable_id.const_mul (4 : ℝ))
  have hs : MeasurableSet {n : ℤ | (n : ZMod 4) = i} := MeasurableSet.of_discrete
  exact (hs.preimage hf).preimage
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)

/-! ### The grid -/

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The square of the `4 × 4` grid that contains `x`. -/
noncomputable def grid (x : UnitAddTorus (Fin 2)) : ZMod 4 × ZMod 4 := (cell (x 0), cell (x 1))

theorem measurableSet_grid (c : ZMod 4 × ZMod 4) : MeasurableSet (grid ⁻¹' {c}) := by
  have h : grid ⁻¹' {c} = (fun x : UnitAddTorus (Fin 2) => x 0) ⁻¹' {x | cell x = c.1}
      ∩ (fun x : UnitAddTorus (Fin 2) => x 1) ⁻¹' {x | cell x = c.2} := by
    ext x
    exact Prod.ext_iff
  rw [h]
  exact ((measurableSet_cell c.1).preimage (measurable_pi_apply 0)).inter
    ((measurableSet_cell c.2).preimage (measurable_pi_apply 1))

/-- The translation that moves the square `0` to the square `c`. -/
noncomputable def corner (c : ZMod 4 × ZMod 4) : UnitAddTorus (Fin 2) :=
  ![((((c.1.val : ℤ) : ℝ) / 4 : ℝ) : UnitAddCircle),
    ((((c.2.val : ℤ) : ℝ) / 4 : ℝ) : UnitAddCircle)]

theorem grid_add (x : UnitAddTorus (Fin 2)) (c : ZMod 4 × ZMod 4) :
    grid (x + corner c) = grid x + c := by
  refine Prod.ext ?_ ?_
  · change cell (x 0 + ((((c.1.val : ℤ) : ℝ) / 4 : ℝ) : UnitAddCircle)) = cell (x 0) + c.1
    rw [cell_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  · change cell (x 1 + ((((c.2.val : ℤ) : ℝ) / 4 : ℝ) : UnitAddCircle)) = cell (x 1) + c.2
    rw [cell_add, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- All squares of the grid have measure `1/16`. -/
theorem real_grid (c : ZMod 4 × ZMod 4) :
    (volume : Measure (UnitAddTorus (Fin 2))).real (grid ⁻¹' {c}) = 1 / 16 := by
  have h : ∀ c, (volume : Measure (UnitAddTorus (Fin 2))).real (grid ⁻¹' {c})
      = (volume : Measure (UnitAddTorus (Fin 2))).real (grid ⁻¹' {0}) := by
    intro c
    have h1 := (measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin 2)))
      (corner c)).measureReal_preimage (measurableSet_grid c).nullMeasurableSet
    rw [← h1]
    congr 1
    ext x
    have h2 : grid (corner c + x) = grid x + c := by rw [add_comm, grid_add]
    change grid (corner c + x) = c ↔ grid x = 0
    rw [h2]
    exact add_eq_right
  have h2 := sum_measureReal_preimage_singleton (μ := (volume : Measure (UnitAddTorus (Fin 2))))
    Finset.univ fun c _ => measurableSet_grid c
  rw [Finset.coe_univ, Set.preimage_univ, probReal_univ, Finset.sum_congr rfl fun c _ => h c,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul] at h2
  push_cast at h2
  rw [h c]
  linarith

/-! ### The grid and the two matrices -/

theorem U_zero : U 0 = 1 := by
  have h := U_mul 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h

theorem V_zero : V 0 = 1 := by
  have h := V_mul 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h

theorem U_inv : (U 1)⁻¹ = U (-1) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [U_mul, add_neg_cancel, U_zero]

theorem V_inv : (V 1)⁻¹ = V (-1) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [V_mul, add_neg_cancel, V_zero]

/-- The possible squares of `x` and of `(U 1)⁻¹ x`. -/
def pairsU : Finset ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4)) :=
  Finset.univ.filter fun p => p.2.2 = p.1.2 ∧ p.2.1 - p.1.1 + 2 * p.1.2 ≠ 1

/-- The possible squares of `x` and of `(V 1)⁻¹ x`. -/
def pairsV : Finset ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4)) :=
  Finset.univ.filter fun p => p.2.1 = p.1.1 ∧ p.2.2 - p.1.2 + 2 * p.1.1 ≠ 1

theorem card_pairsU : pairsU.card = 48 := by decide +kernel

theorem card_pairsV : pairsV.card = 48 := by decide +kernel

theorem grid_U (x : UnitAddTorus (Fin 2)) : (grid x, grid (torusMap (U 1)⁻¹ x)) ∈ pairsU := by
  have h0 : torusMap (U 1)⁻¹ x 0 = x 0 - (2 : ℤ) • x 1 := by
    rw [U_inv, torusMap_apply, Fin.sum_univ_two]
    change (1 : ℤ) • x 0 + (2 * (-1) : ℤ) • x 1 = x 0 - (2 : ℤ) • x 1
    have h : (2 * (-1) : ℤ) = -2 := by norm_num
    rw [h, one_smul, neg_smul, ← sub_eq_add_neg]
  have h1 : torusMap (U 1)⁻¹ x 1 = x 1 := by
    rw [U_inv, torusMap_apply, Fin.sum_univ_two]
    change (0 : ℤ) • x 0 + (1 : ℤ) • x 1 = x 1
    rw [zero_smul, one_smul, zero_add]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · change cell (torusMap (U 1)⁻¹ x 1) = cell (x 1)
    rw [h1]
  · change cell (torusMap (U 1)⁻¹ x 0) - cell (x 0) + 2 * cell (x 1) ≠ 1
    rw [h0]
    exact cell_shear _ _

theorem grid_V (x : UnitAddTorus (Fin 2)) : (grid x, grid (torusMap (V 1)⁻¹ x)) ∈ pairsV := by
  have h0 : torusMap (V 1)⁻¹ x 0 = x 0 := by
    rw [V_inv, torusMap_apply, Fin.sum_univ_two]
    change (1 : ℤ) • x 0 + (0 : ℤ) • x 1 = x 0
    rw [zero_smul, one_smul, add_zero]
  have h1 : torusMap (V 1)⁻¹ x 1 = x 1 - (2 : ℤ) • x 0 := by
    rw [V_inv, torusMap_apply, Fin.sum_univ_two]
    change (2 * (-1) : ℤ) • x 0 + (1 : ℤ) • x 1 = x 1 - (2 : ℤ) • x 0
    have h : (2 * (-1) : ℤ) = -2 := by norm_num
    rw [h, one_smul, neg_smul, neg_add_eq_sub]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · change cell (torusMap (V 1)⁻¹ x 0) = cell (x 0)
    rw [h0]
  · change cell (torusMap (V 1)⁻¹ x 1) - cell (x 1) + 2 * cell (x 0) ≠ 1
    rw [h1]
    exact cell_shear _ _

end GroupApproximation.TuckerDrob
