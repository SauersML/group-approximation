/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.Torus

/-!
# The space of the example and the links between its levels

The space is `ℕ × Torus`, a sequence of copies of the torus, called levels. The level with number
`n` has the measure `2 ^ (-n - 1)` times Haar measure. The map `link` is an involution of the space
that exchanges a small part of each level with a small part of the next one:

* let `arc 0, arc 1, ...` be disjoint open strips in the torus, defined by one coordinate, and let
  `low` be the half of the torus where the first coordinate is in `[0, 1/2)`;
* `link` maps the part `arc n ∩ low` of the level `n` onto the part `arc n` of the level `n + 1` by
  doubling the first coordinate, and back by halving it; all other points are fixed.

Doubling maps `[0, 1/2)` onto the circle and doubles lengths, and the level `n + 1` has half the
weight of the level `n`. So `link` preserves the measure (`measurePreserving_link`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped symmDiff ENNReal

noncomputable section

namespace JewettKriegerFreeGroups

/-! ### Halving on the circle -/

/-- The representative of a point of the circle in `[0, 1)`. -/
def rep (t : UnitAddCircle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)

theorem rep_nonneg (t : UnitAddCircle) : 0 ≤ rep t := (AddCircle.equivIco (1 : ℝ) 0 t).2.1

theorem rep_lt_one (t : UnitAddCircle) : rep t < 1 :=
  (AddCircle.equivIco (1 : ℝ) 0 t).2.2.trans_eq (zero_add 1)

theorem coe_rep (t : UnitAddCircle) : ((rep t : ℝ) : UnitAddCircle) = t := AddCircle.coe_equivIco

theorem rep_coe {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : rep (x : UnitAddCircle) = x :=
  congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := x)
    ⟨h0, by rwa [zero_add]⟩)

theorem measurable_rep : Measurable rep :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

/-- The point `1/2` of the circle. -/
def mid : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

theorem mid_ne_zero : mid ≠ 0 := by
  intro h
  have h1 : rep mid = 1 / 2 := rep_coe (by norm_num) (by norm_num)
  have h2 : rep ((0 : ℝ) : UnitAddCircle) = 0 := rep_coe le_rfl zero_lt_one
  rw [AddCircle.coe_zero, ← h, h1] at h2
  norm_num at h2

theorem coe_sub_one (x : ℝ) : ((x - 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

theorem two_smul_coe (x : ℝ) : (2 : ℤ) • (x : UnitAddCircle) = ((2 * x : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_ofNat]

theorem two_smul_mid : (2 : ℤ) • mid = 0 := by
  unfold mid
  rw [two_smul_coe, mul_one_div_cancel two_ne_zero, AddCircle.coe_period]

/-- Halving: the point of `[0, 1/2)` whose double is the given point. -/
def half (t : UnitAddCircle) : UnitAddCircle := ((rep t / 2 : ℝ) : UnitAddCircle)

theorem two_smul_half (t : UnitAddCircle) : (2 : ℤ) • half t = t := by
  unfold half
  rw [two_smul_coe, mul_div_cancel₀ (rep t) two_ne_zero, coe_rep]

theorem measurable_half : Measurable half :=
  AddCircle.measurable_mk'.comp (measurable_rep.div_const 2)

/-- Half of the double of `t` is `t` or `t + 1/2`. -/
theorem half_two_smul (t : UnitAddCircle) :
    half ((2 : ℤ) • t) = t ∨ half ((2 : ℤ) • t) = t + mid := by
  have h0 := rep_nonneg t
  have h1 := rep_lt_one t
  have h2 : (2 : ℤ) • t = ((2 * rep t : ℝ) : UnitAddCircle) := by
    rw [← two_smul_coe, coe_rep]
  rcases lt_or_ge (rep t) (1 / 2) with h | h
  · left
    have h3 : rep ((2 : ℤ) • t) = 2 * rep t := by
      rw [h2]
      exact rep_coe (by linarith) (by linarith)
    unfold half
    rw [h3, mul_div_cancel_left₀ (rep t) two_ne_zero, coe_rep]
  · right
    have h3 : rep ((2 : ℤ) • t) = 2 * rep t - 1 := by
      rw [h2, ← coe_sub_one]
      exact rep_coe (by linarith) (by linarith)
    have h4 : (2 * rep t - 1) / 2 = rep t + 1 / 2 - 1 := by ring
    unfold half
    rw [h3, h4, coe_sub_one, AddCircle.coe_add, coe_rep]
    rfl

/-! ### Doubling and halving on the torus -/

/-- Doubling of the first coordinate. -/
def dbl (z : Torus) : Torus := fun i => if i = (0, 0) then (2 : ℤ) • z (0, 0) else z i

/-- Halving of the first coordinate. -/
def hlf (z : Torus) : Torus := fun i => if i = (0, 0) then half (z (0, 0)) else z i

/-- The part of the torus where the first coordinate is in `[0, 1/2)`. -/
def low : Set Torus := {z | half ((2 : ℤ) • z (0, 0)) = z (0, 0)}

theorem dbl_first (z : Torus) : dbl z (0, 0) = (2 : ℤ) • z (0, 0) := ite_eq_left rfl

theorem dbl_of_ne (z : Torus) {i : Ix} (h : i ≠ (0, 0)) : dbl z i = z i := ite_eq_right h

theorem hlf_first (z : Torus) : hlf z (0, 0) = half (z (0, 0)) := ite_eq_left rfl

theorem hlf_of_ne (z : Torus) {i : Ix} (h : i ≠ (0, 0)) : hlf z i = z i := ite_eq_right h

theorem dbl_hlf (z : Torus) : dbl (hlf z) = z := by
  funext i
  by_cases h : i = (0, 0)
  · rw [h, dbl_first, hlf_first, two_smul_half]
  · rw [dbl_of_ne _ h, hlf_of_ne _ h]

theorem hlf_dbl {z : Torus} (hz : z ∈ low) : hlf (dbl z) = z := by
  funext i
  by_cases h : i = (0, 0)
  · rw [h, hlf_first, dbl_first]
    exact hz
  · rw [hlf_of_ne _ h, dbl_of_ne _ h]

theorem hlf_mem_low (z : Torus) : hlf z ∈ low := by
  change half ((2 : ℤ) • hlf z (0, 0)) = hlf z (0, 0)
  rw [hlf_first, two_smul_half]

theorem continuous_dbl : Continuous dbl := by
  refine continuous_pi fun i => ?_
  by_cases h : i = (0, 0)
  · have h1 : (fun z : Torus => dbl z i) = fun z => (2 : ℤ) • z (0, 0) :=
      funext fun _ => ite_eq_left h
    rw [h1]
    exact continuous_smul_coord 2 (0, 0)
  · have h1 : (fun z : Torus => dbl z i) = fun z => z i := funext fun _ => ite_eq_right h
    rw [h1]
    exact continuous_apply i

theorem measurable_hlf : Measurable hlf := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i = (0, 0)
  · have h1 : (fun z : Torus => hlf z i) = fun z => half (z (0, 0)) := funext fun _ => ite_eq_left h
    rw [h1]
    exact measurable_half.comp (measurable_pi_apply _)
  · have h1 : (fun z : Torus => hlf z i) = fun z => z i := funext fun _ => ite_eq_right h
    rw [h1]
    exact measurable_pi_apply i

/-- Doubling of the first coordinate as a homomorphism. -/
def dblHom : Torus →+ Torus where
  toFun := dbl
  map_zero' := by
    funext i
    by_cases h : i = (0, 0)
    · rw [h, dbl_first]
      exact smul_zero _
    · exact dbl_of_ne _ h
  map_add' z w := by
    funext i
    change dbl (z + w) i = dbl z i + dbl w i
    by_cases h : i = (0, 0)
    · rw [h, dbl_first, dbl_first, dbl_first, Pi.add_apply, smul_add]
    · rw [dbl_of_ne _ h, dbl_of_ne _ h, dbl_of_ne _ h, Pi.add_apply]

theorem measurePreserving_dbl : MeasurePreserving dbl lam lam :=
  AddMonoidHom.measurePreserving (f := dblHom) continuous_dbl (fun z => ⟨hlf z, dbl_hlf z⟩) rfl

theorem measurableSet_low : MeasurableSet low :=
  measurableSet_eq_fun
    (measurable_half.comp (continuous_smul_coord 2 (0, 0)).measurable)
    (measurable_pi_apply _)

/-- The translation of the torus by `1/2` in the first coordinate. -/
def midPoint : Torus := fun i => if i = (0, 0) then mid else 0

theorem add_midPoint_first (z : Torus) : (z + midPoint) (0, 0) = z (0, 0) + mid := by
  have h : midPoint (0, 0) = mid := ite_eq_left rfl
  rw [Pi.add_apply, h]

theorem dbl_add_midPoint (z : Torus) : dbl (z + midPoint) = dbl z := by
  funext i
  by_cases h : i = (0, 0)
  · rw [h, dbl_first, dbl_first, add_midPoint_first, smul_add, two_smul_mid, add_zero]
  · have h1 : midPoint i = 0 := ite_eq_right h
    rw [dbl_of_ne _ h, dbl_of_ne _ h, Pi.add_apply, h1, add_zero]

/-- The translation by `1/2` exchanges `low` with its complement. -/
theorem add_midPoint_mem_low (z : Torus) : z + midPoint ∈ low ↔ z ∉ low := by
  have h1 : z + midPoint ∈ low ↔ half ((2 : ℤ) • z (0, 0)) = z (0, 0) + mid := by
    change half ((2 : ℤ) • (z + midPoint) (0, 0)) = (z + midPoint) (0, 0) ↔ _
    rw [add_midPoint_first, smul_add, two_smul_mid, add_zero]
  rw [h1]
  constructor
  · intro h2 h3
    have h4 : z (0, 0) = z (0, 0) + mid := (Eq.symm h3).trans h2
    exact mid_ne_zero (left_eq_add.mp h4)
  · intro h2
    exact (half_two_smul (z (0, 0))).resolve_left h2

/-- **Doubling maps `low` onto the torus and doubles the measure.** -/
theorem lam_low_inter {E : Set Torus} (hE : MeasurableSet E) :
    lam (low ∩ dbl ⁻¹' E) = 2⁻¹ * lam E := by
  have hD : MeasurableSet (dbl ⁻¹' E) := continuous_dbl.measurable hE
  have h1 : lam (dbl ⁻¹' E) = lam E := measurePreserving_dbl.measure_preimage hE.nullMeasurableSet
  have h2 : lam (dbl ⁻¹' E \ low) = lam (low ∩ dbl ⁻¹' E) := by
    rw [← (measurePreserving_add_right lam midPoint).measure_preimage
      (measurableSet_low.inter hD).nullMeasurableSet]
    congr 1
    ext z
    change (dbl z ∈ E ∧ z ∉ low) ↔ (z + midPoint ∈ low ∧ dbl (z + midPoint) ∈ E)
    rw [add_midPoint_mem_low, dbl_add_midPoint]
    exact and_comm
  have h3 : lam (dbl ⁻¹' E ∩ low) + lam (dbl ⁻¹' E \ low) = lam (dbl ⁻¹' E) :=
    measure_inter_add_sdiff _ measurableSet_low
  rw [h2, h1, Set.inter_comm (dbl ⁻¹' E) low, ← two_mul] at h3
  rw [← h3, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-! ### The strips -/

/-- Disjoint strips in the torus, defined by the coordinate `(1, 0)`. -/
def arc (n : ℕ) : Set Torus :=
  {z | 1 / ((n : ℝ) + 2) < rep (z (1, 0)) ∧ rep (z (1, 0)) < 1 / ((n : ℝ) + 1)}

theorem measurable_rep_apply (i : Ix) : Measurable fun z : Torus => rep (z i) :=
  measurable_rep.comp (measurable_pi_apply i)

theorem measurableSet_arc (n : ℕ) : MeasurableSet (arc n) :=
  (measurableSet_lt measurable_const (measurable_rep_apply _)).inter
    (measurableSet_lt (measurable_rep_apply _) measurable_const)

theorem arc_disjoint_of_lt {n m : ℕ} (h : n < m) {z : Torus} (hn : z ∈ arc n) : z ∉ arc m := by
  intro hm
  have h1 : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr h
    rw [Nat.cast_add_one] at h2
    linarith
  have h3 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) h1
  have h4 := hn.1
  have h5 := hm.2
  linarith

theorem arc_unique {n m : ℕ} {z : Torus} (hn : z ∈ arc n) (hm : z ∈ arc m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd hm (arc_disjoint_of_lt h hn)
  · exact h
  · exact absurd hn (arc_disjoint_of_lt h hm)

theorem dbl_mem_arc {n : ℕ} {z : Torus} : dbl z ∈ arc n ↔ z ∈ arc n := by
  have h : dbl z (1, 0) = z (1, 0) := dbl_of_ne z (by decide)
  change (_ < rep (dbl z (1, 0)) ∧ rep (dbl z (1, 0)) < _) ↔ _
  rw [h]
  exact Iff.rfl

theorem hlf_mem_arc {n : ℕ} {z : Torus} : hlf z ∈ arc n ↔ z ∈ arc n := by
  rw [← dbl_mem_arc, dbl_hlf]

/-- The strips have positive measure. -/
theorem lam_arc_ne_zero (n : ℕ) : lam (arc n) ≠ 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have h1 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  let J : Set UnitAddCircle :=
    ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  have hJ : IsOpen J := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr h1
  have hc : Continuous fun z : Torus => z (1, 0) := continuous_apply ((1, 0) : Ix)
  have hU : IsOpen {z : Torus | z (1, 0) ∈ J} := hJ.preimage hc
  have hsub : {z : Torus | z (1, 0) ∈ J} ⊆ arc n := by
    rintro z ⟨y, hy, hyz⟩
    have h3 : rep (z (1, 0)) = y := by
      rw [← hyz]
      exact rep_coe (h0.le.trans hy.1.le) (hy.2.trans_le h2)
    change _ < rep (z (1, 0)) ∧ rep (z (1, 0)) < _
    rw [h3]
    exact hy
  have hpos : 0 < lam {z : Torus | z (1, 0) ∈ J} :=
    hU.measure_pos lam ⟨fun _ => (x : UnitAddCircle), x, hx, rfl⟩
  exact (hpos.trans_le (measure_mono hsub)).ne'

/-- The measures of the strips tend to zero. -/
theorem tendsto_lam_arc : Tendsto (fun n => lam (arc n)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
  have hd : Pairwise (Function.onFun Disjoint arc) := fun _ _ hnm =>
    Set.disjoint_left.mpr fun _ hn hm => hnm (arc_unique hn hm)
  rw [← measure_iUnion hd measurableSet_arc]
  exact measure_ne_top _ _

/-! ### The space -/

/-- The space of the example, a sequence of copies of the torus. -/
abbrev Space := ℕ × Torus

/-- The part of a set in one level. -/
def lev (n : ℕ) (S : Set Space) : Set Torus := {z | (n, z) ∈ S}

theorem measurableSet_lev (n : ℕ) {S : Set Space} (hS : MeasurableSet S) :
    MeasurableSet (lev n S) := measurable_prodMk_left hS

/-- A set is measurable if its part in each level is. -/
theorem measurableSet_of_lev {S : Set Space} (h : ∀ n, MeasurableSet (lev n S)) :
    MeasurableSet S := by
  have h1 : S = ⋃ n, {n} ×ˢ lev n S := by
    ext ⟨n, z⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨n, rfl, hz⟩
    · rintro ⟨m, hm, hz⟩
      rw [hm]
      exact hz
  rw [h1]
  exact MeasurableSet.iUnion fun n => (measurableSet_singleton n).prod (h n)

/-- The measure: the level `n` has the weight `2 ^ (-n - 1)`. -/
def mu : Measure Space :=
  Measure.sum fun n => ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • lam.map (Prod.mk n)

theorem mu_apply {S : Set Space} (hS : MeasurableSet S) :
    mu S = ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * lam (lev n S) := by
  unfold mu
  rw [Measure.sum_apply _ hS]
  refine tsum_congr fun _ => ?_
  rw [smul_apply, Measure.map_apply measurable_prodMk_left hS, smul_eq_mul]
  rfl

instance : IsProbabilityMeasure mu := by
  refine ⟨?_⟩
  have h : ∀ n, lam (lev n (Set.univ : Set Space)) = 1 := fun _ => measure_univ
  rw [mu_apply MeasurableSet.univ]
  simp only [h, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem weight_ne_zero (n : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ≠ 0 :=
  pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

/-- A measurable set is null if and only if its part in every level is null. -/
theorem mu_eq_zero_iff {S : Set Space} (hS : MeasurableSet S) :
    mu S = 0 ↔ ∀ n, lam (lev n S) = 0 := by
  rw [mu_apply hS, tsum_eq_zero_iff]
  exact forall_congr' fun n => by rw [mul_eq_zero, or_iff_right (weight_ne_zero n)]

/-! ### The links -/

/-- The points that are linked to the next level. -/
def up : Set Space := {x | x.2 ∈ arc x.1 ∧ x.2 ∈ low}

/-- The points that are linked to the previous level. -/
def down : Set Space := {x | ∃ k, x.1 = k + 1 ∧ x.2 ∈ arc k}

theorem up_disjoint_down {x : Space} (h : x ∈ up) : x ∉ down := by
  rintro ⟨k, hk, hx⟩
  have h1 := arc_unique h.1 hx
  omega

theorem lev_down_zero : lev 0 down = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨k, hk, _⟩ => Nat.succ_ne_zero k hk.symm

theorem lev_down_succ (n : ℕ) : lev (n + 1) down = arc n := by
  ext z
  constructor
  · rintro ⟨k, hk, hz⟩
    have h1 : n + 1 = k + 1 := hk
    have h2 : n = k := by omega
    rw [h2]
    exact hz
  · intro hz
    exact ⟨n, rfl, hz⟩

theorem measurableSet_up : MeasurableSet up :=
  measurableSet_of_lev fun n => (measurableSet_arc n).inter measurableSet_low

theorem measurableSet_down : MeasurableSet down := by
  refine measurableSet_of_lev fun n => ?_
  cases n with
  | zero =>
    rw [lev_down_zero]
    exact MeasurableSet.empty
  | succ n =>
    rw [lev_down_succ]
    exact measurableSet_arc n

open Classical in
/-- **The links.** The part `arc n ∩ low` of the level `n` and the part `arc n` of the level
`n + 1` are exchanged; all other points are fixed. -/
def link (x : Space) : Space :=
  if x ∈ up then (x.1 + 1, dbl x.2) else if x ∈ down then (x.1 - 1, hlf x.2) else x

theorem link_up {n : ℕ} {z : Torus} (h : z ∈ arc n) (hl : z ∈ low) :
    link (n, z) = (n + 1, dbl z) := by
  have h1 : ((n, z) : Space) ∈ up := ⟨h, hl⟩
  unfold link
  exact ite_eq_left h1

theorem link_down {n : ℕ} {z : Torus} (h : z ∈ arc n) : link (n + 1, z) = (n, hlf z) := by
  have h1 : ((n + 1, z) : Space) ∈ down := ⟨n, rfl, h⟩
  have h2 : ((n + 1, z) : Space) ∉ up := fun h2 => up_disjoint_down h2 h1
  unfold link
  exact (ite_eq_right h2).trans (ite_eq_left h1)

theorem link_fix {x : Space} (h1 : x ∉ up) (h2 : x ∉ down) : link x = x := by
  unfold link
  rw [ite_eq_right h1, ite_eq_right h2]

/-- The links are an involution. -/
theorem link_link (x : Space) : link (link x) = x := by
  by_cases h1 : x ∈ up
  · obtain ⟨n, z⟩ := x
    have hz : z ∈ arc n := h1.1
    have hl : z ∈ low := h1.2
    rw [link_up hz hl, link_down (dbl_mem_arc.mpr hz), hlf_dbl hl]
  · by_cases h2 : x ∈ down
    · obtain ⟨n, z⟩ := x
      obtain ⟨k, hk, hz⟩ := h2
      have hk' : n = k + 1 := hk
      have hz' : z ∈ arc k := hz
      rw [hk', link_down hz', link_up (hlf_mem_arc.mpr hz') (hlf_mem_low z), dbl_hlf]
    · rw [link_fix h1 h2, link_fix h1 h2]

theorem measurable_link : Measurable link := by
  have h1 : Measurable fun x : Space => ((x.1 + 1, dbl x.2) : Space) :=
    ((measurable_of_countable fun n : ℕ => n + 1).comp measurable_fst).prodMk
      (continuous_dbl.measurable.comp measurable_snd)
  have h2 : Measurable fun x : Space => ((x.1 - 1, hlf x.2) : Space) :=
    ((measurable_of_countable fun n : ℕ => n - 1).comp measurable_fst).prodMk
      (measurable_hlf.comp measurable_snd)
  unfold link
  exact Measurable.ite measurableSet_up h1 (Measurable.ite measurableSet_down h2 measurable_id)

/-- The links do not change the second factor of the torus. -/
theorem link_second (x : Space) (i : Fin 2) : (link x).2 (i, 1) = x.2 (i, 1) := by
  have hi : ((i, 1) : Ix) ≠ (0, 0) := fun h => one_ne_zero (congrArg Prod.snd h)
  by_cases h1 : x ∈ up
  · obtain ⟨n, z⟩ := x
    have hz : z ∈ arc n := h1.1
    have hl : z ∈ low := h1.2
    rw [link_up hz hl]
    exact dbl_of_ne z hi
  · by_cases h2 : x ∈ down
    · obtain ⟨n, z⟩ := x
      obtain ⟨k, hk, hz⟩ := h2
      have hk' : n = k + 1 := hk
      have hz' : z ∈ arc k := hz
      rw [hk', link_down hz']
      exact hlf_of_ne z hi
    · rw [link_fix h1 h2]

/-- The one identity behind the invariance of the measure. -/
theorem mu_up_inter {E : Set Space} (hE : MeasurableSet E) :
    mu (up ∩ link ⁻¹' E) = mu (down ∩ E) := by
  have h0 : lev 0 (down ∩ E) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    have h1 : z ∈ lev 0 down := hz.1
    rw [lev_down_zero] at h1
    exact h1
  have hR : ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * lam (lev n (down ∩ E)) =
      ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1 + 1) * lam (lev (n + 1) (down ∩ E)) := by
    have h : ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * lam (lev n (down ∩ E)) =
        (2 : ℝ≥0∞)⁻¹ ^ (0 + 1) * lam (lev 0 (down ∩ E)) +
          ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1 + 1) * lam (lev (n + 1) (down ∩ E)) :=
      tsum_eq_zero_add' CompleteLattice.summable
    rw [h, h0, measure_empty, mul_zero, zero_add]
  rw [mu_apply (measurableSet_up.inter (measurable_link hE)),
    mu_apply (measurableSet_down.inter hE), hR]
  refine tsum_congr fun n => ?_
  have h1 : lev n (up ∩ link ⁻¹' E) = low ∩ dbl ⁻¹' (arc n ∩ lev (n + 1) E) := by
    ext z
    constructor
    · rintro ⟨⟨hz, hl⟩, hE'⟩
      have h2 : link (n, z) ∈ E := hE'
      rw [link_up hz hl] at h2
      exact ⟨hl, dbl_mem_arc.mpr hz, h2⟩
    · rintro ⟨hl, hz, hE'⟩
      have hz' : z ∈ arc n := dbl_mem_arc.mp hz
      refine ⟨⟨hz', hl⟩, ?_⟩
      change link (n, z) ∈ E
      rw [link_up hz' hl]
      exact hE'
  have h2 : lev (n + 1) (down ∩ E) = arc n ∩ lev (n + 1) E := by
    rw [← lev_down_succ]
    rfl
  rw [h1, h2, lam_low_inter ((measurableSet_arc n).inter (measurableSet_lev _ hE)), ← mul_assoc,
    ← pow_succ]

/-- The measure of a set is the sum of the measures of three parts. -/
theorem mu_three_parts (S : Set Space) :
    mu S = mu (up ∩ S) + mu (down ∩ S) + mu ((S \ up) \ down) := by
  have h1 : mu (S ∩ up) + mu (S \ up) = mu S := measure_inter_add_sdiff _ measurableSet_up
  have h2 : mu ((S \ up) ∩ down) + mu ((S \ up) \ down) = mu (S \ up) :=
    measure_inter_add_sdiff _ measurableSet_down
  have h3 : (S \ up) ∩ down = down ∩ S := by
    ext x
    constructor
    · rintro ⟨⟨hS, -⟩, hd⟩
      exact ⟨hd, hS⟩
    · rintro ⟨hd, hS⟩
      exact ⟨⟨hS, fun hu => up_disjoint_down hu hd⟩, hd⟩
  rw [← h1, ← h2, h3, Set.inter_comm S up, add_assoc]

/-- **The links preserve the measure.** -/
theorem measurePreserving_link : MeasurePreserving link mu mu := by
  refine ⟨measurable_link, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply measurable_link hS]
  have h1 : link ⁻¹' (link ⁻¹' S) = S := by
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, link_link]
  have h2 := mu_up_inter hS
  have h3 := mu_up_inter (measurable_link hS)
  rw [h1] at h3
  have h4 : ((link ⁻¹' S) \ up) \ down = (S \ up) \ down := by
    ext x
    constructor
    · rintro ⟨⟨hx, hu⟩, hd⟩
      have hx' : link x ∈ S := hx
      rw [link_fix hu hd] at hx'
      exact ⟨⟨hx', hu⟩, hd⟩
    · rintro ⟨⟨hx, hu⟩, hd⟩
      refine ⟨⟨?_, hu⟩, hd⟩
      change link x ∈ S
      rw [link_fix hu hd]
      exact hx
  rw [mu_three_parts (link ⁻¹' S), mu_three_parts S, h4, h2, ← h3,
    add_comm (mu (down ∩ S))]

end JewettKriegerFreeGroups
