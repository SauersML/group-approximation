/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Basic

/-!
# The double of a compact domain is a closed manifold

Let `Φ` be a continuous function on a finite dimensional space `E`.  Suppose that near every zero
`x` there is a vector `w` along which `Φ` grows with speed one: `Φ (y + t • w) = Φ y + t` for `y`
near `x` and `t` near `0` (`GrowsAlong`).  Then the zero set of `Φ` is a manifold of dimension
`dim E - 1` (`zeroChartedSpace`).  The chart at `x` is the projection along `w` to a hyperplane; its
inverse takes a point `u` near `x` on the line over `v` to `u - Φ u • w`.  No inverse function
theorem and no monotonicity is needed.

For the double of a domain `D : Domain ι` the function is `max (H z) (|y| - 1)`, and the vector at
`(z, y)` is `D.dir z` where `H z = 0`, together with the sign of `y` where `|y| = 1`.  So
`D.double` is a compact Hausdorff space with charts in `ℝᵐ`, where `m` is the number of coordinates
(`Domain.double_closed_manifold`), and it is connected if `D.carrier` is and `m` is not zero.  For
`m = 0` the double consists of two points.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open Topology

noncomputable section

/-! ## Zero sets of functions that grow with speed one -/

section ZeroSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near `x` the function `Φ` grows with speed one in the direction `w`. -/
def GrowsAlong (Φ : E → ℝ) (x w : E) : Prop :=
  ∀ᶠ q : E × ℝ in 𝓝 (x, 0), Φ (q.1 + q.2 • w) = Φ q.1 + q.2

theorem GrowsAlong.ne_zero {Φ : E → ℝ} {x w : E} (h : GrowsAlong Φ x w) : w ≠ 0 := by
  rintro rfl
  have hc : Continuous fun t : ℝ ↦ (x, t) := continuous_const.prodMk continuous_id
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, Φ (x + t • (0 : E)) = Φ x + t := (hc.tendsto 0).eventually h
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, t = 0 := h1.mono fun t ht ↦ by
    rw [smul_zero, add_zero] at ht
    linarith
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have h4 : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h5 : ε / 2 = 0 := h3 h4
  linarith

/-- The data of a chart near `x`: a direction `w`, a linear function `l` with `l w = 1`, and an open
set of pairs `(y, t)` for which `Φ` grows with speed one from `y` to `y + t • w`. -/
structure Slice (Φ : C(E, ℝ)) (x : E) where
  w : E
  l : E →L[ℝ] ℝ
  l_w : l w = 1
  O : Set (E × ℝ)
  isOpen_O : IsOpen O
  mem_O : (x, (0 : ℝ)) ∈ O
  grow : ∀ q ∈ O, Φ (q.1 + q.2 • w) = Φ q.1 + q.2

theorem GrowsAlong.exists_slice {Φ : C(E, ℝ)} {x w : E} (h : GrowsAlong Φ x w) :
    Nonempty (Slice Φ x) := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) h.ne_zero
  obtain ⟨O, hO, hO', hx⟩ := eventually_nhds_iff.1 h
  exact ⟨⟨w, l, hl, O, hO', hx, hO⟩⟩

namespace Slice

variable {Φ : C(E, ℝ)} {x : E} (s : Slice Φ x)

/-- The hyperplane that carries the chart. -/
abbrev plane : Submodule ℝ E := LinearMap.ker s.l.toLinearMap

theorem l_coe (v : s.plane) : s.l v.1 = 0 := LinearMap.mem_ker.1 v.2

theorem l_smul (a : ℝ) : s.l (a • s.w) = a := by
  rw [map_smul, s.l_w, smul_eq_mul, mul_one]

/-- The projection to the hyperplane along `w`. -/
def proj (y : E) : s.plane := ⟨y - s.l y • s.w, LinearMap.mem_ker.2 (by
  change s.l (y - s.l y • s.w) = 0
  rw [map_sub, s.l_smul, sub_self])⟩

/-- The point over `v` at the height of `x`. -/
def up (v : s.plane) : E := v.1 + s.l x • s.w

/-- The zero of `Φ` over `v`. -/
def lift (v : s.plane) : E := s.up v - Φ (s.up v) • s.w

theorem continuous_proj : Continuous s.proj := by
  have h : Continuous fun y ↦ y - s.l y • s.w :=
    continuous_id.sub (s.l.continuous.smul continuous_const)
  exact h.subtype_mk _

theorem continuous_up : Continuous s.up := continuous_subtypeVal.add continuous_const

theorem continuous_lift : Continuous s.lift :=
  s.continuous_up.sub ((Φ.continuous.comp s.continuous_up).smul continuous_const)

theorem up_proj (y : E) : s.up (s.proj y) = y + (s.l x - s.l y) • s.w := by
  change y - s.l y • s.w + s.l x • s.w = y + (s.l x - s.l y) • s.w
  rw [sub_smul]
  abel

theorem lift_eq (v : s.plane) : s.lift v = v.1 + (s.l x - Φ (s.up v)) • s.w := by
  change v.1 + s.l x • s.w - Φ (s.up v) • s.w = v.1 + (s.l x - Φ (s.up v)) • s.w
  rw [sub_smul]
  abel

theorem l_lift (v : s.plane) : s.l (s.lift v) = s.l x - Φ (s.up v) := by
  rw [lift_eq, map_add, s.l_coe, s.l_smul, zero_add]

theorem proj_lift (v : s.plane) : s.proj (s.lift v) = v := by
  refine Subtype.ext ?_
  change s.lift v - s.l (s.lift v) • s.w = v.1
  rw [s.l_lift, s.lift_eq, add_sub_cancel_right]

/-- The points of `E` for which the chart is good. -/
def dom : Set E := {y | (y, s.l x - s.l y) ∈ s.O ∧
  (y + (s.l x - s.l y) • s.w, -(s.l x - s.l y)) ∈ s.O}

/-- The points of the hyperplane for which the inverse of the chart is good. -/
def cod : Set s.plane := {v | (s.lift v, Φ (s.up v)) ∈ s.O ∧ (s.up v, -Φ (s.up v)) ∈ s.O}

theorem self_mem_dom : x ∈ s.dom := by
  have h : (x + (s.l x - s.l x) • s.w, -(s.l x - s.l x)) = (x, (0 : ℝ)) := by
    rw [sub_self, zero_smul, add_zero, neg_zero]
  refine ⟨?_, ?_⟩
  · rw [sub_self]
    exact s.mem_O
  · rw [h]
    exact s.mem_O

theorem isOpen_dom : IsOpen s.dom := by
  have h1 : Continuous fun y ↦ s.l x - s.l y := continuous_const.sub s.l.continuous
  have h2 : Continuous fun y ↦ (y, s.l x - s.l y) := continuous_id.prodMk h1
  have h3 : Continuous fun y ↦ (y + (s.l x - s.l y) • s.w, -(s.l x - s.l y)) :=
    (continuous_id.add (h1.smul continuous_const)).prodMk h1.neg
  exact (s.isOpen_O.preimage h2).inter (s.isOpen_O.preimage h3)

theorem isOpen_cod : IsOpen s.cod := by
  have h1 : Continuous fun v ↦ Φ (s.up v) := Φ.continuous.comp s.continuous_up
  have h2 : Continuous fun v ↦ (s.lift v, Φ (s.up v)) := s.continuous_lift.prodMk h1
  have h3 : Continuous fun v ↦ (s.up v, -Φ (s.up v)) := s.continuous_up.prodMk h1.neg
  exact (s.isOpen_O.preimage h2).inter (s.isOpen_O.preimage h3)

/-- Over a zero `y` of `Φ` in the domain, the height that `Φ` sees is the height of `x` over
`y`. -/
theorem apply_up_proj {y : E} (hy : Φ y = 0) (hd : y ∈ s.dom) :
    Φ (s.up (s.proj y)) = s.l x - s.l y := by
  have h : Φ (y + (s.l x - s.l y) • s.w) = Φ y + (s.l x - s.l y) := s.grow _ hd.1
  rw [s.up_proj, h, hy, zero_add]

theorem lift_proj {y : E} (hy : Φ y = 0) (hd : y ∈ s.dom) : s.lift (s.proj y) = y := by
  change s.up (s.proj y) - Φ (s.up (s.proj y)) • s.w = y
  rw [s.apply_up_proj hy hd, s.up_proj, add_sub_cancel_right]

theorem proj_mem_cod {y : E} (hy : Φ y = 0) (hd : y ∈ s.dom) : s.proj y ∈ s.cod := by
  refine ⟨?_, ?_⟩
  · rw [s.lift_proj hy hd, s.apply_up_proj hy hd]
    exact hd.1
  · rw [s.apply_up_proj hy hd, s.up_proj]
    exact hd.2

theorem apply_lift {v : s.plane} (hv : v ∈ s.cod) : Φ (s.lift v) = 0 := by
  have h : Φ (s.up v + (-Φ (s.up v)) • s.w) = Φ (s.up v) + -Φ (s.up v) := s.grow _ hv.2
  have h1 : s.lift v = s.up v + (-Φ (s.up v)) • s.w := by
    rw [neg_smul, ← sub_eq_add_neg]
    rfl
  rw [h1, h, add_neg_cancel]

theorem lift_mem_dom {v : s.plane} (hv : v ∈ s.cod) : s.lift v ∈ s.dom := by
  have h1 : s.l x - s.l (s.lift v) = Φ (s.up v) := by
    rw [s.l_lift, sub_sub_cancel]
  have h2 : s.lift v + Φ (s.up v) • s.w = s.up v := sub_add_cancel _ _
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact hv.1
  · rw [h1, h2]
    exact hv.2

open Classical in
/-- The inverse of the chart; outside of its domain it has the value `p`. -/
def inv (p : {y | Φ y = 0}) (v : s.plane) : {y | Φ y = 0} :=
  if hv : v ∈ s.cod then ⟨s.lift v, s.apply_lift hv⟩ else p

theorem inv_val (p : {y | Φ y = 0}) {v : s.plane} (hv : v ∈ s.cod) :
    (s.inv p v).1 = s.lift v := by
  have h : s.inv p v = ⟨s.lift v, s.apply_lift hv⟩ := dite_eq_left hv
  exact congrArg Subtype.val h

theorem continuousOn_inv (p : {y | Φ y = 0}) : ContinuousOn (s.inv p) s.cod := by
  have h : ContinuousOn (Subtype.val ∘ s.inv p) s.cod :=
    s.continuous_lift.continuousOn.congr fun _ hv ↦ s.inv_val p hv
  exact IsInducing.subtypeVal.continuousOn_iff.2 h

/-- The chart of the zero set of `Φ`. -/
def chart (p : {y | Φ y = 0}) : OpenPartialHomeomorph {y | Φ y = 0} s.plane where
  toFun y := s.proj y.1
  invFun := s.inv p
  source := {y | y.1 ∈ s.dom}
  target := s.cod
  map_source' := fun y hy ↦ s.proj_mem_cod y.2 hy
  map_target' := fun v hv ↦ by
    change (s.inv p v).1 ∈ s.dom
    rw [s.inv_val p hv]
    exact s.lift_mem_dom hv
  left_inv' := fun y hy ↦
    Subtype.ext ((s.inv_val p (s.proj_mem_cod y.2 hy)).trans (s.lift_proj y.2 hy))
  right_inv' := fun v hv ↦ by
    rw [s.inv_val p hv]
    exact s.proj_lift v
  open_source := s.isOpen_dom.preimage continuous_subtypeVal
  open_target := s.isOpen_cod
  continuousOn_toFun := (s.continuous_proj.comp continuous_subtypeVal).continuousOn
  continuousOn_invFun := s.continuousOn_inv p

theorem finrank_plane [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1) :
    Module.finrank ℝ s.plane = n := by
  have h1 : LinearMap.range s.l.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 fun a ↦ ⟨a • s.w, s.l_smul a⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker s.l.toLinearMap
  rw [h1, finrank_top, Module.finrank_self, hn] at h2
  change Module.finrank ℝ (LinearMap.ker s.l.toLinearMap) = n
  omega

/-- The hyperplane with coordinates. -/
def coords [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1) :
    s.plane ≃ₜ EuclideanSpace ℝ (Fin n) :=
  have h : Module.finrank ℝ s.plane = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    (s.finrank_plane hn).trans finrank_euclideanSpace_fin.symm
  (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph

end Slice

section Charts

variable [FiniteDimensional ℝ E] {Φ : C(E, ℝ)} (h : ∀ x, Φ x = 0 → ∃ w, GrowsAlong Φ x w) {n : ℕ}
  (hn : Module.finrank ℝ E = n + 1)

/-- A slice at a zero of `Φ`. -/
def sliceAt (p : {y | Φ y = 0}) : Slice Φ p.1 :=
  (h p.1 p.2).choose_spec.exists_slice.some

/-- The chart at a zero of `Φ`. -/
def zeroChart (p : {y | Φ y = 0}) :
    OpenPartialHomeomorph {y | Φ y = 0} (EuclideanSpace ℝ (Fin n)) :=
  ((sliceAt h p).chart p).transHomeomorph ((sliceAt h p).coords hn)

theorem mem_zeroChart_source (p : {y | Φ y = 0}) : p ∈ (zeroChart h hn p).source :=
  (sliceAt h p).self_mem_dom

/-- **The zero set is a manifold.**  If `Φ` grows with speed one along some vector near each of its
zeros, the zero set has charts in the Euclidean space of dimension `dim E - 1`. -/
abbrev zeroChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) {y | Φ y = 0} where
  atlas := Set.range (zeroChart h hn)
  chartAt := zeroChart h hn
  mem_chart_source := mem_zeroChart_source h hn
  chart_mem_atlas := fun p ↦ ⟨p, rfl⟩

end Charts

end ZeroSet

/-! ## The double -/

/-- Near a number `y` with `|y| = 1` the absolute value grows with speed one in the direction
`y`. -/
theorem eventually_abs_add {X : Type*} [TopologicalSpace X] {a t : X → ℝ} (ha : Continuous a)
    (ht : Continuous t) {q₀ : X} (hy : |a q₀| = 1) (h0 : t q₀ = 0) :
    ∀ᶠ q in 𝓝 q₀, |a q + t q * a q₀| = |a q| + t q := by
  have hs : Continuous fun q ↦ a q + t q * a q₀ := ha.add (ht.mul continuous_const)
  rcases eq_or_eq_neg_of_abs_eq hy with h | h
  · have h1 : ∀ᶠ q in 𝓝 q₀, 0 < a q :=
      continuousAt_const.eventually_lt ha.continuousAt (by rw [h]; norm_num)
    have h2 : ∀ᶠ q in 𝓝 q₀, 0 < a q + t q * a q₀ :=
      continuousAt_const.eventually_lt hs.continuousAt (by rw [h, h0]; norm_num)
    filter_upwards [h1, h2] with q h3 h4
    rw [abs_of_pos h3, abs_of_pos h4, h, mul_one]
  · have h1 : ∀ᶠ q in 𝓝 q₀, a q < 0 :=
      ha.continuousAt.eventually_lt continuousAt_const (by rw [h]; norm_num)
    have h2 : ∀ᶠ q in 𝓝 q₀, a q + t q * a q₀ < 0 :=
      hs.continuousAt.eventually_lt continuousAt_const (by rw [h, h0]; norm_num)
    filter_upwards [h1, h2] with q h3 h4
    rw [abs_of_neg h3, abs_of_neg h4, h]
    ring

namespace Domain

variable {ι : Type} [Fintype ι] (D : Domain ι)

/-- The function whose zero set is the double. -/
def doubleHeight : C((ι → ℝ) × ℝ, ℝ) where
  toFun p := max (D.H p.1) (|p.2| - 1)
  continuous_toFun :=
    (D.H.continuous.comp continuous_fst).max (continuous_snd.abs.sub continuous_const)

variable {D} in
theorem mem_double {z : ι → ℝ} {y : ℝ} : (z, y) ∈ D.double ↔ max (D.H z) (|y| - 1) = 0 := Iff.rfl

variable {D} in
theorem H_le_of_mem_double {z : ι → ℝ} {y : ℝ} (h : (z, y) ∈ D.double) : D.H z ≤ 0 :=
  (le_max_left _ _).trans_eq (mem_double.1 h)

variable {D} in
theorem abs_le_of_mem_double {z : ι → ℝ} {y : ℝ} (h : (z, y) ∈ D.double) : |y| ≤ 1 := by
  have h1 : |y| - 1 ≤ 0 := (le_max_right (D.H z) _).trans_eq (mem_double.1 h)
  linarith

variable {D} in
/-- Over the interior of the domain the double has only a top and a bottom. -/
theorem abs_eq_of_mem_double {z : ι → ℝ} {y : ℝ} (h : (z, y) ∈ D.double) (hz : D.H z < 0) :
    |y| = 1 := by
  refine le_antisymm (abs_le_of_mem_double h) (not_lt.1 fun h1 ↦ ?_)
  exact absurd (mem_double.1 h) (max_lt hz (sub_neg.2 h1)).ne

variable {D} in
theorem mem_double_of_abs {z : ι → ℝ} {y : ℝ} (hz : D.H z ≤ 0) (hy : |y| = 1) :
    (z, y) ∈ D.double := by
  rw [mem_double, hy, sub_self]
  exact max_eq_right hz

variable {D} in
theorem mem_double_of_side {z : ι → ℝ} {y : ℝ} (hz : D.H z = 0) (hy : |y| ≤ 1) :
    (z, y) ∈ D.double := by
  rw [mem_double, hz]
  exact max_eq_left (sub_nonpos.2 hy)

/-- Near each point of the double its function grows with speed one along some vector. -/
theorem exists_growsAlong (p : (ι → ℝ) × ℝ) (hp : D.doubleHeight p = 0) :
    ∃ w, GrowsAlong D.doubleHeight p w := by
  obtain ⟨z, y⟩ := p
  have hm : (z, y) ∈ D.double := hp
  have cz : Continuous fun q : ((ι → ℝ) × ℝ) × ℝ ↦ q.1.1 := continuous_fst.comp continuous_fst
  have cy : Continuous fun q : ((ι → ℝ) × ℝ) × ℝ ↦ q.1.2 := continuous_snd.comp continuous_fst
  have ct : Continuous fun q : ((ι → ℝ) × ℝ) × ℝ ↦ q.2 := continuous_snd
  have cH : Continuous fun q : ((ι → ℝ) × ℝ) × ℝ ↦ D.H q.1.1 := D.H.continuous.comp cz
  have cb : Continuous fun q : ((ι → ℝ) × ℝ) × ℝ ↦ |q.1.2| - 1 := cy.abs.sub continuous_const
  -- the direction of the domain, where `H z = 0`
  have hA : D.H z = 0 → ∀ᶠ q : ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((z, y), 0),
      D.H (q.1.1 + q.2 • D.dir z) = D.H q.1.1 + q.2 := by
    intro h0
    have h1 : |D.H z| < D.c := by
      rw [h0, abs_zero]
      exact D.c_pos
    have h2 : Continuous fun q : ((ι → ℝ) × ℝ) × ℝ ↦ (z, q.1.1, q.2) :=
      continuous_const.prodMk (cz.prodMk ct)
    have h3 := (h2.tendsto ((z, y), (0 : ℝ))).eventually (D.shift z h1)
    exact h3
  -- the last coordinate, where `|y| = 1`
  have hB : |y| = 1 → ∀ᶠ q : ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((z, y), 0),
      |q.1.2 + q.2 * y| = |q.1.2| + q.2 := fun h1 ↦
    eventually_abs_add (q₀ := ((z, y), (0 : ℝ))) cy ct h1 rfl
  rcases (H_le_of_mem_double hm).lt_or_eq with hz | hz
  · have hy : |y| = 1 := abs_eq_of_mem_double hm hz
    have h1 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((z, y), 0), D.H q.1.1 < |q.1.2| - 1 :=
      cH.continuousAt.eventually_lt cb.continuousAt (by
        change D.H z < |y| - 1
        rw [hy, sub_self]
        exact hz)
    have h2 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((z, y), 0), D.H q.1.1 < |q.1.2| - 1 + q.2 :=
      cH.continuousAt.eventually_lt (cb.add ct).continuousAt (by
        change D.H z < |y| - 1 + 0
        rw [hy, sub_self, add_zero]
        exact hz)
    refine ⟨(0, y), ?_⟩
    unfold GrowsAlong
    filter_upwards [h1, h2, hB hy] with q h3 h4 h5
    change max (D.H (q.1.1 + q.2 • (0 : ι → ℝ))) (|q.1.2 + q.2 * y| - 1) =
      max (D.H q.1.1) (|q.1.2| - 1) + q.2
    have h6 : |q.1.2| + q.2 - 1 = |q.1.2| - 1 + q.2 := by ring
    rw [smul_zero, add_zero, h5, h6, max_eq_right h3.le, max_eq_right h4.le]
  · rcases (abs_le_of_mem_double hm).lt_or_eq with hy | hy
    · have h1 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((z, y), 0), |q.1.2| - 1 < D.H q.1.1 :=
        cb.continuousAt.eventually_lt cH.continuousAt (by
          change |y| - 1 < D.H z
          rw [hz]
          exact sub_neg.2 hy)
      have h2 : ∀ᶠ q : ((ι → ℝ) × ℝ) × ℝ in 𝓝 ((z, y), 0), |q.1.2| - 1 < D.H q.1.1 + q.2 :=
        cb.continuousAt.eventually_lt (cH.add ct).continuousAt (by
          change |y| - 1 < D.H z + 0
          rw [hz, add_zero]
          exact sub_neg.2 hy)
      refine ⟨(D.dir z, 0), ?_⟩
      unfold GrowsAlong
      filter_upwards [h1, h2, hA hz] with q h3 h4 h5
      change max (D.H (q.1.1 + q.2 • D.dir z)) (|q.1.2 + q.2 * 0| - 1) =
        max (D.H q.1.1) (|q.1.2| - 1) + q.2
      rw [mul_zero, add_zero, h5, max_eq_left h3.le, max_eq_left h4.le]
    · refine ⟨(D.dir z, y), ?_⟩
      unfold GrowsAlong
      filter_upwards [hA hz, hB hy] with q h3 h4
      change max (D.H (q.1.1 + q.2 • D.dir z)) (|q.1.2 + q.2 * y| - 1) =
        max (D.H q.1.1) (|q.1.2| - 1) + q.2
      have h6 : |q.1.2| + q.2 - 1 = |q.1.2| - 1 + q.2 := by ring
      rw [h3, h4, h6, max_add_add_right]

theorem finrank_ambient : Module.finrank ℝ ((ι → ℝ) × ℝ) = Fintype.card ι + 1 := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self]

/-- The charts of the double. -/
abbrev doubleChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card ι))) D.double :=
  zeroChartedSpace (Φ := D.doubleHeight) D.exists_growsAlong finrank_ambient

/-- The double is compact. -/
theorem compactSpace_double : CompactSpace D.double := by
  have h1 : IsCompact ({x | D.H x ≤ D.c} ×ˢ Set.Icc (-1 : ℝ) 1) :=
    D.isCompact_le.prod isCompact_Icc
  have h2 : IsClosed D.double := isClosed_eq D.doubleHeight.continuous continuous_const
  have h3 : D.double ⊆ {x | D.H x ≤ D.c} ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨z, y⟩ hp
    exact ⟨(H_le_of_mem_double hp).trans D.c_pos.le, abs_le.1 (abs_le_of_mem_double hp)⟩
  exact isCompact_iff_compactSpace.1 (h1.of_isClosed_subset h2 h3)

/-- A nonempty domain in a space of positive dimension has a boundary point. -/
theorem exists_H_eq_zero [Nonempty ι] (h : D.carrier.Nonempty) : ∃ z, D.H z = 0 := by
  by_contra hn
  have hcl : IsClosed D.carrier := isClosed_le D.H.continuous continuous_const
  have hop : IsOpen D.carrier := by
    have h1 : D.carrier = {z | D.H z < 0} :=
      Set.ext fun z ↦ ⟨fun hz ↦ lt_of_le_of_ne hz fun h2 ↦ hn ⟨z, h2⟩,
        fun hz ↦ (le_of_lt hz : D.H z ≤ 0)⟩
    rw [h1]
    exact isOpen_lt D.H.continuous continuous_const
  have h1 : D.carrier = Set.univ := IsClopen.eq_univ ⟨hcl, hop⟩ h
  have h2 : IsCompact D.carrier :=
    D.isCompact_le.of_isClosed_subset hcl fun z hz ↦ le_trans hz D.c_pos.le
  rw [h1] at h2
  have : NoncompactSpace (ι → ℝ) := NormedSpace.noncompactSpace ℝ (ι → ℝ)
  exact noncompact_univ (ι → ℝ) h2

/-- The segment of the side of the double over a boundary point. -/
def segment (z : ι → ℝ) : Set ((ι → ℝ) × ℝ) := ({z} : Set (ι → ℝ)) ×ˢ Set.Icc (-1 : ℝ) 1

/-- The top (`y = 1`) or the bottom (`y = -1`) of the double. -/
def level (y : ℝ) : Set ((ι → ℝ) × ℝ) := D.carrier ×ˢ ({y} : Set ℝ)

/-- The double of a connected domain in a space of positive dimension is connected. -/
theorem connectedSpace_double [Nonempty ι] (h : IsConnected D.carrier) :
    ConnectedSpace D.double := by
  obtain ⟨z₀, h₀⟩ := D.exists_H_eq_zero h.nonempty
  have hc : ∀ z : ι → ℝ, IsPreconnected (segment z) := fun z ↦
    isPreconnected_singleton.prod isPreconnected_Icc
  have ht : ∀ y : ℝ, IsPreconnected (D.level y) := fun y ↦
    h.isPreconnected.prod isPreconnected_singleton
  have hm : ∀ z : ι → ℝ, (z, (-1 : ℝ)) ∈ segment z := fun z ↦ ⟨rfl, le_refl _, by norm_num⟩
  have hM : ∀ z : ι → ℝ, (z, (1 : ℝ)) ∈ segment z := fun z ↦ ⟨rfl, by norm_num, le_refl _⟩
  have hl : ∀ (z : ι → ℝ) (y : ℝ), D.H z ≤ 0 → (z, y) ∈ D.level y := fun z y hz ↦ ⟨hz, rfl⟩
  -- bottom, one segment of the side, and top
  have hU : IsPreconnected (D.level (-1) ∪ (segment z₀ ∪ D.level 1)) :=
    IsPreconnected.union (z₀, -1) (hl z₀ (-1) h₀.le) (Or.inl (hm z₀)) (ht (-1))
      (IsPreconnected.union (z₀, 1) (hM z₀) (hl z₀ 1 h₀.le) (hc z₀) (ht 1))
  have hU' : D.level (-1) ∪ (segment z₀ ∪ D.level 1) ⊆ D.double := by
    rintro ⟨z, y⟩ (⟨hz, hy⟩ | ⟨hz, hy⟩ | ⟨hz, hy⟩)
    · have hy' : y = -1 := hy
      exact mem_double_of_abs hz (by rw [hy', abs_neg, abs_one])
    · have hz' : z = z₀ := hz
      exact mem_double_of_side (by rw [hz', h₀]) (abs_le.2 hy)
    · have hy' : y = 1 := hy
      exact mem_double_of_abs hz (by rw [hy', abs_one])
  have hb : (z₀, (-1 : ℝ)) ∈ D.level (-1) ∪ (segment z₀ ∪ D.level 1) :=
    Or.inl (hl z₀ (-1) h₀.le)
  have hpre : IsPreconnected D.double := by
    refine isPreconnected_of_forall (z₀, -1) ?_
    rintro ⟨z, y⟩ hp
    rcases (H_le_of_mem_double hp).lt_or_eq with hz | hz
    · refine ⟨D.level (-1) ∪ (segment z₀ ∪ D.level 1), hU', hb, ?_, hU⟩
      rcases eq_or_eq_neg_of_abs_eq (abs_eq_of_mem_double hp hz) with hy | hy
      · exact Or.inr (Or.inr ⟨hz.le, hy⟩)
      · exact Or.inl ⟨hz.le, hy⟩
    · refine ⟨D.level (-1) ∪ (segment z₀ ∪ D.level 1) ∪ segment z,
        Set.union_subset hU' ?_, Or.inl hb,
        Or.inr ⟨rfl, abs_le.1 (abs_le_of_mem_double hp)⟩,
        IsPreconnected.union (z, -1) (Or.inl (hl z (-1) hz.le)) (hm z) hU (hc z)⟩
      rintro ⟨z', y'⟩ ⟨hz', hy'⟩
      have hz'' : z' = z := hz'
      exact mem_double_of_side (by rw [hz'', hz]) (abs_le.2 hy')
  exact isConnected_iff_connectedSpace.1 ⟨⟨(z₀, -1), hU' hb⟩, hpre⟩

/-- **The double is a closed manifold.**  If the domain is connected and has `m > 0` coordinates,
its double is a compact connected Hausdorff space with charts in `ℝᵐ`. -/
theorem double_closed_manifold (h1 : 1 ≤ Fintype.card ι) (h : ConnectedSpace D.carrier) :
    CompactSpace D.double ∧ T2Space D.double ∧ ConnectedSpace D.double ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card ι))) D.double) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 h1
  exact ⟨D.compactSpace_double, inferInstance,
    D.connectedSpace_double (isConnected_iff_connectedSpace.2 h), ⟨D.doubleChartedSpace⟩⟩

end Domain

end

end DegreeOneSelfMap.Construction
