/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Plane.Isometry
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The hyperbolic plane of a product as a metric space

`Model.dst` is the distance of a hyperbolic plane over a product that multiplies the norms, read in
a chart on a Euclidean space `E`. Here the plane becomes a metric space of its own, `M.Point`. The
triangle inequality holds because `dst y z` is the largest value of a difference
`β_b(y) - β_b(z)` of Busemann functions. The topology is that of `E` (`Model.chart`), and closed
balls are compact.
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Filter Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane.Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Pole

variable (M : Model E W V)

theorem norm_pole : ‖M.φ.symm (M.one, 0)‖ = 1 := by
  have h := M.norm_sq_eq (M.φ.symm (M.one, 0))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  simp only [M.norm_one, norm_zero] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h.trans (by norm_num))

/-- The boundary point `(1, 0)`. All motions `mot y` fix it. -/
noncomputable def pole : Bary.Boundary E :=
  ⟨M.φ.symm (M.one, 0), mem_sphere_zero_iff_norm.2 M.norm_pole⟩

theorem φ_pole : M.φ (M.pole : E) = (M.one, 0) := M.φ.apply_symm_apply _

include M in
theorem nontrivial : Nontrivial E :=
  ⟨⟨M.φ.symm (M.one, 0), 0, fun h => by
    have h1 := M.norm_pole
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩⟩

end Pole

section Distance

variable {M : Model E W V}

theorem dst_triangle (x y z : E) : M.dst x z ≤ M.dst x y + M.dst y z := by
  haveI := M.nontrivial
  obtain ⟨b, hb⟩ := exists_busemann_sub_eq (M := M) x z
  have h1 := busemann_sub_le (M := M) b x y
  have h2 := busemann_sub_le (M := M) b y z
  linarith

theorem norm_mot_le_dst (x y : E) : ‖M.mot (pt x) (pt y)‖ ≤ M.dst x y := by
  have h := abs_tanh_le (M.dst x y)
  rw [abs_of_nonneg (dst_nonneg (M := M) x y)] at h
  rw [← tanh_dst]
  exact (le_abs_self _).trans h

/-- The distance gives the topology of the chart. -/
theorem isOpen_iff_dst (s : Set E) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, M.dst x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    have hx' := norm_pt_lt x
    have hy := norm_mot_zero (M := M) hx'
    have h0 : ‖(0 : E)‖ < 1 := by
      rw [norm_zero]
      exact one_pos
    have h1 : ContinuousAt (M.mot (M.mot (pt x) 0)) 0 :=
      (contDiffAt_mot_right (M := M) (n := 0) hy h0).continuousAt
    have h2 : ContinuousAt (ofPt : E → E) (M.mot (M.mot (pt x) 0) 0) :=
      (contDiffAt_ofPt (n := 0) (norm_mot_zero (M := M) hy)).continuousAt
    have h3 : ContinuousAt (fun w => ofPt (M.mot (M.mot (pt x) 0) w)) 0 :=
      ContinuousAt.comp (g := (ofPt : E → E)) (f := M.mot (M.mot (pt x) 0)) h2 h1
    have h4 : ofPt (M.mot (M.mot (pt x) 0) 0) = x := by rw [mot_inv_zero hx', ofPt_pt]
    have h5 : s ∈ 𝓝 (ofPt (M.mot (M.mot (pt x) 0) 0)) := by
      rw [h4]
      exact hs.mem_nhds hx
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff_ball.1 (h3.eventually_mem h5)
    refine ⟨ε, hε, fun y hy' => ?_⟩
    have h7 := h6 (M.mot (pt x) (pt y))
      (mem_ball_zero_iff.2 ((norm_mot_le_dst (M := M) x y).trans_lt hy'))
    rwa [mot_inv_mot hx' (norm_pt_lt y).le, ofPt_pt] at h7
  · intro h
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨ε, hε, h1⟩ := h x hx
    have h2 : IsOpen {y | M.dst x y < ε} := isOpen_lt (continuous_dst x) continuous_const
    have h3 : x ∈ {y | M.dst x y < ε} := by
      change M.dst x x < ε
      rw [dst_self]
      exact hε
    exact mem_of_superset (h2.mem_nhds h3) fun y hy => h1 y hy

end Distance

/-! ### The metric space -/

variable (M : Model E W V)

/-- The points of the plane: the space of the chart, with the hyperbolic distance. -/
def Point (_ : Model E W V) : Type _ := E

noncomputable instance : MetricSpace M.Point :=
  letI : TopologicalSpace M.Point := inferInstanceAs (TopologicalSpace E)
  MetricSpace.ofDistTopology (M.dst : E → E → ℝ) (dst_self (M := M)) (dst_comm (M := M))
    (dst_triangle (M := M)) (isOpen_iff_dst (M := M)) fun _ _ h => eq_of_dst (M := M) h

theorem dist_eq_dst (y z : M.Point) : dist y z = M.dst y z := rfl

instance : Nonempty M.Point := ⟨(0 : E)⟩

/-- The chart, a homeomorphism. -/
noncomputable def chart : M.Point ≃ₜ E where
  toFun y := y
  invFun y := y
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_def.2 fun s hs => Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨ε, hε, h⟩ := (isOpen_iff_dst (M := M) s).1 hs x hx
    exact ⟨ε, hε, fun y hy => h y ((dst_comm (M := M) x y).trans_lt (mem_ball.1 hy))⟩
  continuous_invFun := by
    refine continuous_def.2 fun s hs => (isOpen_iff_dst (M := M) _).2 fun x hx => ?_
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hs x hx
    exact ⟨ε, hε, fun y hy => h (mem_ball.2 ((dst_comm (M := M) y x).trans_lt hy))⟩

instance [FiniteDimensional ℝ E] : ProperSpace M.Point := ⟨fun x r => by
  have h1 : closedBall x r = M.chart ⁻¹' {z | M.dst (M.chart x) z ≤ r} := by
    ext z
    have h2 : dist z x = M.dst (M.chart x) (M.chart z) := dst_comm (M := M) (M.chart z) (M.chart x)
    rw [mem_closedBall, h2]
    rfl
  rw [h1]
  exact M.chart.isCompact_preimage.2 (isCompact_dst_le _ r)⟩

noncomputable instance : MeasurableSpace M.Point := borel _

instance : BorelSpace M.Point := ⟨rfl⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Plane.Model
