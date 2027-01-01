/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The isometry group of a proper metric space is a locally compact Polish group

`X ≃ᵢ X` carries the topology of pointwise convergence. For isometries it is the same as the topology
of uniform convergence on compact sets, so this is the usual topology. The theorem that this group is
locally compact, if closed balls of `X` are compact, is due to D. van Dantzig and
B. L. van der Waerden (1928).

The proof here: a pair `(u, v)` of maps of `X` to itself consists of an isometry and its inverse
exactly if `dist (u x) y = dist x (v y)` for all `x`, `y`. So the pairs `(g, g⁻¹)` form a closed set in a
product of copies of `X`, and those `g` that move a point by at most `r` form a closed set in a product
of closed balls.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric TopologicalSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.IsomGroup

variable {X : Type*} [MetricSpace X]

/-- The topology of pointwise convergence. -/
instance : TopologicalSpace (X ≃ᵢ X) :=
  TopologicalSpace.induced (fun (g : X ≃ᵢ X) (x : X) => g x) inferInstance

theorem isInducing_coe : IsInducing fun (g : X ≃ᵢ X) (x : X) => g x := ⟨rfl⟩

theorem continuous_eval (x : X) : Continuous fun g : X ≃ᵢ X => g x :=
  (continuous_apply x).comp isInducing_coe.continuous

theorem continuous_iff {T : Type*} [TopologicalSpace T] {f : T → X ≃ᵢ X} :
    Continuous f ↔ ∀ x, Continuous fun t => f t x :=
  isInducing_coe.continuous_iff.trans continuous_pi_iff

theorem tendsto_iff {T : Type*} {l : Filter T} {f : T → X ≃ᵢ X} {g : X ≃ᵢ X} :
    Tendsto f l (𝓝 g) ↔ ∀ x, Tendsto (fun t => f t x) l (𝓝 (g x)) :=
  isInducing_coe.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- The action on `X` is continuous in both variables together. -/
theorem continuous_apply_apply : Continuous fun p : (X ≃ᵢ X) × X => p.1 p.2 := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨g, x⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Continuous fun p : (X ≃ᵢ X) × X => dist p.2 x + dist (p.1 x) (g x) :=
    (continuous_snd.dist continuous_const).add
      (((continuous_eval x).comp continuous_fst).dist continuous_const)
  have h2 : Tendsto (fun p : (X ≃ᵢ X) × X => dist p.2 x + dist (p.1 x) (g x)) (𝓝 (g, x)) (𝓝 0) := by
    have h3 := h1.tendsto (g, x)
    have h4 : dist x x + dist (g x) (g x) = 0 := by rw [dist_self, dist_self, add_zero]
    change Tendsto _ _ (𝓝 (dist x x + dist (g x) (g x))) at h3
    rwa [h4] at h3
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h2
  calc dist (p.1 p.2) (g x) ≤ dist (p.1 p.2) (p.1 x) + dist (p.1 x) (g x) := dist_triangle _ _ _
    _ = dist p.2 x + dist (p.1 x) (g x) := by rw [p.1.dist_eq]

instance : IsTopologicalGroup (X ≃ᵢ X) where
  continuous_mul := continuous_iff.2 fun x =>
    continuous_apply_apply.comp (continuous_fst.prodMk ((continuous_eval x).comp continuous_snd))
  continuous_inv := by
    refine continuous_iff.2 fun x => continuous_iff_continuousAt.2 fun g => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun h : X ≃ᵢ X => dist x (h (g⁻¹ x))) (𝓝 g) (𝓝 0) := by
      have h2 : Continuous fun h : X ≃ᵢ X => dist x (h (g⁻¹ x)) :=
        continuous_const.dist (continuous_eval (g⁻¹ x))
      have h3 := h2.tendsto g
      have h4 : dist x (g (g⁻¹ x)) = 0 := by rw [IsometryEquiv.apply_inv_self, dist_self]
      rwa [h4] at h3
    refine h1.congr fun h => ?_
    calc dist x (h (g⁻¹ x)) = dist (h (h⁻¹ x)) (h (g⁻¹ x)) := by rw [IsometryEquiv.apply_inv_self]
      _ = dist (h⁻¹ x) (g⁻¹ x) := h.dist_eq _ _

/-- The graph of the inversion, in a product of copies of `X`. -/
def withInverse (g : X ≃ᵢ X) : (X → X) × (X → X) := (fun x => g x, fun x => g⁻¹ x)

theorem range_withInverse : range (withInverse : (X ≃ᵢ X) → (X → X) × (X → X)) =
    {p | ∀ x y, dist (p.1 x) y = dist x (p.2 y)} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩ x y
    change dist (g x) y = dist x (g⁻¹ y)
    rw [← g.dist_eq x (g⁻¹ y), IsometryEquiv.apply_inv_self]
  · intro h
    have h' : ∀ x y, dist (p.1 x) y = dist x (p.2 y) := h
    have h1 : ∀ y, p.1 (p.2 y) = y := fun y => dist_eq_zero.1 (by rw [h', dist_self])
    have h2 : ∀ x, p.2 (p.1 x) = x := fun x =>
      (dist_eq_zero.1 (by rw [← h', dist_self])).symm
    refine ⟨⟨⟨p.1, p.2, h2, h1⟩, isometry_iff_dist_eq.2 fun x y => ?_⟩, rfl⟩
    change dist (p.1 x) (p.1 y) = dist x y
    rw [h', h2]

theorem isClosedEmbedding_withInverse :
    IsClosedEmbedding (withInverse : (X ≃ᵢ X) → (X → X) × (X → X)) := by
  have hc : Continuous (withInverse : (X ≃ᵢ X) → (X → X) × (X → X)) :=
    isInducing_coe.continuous.prodMk (isInducing_coe.continuous.comp continuous_inv)
  refine ⟨⟨IsInducing.of_comp hc continuous_fst isInducing_coe, fun g h e => ?_⟩, ?_⟩
  · exact IsometryEquiv.ext fun x => congrFun (congrArg Prod.fst e) x
  · rw [range_withInverse]
    simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (((continuous_apply x).comp continuous_fst).dist continuous_const)
        (continuous_const.dist ((continuous_apply y).comp continuous_snd))

instance : T2Space (X ≃ᵢ X) := isClosedEmbedding_withInverse.isEmbedding.t2Space

theorem setOf_dist_le_mem_nhds (x₀ : X) : {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ 1} ∈ 𝓝 (1 : X ≃ᵢ X) := by
  have h1 : IsOpen {g : X ≃ᵢ X | dist (g x₀) x₀ < 1} :=
    isOpen_lt ((continuous_eval x₀).dist continuous_const) continuous_const
  have h2 : dist ((1 : X ≃ᵢ X) x₀) x₀ < 1 := by
    change dist x₀ x₀ < 1
    rw [dist_self]
    exact one_pos
  have h3 : ∀ g : X ≃ᵢ X, dist (g x₀) x₀ < 1 → dist (g x₀) x₀ ≤ 1 := fun _ h => h.le
  exact mem_of_superset (h1.mem_nhds h2) fun g hg => h3 g hg

section Proper

variable [ProperSpace X]

/-- The isometries that move a given point by at most `r` form a compact set. -/
theorem isCompact_setOf_dist_le (x₀ : X) (r : ℝ) :
    IsCompact {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ r} := by
  have hB : IsCompact (univ.pi fun x : X => closedBall x₀ (dist x x₀ + r)) :=
    isCompact_univ_pi fun x => isCompact_closedBall _ _
  refine (isClosedEmbedding_withInverse.isCompact_preimage (hB.prod hB)).of_isClosed_subset
    (isClosed_le ((continuous_eval x₀).dist continuous_const) continuous_const) ?_
  intro g hg
  have hg' : dist (g x₀) x₀ ≤ r := hg
  have h1 : ∀ x, dist (g x) x₀ ≤ dist x x₀ + r := fun x => by
    have h2 := dist_triangle (g x) (g x₀) x₀
    rw [g.dist_eq] at h2
    linarith
  have h3 : ∀ x, dist (g⁻¹ x) x₀ ≤ dist x x₀ + r := fun x => by
    have h4 : dist (g⁻¹ x) x₀ = dist x (g x₀) := by
      rw [← g.dist_eq (g⁻¹ x) x₀, IsometryEquiv.apply_inv_self]
    have h5 := dist_triangle x x₀ (g x₀)
    rw [dist_comm x₀ (g x₀)] at h5
    rw [h4]
    linarith
  exact ⟨fun x _ => mem_closedBall.2 (h1 x), fun x _ => mem_closedBall.2 (h3 x)⟩

variable [Nonempty X]

instance : LocallyCompactSpace (X ≃ᵢ X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (isCompact_setOf_dist_le x₀ 1).locallyCompactSpace_of_mem_nhds_of_group
    (setOf_dist_le_mem_nhds x₀)

/-- The values on a dense sequence. -/
noncomputable def values (g : X ≃ᵢ X) (k : ℕ) : X := g (denseSeq X k)

theorem continuous_values : Continuous (values : (X ≃ᵢ X) → ℕ → X) :=
  continuous_pi fun k => continuous_eval (denseSeq X k)

theorem isInducing_values : IsInducing (values : (X ≃ᵢ X) → ℕ → X) := by
  refine isInducing_iff_nhds.2 fun g => le_antisymm
    (tendsto_iff_comap.1 (continuous_values.tendsto g)) ?_
  have h0 : Tendsto (fun h : X ≃ᵢ X => h) (comap values (𝓝 (values g))) (𝓝 g) := by
    refine tendsto_iff.2 fun x => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := (denseRange_denseSeq X).exists_dist_lt x (by positivity : (0 : ℝ) < ε / 3)
    have h1 : Tendsto (fun h : X ≃ᵢ X => values h k) (comap values (𝓝 (values g)))
        (𝓝 (values g k)) :=
      ((continuous_apply k).tendsto (values g)).comp tendsto_comap
    filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 3) (by positivity)] with h hh
    have h2 := dist_triangle4 (h x) (h (denseSeq X k)) (g (denseSeq X k)) (g x)
    have h3 : dist (h (denseSeq X k)) (g (denseSeq X k)) < ε / 3 := hh
    rw [h.dist_eq, g.dist_eq, dist_comm (denseSeq X k) x] at h2
    linarith
  exact tendsto_id'.1 h0

theorem isClosedEmbedding_values : IsClosedEmbedding (values : (X ≃ᵢ X) → ℕ → X) := by
  refine ⟨⟨isInducing_values, isInducing_values.injective⟩, isClosed_of_closure_subset fun y hy => ?_⟩
  -- a point of the closure is a limit along a filter of isometries that stay in a compact set
  have hne : NeBot (comap (values : (X ≃ᵢ X) → ℕ → X) (𝓝 y)) := by
    refine comap_neBot_iff.2 fun t ht => ?_
    obtain ⟨_, hz, g, rfl⟩ := mem_closure_iff_nhds.1 hy t ht
    exact ⟨g, hz⟩
  let x₀ : X := denseSeq X 0
  have h1 : Tendsto (fun g : X ≃ᵢ X => dist (g x₀) x₀) (comap values (𝓝 y)) (𝓝 (dist (y 0) x₀)) :=
    (((continuous_apply 0).tendsto y).comp tendsto_comap).dist tendsto_const_nhds
  have h2 : ∀ᶠ g : X ≃ᵢ X in comap values (𝓝 y), dist (g x₀) x₀ ≤ dist (y 0) x₀ + 1 :=
    (h1.eventually (Iio_mem_nhds (lt_add_one _))).mono fun g hg => le_of_lt hg
  obtain ⟨g, -, hg⟩ := (isCompact_setOf_dist_le x₀ (dist (y 0) x₀ + 1)).exists_clusterPt
    (le_principal_iff.2 h2)
  have h3 : ClusterPt (values g) (𝓝 y) := hg.map continuous_values.continuousAt tendsto_comap
  exact ⟨g, eq_of_nhds_neBot h3⟩

instance : PolishSpace (X ≃ᵢ X) := isClosedEmbedding_values.polishSpace

end Proper

instance : MeasurableSpace (X ≃ᵢ X) := borel _

instance : BorelSpace (X ≃ᵢ X) := ⟨rfl⟩

end QuaternionicCayleyMERigidity.Lib.Taut.IsomGroup
