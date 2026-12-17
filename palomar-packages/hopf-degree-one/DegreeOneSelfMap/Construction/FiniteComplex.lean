/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.ConvexUnion
public import DegreeOneSelfMap.Construction.General

/-!
# The general lemma for the simplicial complexes of Mathlib

`General` speaks of a finite complex `FinComplex` on a set of vertices, realized by functions with
largest value `1`.  Here the same is said for a finite simplicial complex `K` in a normed space, in
the sense of Mathlib's `Geometry.SimplicialComplex`.

* `FiniteComplex.exists_homeomorph`: the space of `K` is homeomorphic to the space of a `FinComplex`
  with the same vertices.  Dividing the weights of a point by their sum, or by the largest of them,
  takes one to the other.
* `exists_manifold_of_finiteComplex`: if `K` has `v` vertices, is connected and dominates itself by
  `r`, then in every dimension from `2 v + 2` on there is a closed manifold that contains `K` as a
  retract up to homotopy, with a self-map of degree `±1` that is `r` on `K`.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open CategoryTheory ContinuousMap
open scoped Manifold ContDiff

namespace FiniteComplex

/-- The space of a `FinComplex` is compact. -/
theorem isCompact_space {V : Type} [Fintype V] (L : FinComplex V) : IsCompact L.space := by
  have h : L.space = Set.Icc 0 1 ∩ ((⋃ v, {x | x v = 1}) ∩
      ⋃ s ∈ L.faces, {x | ∀ v, v ∉ s → x v ≤ 0}) := by
    ext x
    constructor
    · rintro ⟨h0, ⟨v, hv⟩, s, hs, hsupp⟩
      exact ⟨⟨fun v ↦ (h0 v).1, fun v ↦ (h0 v).2⟩, Set.mem_iUnion.mpr ⟨v, hv⟩,
        Set.mem_iUnion₂.mpr ⟨s, hs, fun v hv ↦ not_lt.mp fun h ↦ hv (hsupp v h)⟩⟩
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h2
      obtain ⟨s, hs, hsupp⟩ := Set.mem_iUnion₂.mp h3
      exact ⟨fun v ↦ ⟨h0 v, h1 v⟩, ⟨v, hv⟩, s, hs, fun v h ↦ by
        by_contra hv
        exact absurd h (not_lt.mpr (hsupp v hv))⟩
  rw [h]
  refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
  · exact isClosed_iUnion_of_finite fun v ↦ isClosed_eq (continuous_apply v) continuous_const
  · refine (Set.toFinite L.faces).isClosed_biUnion fun s _ ↦ ?_
    have hset : {x : V → ℝ | ∀ v, v ∉ s → x v ≤ 0} = ⋂ v, ⋂ (_ : v ∉ s), {x : V → ℝ | x v ≤ 0} :=
      Set.ext fun x ↦ ⟨fun h ↦ Set.mem_iInter₂.mpr fun v hv ↦ h v hv,
        fun h v hv ↦ Set.mem_iInter₂.mp h v hv⟩
    rw [hset]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply v) continuous_const

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Geometry.SimplicialComplex ℝ E)

/-- A set of vertices of `K`, as a set of points. -/
def face (s : Finset K.vertices) : Finset E := s.map (Function.Embedding.subtype (· ∈ K.vertices))

/-- The vertices and faces of `K`. -/
def combinatorial : FinComplex K.vertices where
  faces := {s | s = ∅ ∨ face K s ∈ K.faces}
  down_closed := by
    rintro s t hs hts
    rcases t.eq_empty_or_nonempty with ht | ht
    · exact Or.inl ht
    · rcases hs with rfl | hs
      · exact Or.inl (Finset.subset_empty.mp hts)
      · exact Or.inr (K.down_closed hs (Finset.map_subset_map.mpr hts) ht.map)
  singleton_mem v := by
    refine Or.inr ?_
    rw [face, Finset.map_singleton]
    exact v.2

variable [Fintype K.vertices]

/-- The point `x` is the mean of the vertices with the weights `a`, and only vertices in `s` have a
weight. -/
structure IsMean (s : Finset K.vertices) (x : E) (a : K.vertices → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ a v
  eq_zero : ∀ v, v ∉ s → a v = 0
  sum_eq : ∑ v, a v = 1
  sum_smul_eq : ∑ v, a v • (v : E) = x

variable {K}

theorem sum_eq_univ {G : Type} [AddCommMonoid G] (s : Finset K.vertices) {f : K.vertices → G}
    (hf : ∀ v, v ∉ s → f v = 0) : ∑ v ∈ s, f v = ∑ v, f v :=
  Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ hf v hv

/-- Every point of a simplex is a mean of its vertices. -/
theorem exists_isMean {s : Finset K.vertices} {x : E} (hx : x ∈ convexHull ℝ (face K s : Set E)) :
    ∃ a, IsMean K s x a := by
  classical
  obtain ⟨w, h0, h1, h2⟩ := Finset.mem_convexHull'.mp hx
  have h3 : ∀ v ∈ s, (if v ∈ s then w v else 0) = w v := fun v hv ↦ ite_eq_left hv
  have h4 : ∀ v, v ∉ s → (if v ∈ s then w v else 0) = 0 := fun v hv ↦ ite_eq_right hv
  refine ⟨fun v ↦ if v ∈ s then w v else 0, fun v ↦ ?_, h4, ?_, ?_⟩
  · by_cases hv : v ∈ s
    · exact (h0 v (Finset.mem_map_of_mem _ hv)).trans_eq (h3 v hv).symm
    · exact (h4 v hv).ge
  · refine (sum_eq_univ s h4).symm.trans ((Finset.sum_congr rfl h3).trans ?_)
    exact (Finset.sum_map s _ _).symm.trans h1
  · refine (sum_eq_univ s fun v hv ↦ ?_).symm.trans ((Finset.sum_congr rfl fun v hv ↦ ?_).trans
      ((Finset.sum_map s (Function.Embedding.subtype (· ∈ K.vertices))
        fun e : E ↦ w e • e).symm.trans h2))
    · exact (congrArg (· • (v : E)) (h4 v hv)).trans (zero_smul ℝ _)
    · exact congrArg (· • (v : E)) (h3 v hv)

namespace IsMean

variable {s t : Finset K.vertices} {x : E} {a b : K.vertices → ℝ}

theorem mono (h : IsMean K s x a) (hst : s ⊆ t) : IsMean K t x a :=
  ⟨h.nonneg, fun v hv ↦ h.eq_zero v fun hs ↦ hv (hst hs), h.sum_eq, h.sum_smul_eq⟩

theorem mem_convexHull (h : IsMean K s x a) : x ∈ convexHull ℝ (face K s : Set E) := by
  have h1 : ∑ v ∈ s, a v = 1 := (sum_eq_univ s h.eq_zero).trans h.sum_eq
  have h2 : ∑ v ∈ s, a v • (v : E) = x :=
    (sum_eq_univ s fun v hv ↦ by rw [h.eq_zero v hv, zero_smul]).trans h.sum_smul_eq
  have h3 := (convex_convexHull ℝ (face K s : Set E)).sum_mem (t := s) (w := a)
    (z := fun v ↦ (v : E)) (fun v _ ↦ h.nonneg v) h1 fun v hv ↦
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hv))
  rwa [h2] at h3

/-- The weights are unique, since the vertices of a simplex are affinely independent. -/
theorem unique (hs : face K s ∈ K.faces) (ha : IsMean K s x a) (hb : IsMean K s x b) : a = b := by
  classical
  let c : E → ℝ := fun e ↦ if h : e ∈ K.vertices then a ⟨e, h⟩ - b ⟨e, h⟩ else 0
  have hc : ∀ v : K.vertices, c v = a v - b v := fun v ↦ dite_eq_left v.2
  have h0 : ∑ e ∈ face K s, c e = 0 := by
    refine (Finset.sum_map s _ c).trans ((Finset.sum_congr rfl fun v _ ↦ hc v).trans ?_)
    rw [Finset.sum_sub_distrib, sum_eq_univ s ha.eq_zero, sum_eq_univ s hb.eq_zero, ha.sum_eq,
      hb.sum_eq, sub_self]
  have h1 : ∑ e ∈ face K s, c e • e = 0 := by
    refine (Finset.sum_map s _ fun e ↦ c e • e).trans ((Finset.sum_congr rfl
      fun (v : K.vertices) _ ↦ (congrArg (· • (v : E)) (hc v)).trans
        (sub_smul (a v) (b v) (v : E))).trans ?_)
    rw [Finset.sum_sub_distrib,
      sum_eq_univ s fun v hv ↦ (by rw [ha.eq_zero v hv, zero_smul] : a v • (v : E) = 0),
      sum_eq_univ s fun v hv ↦ (by rw [hb.eq_zero v hv, zero_smul] : b v • (v : E) = 0),
      ha.sum_smul_eq, hb.sum_smul_eq, sub_self]
  have h2 := (K.indep hs).eq_zero_of_sum_eq_zero_subtype h0 h1
  funext v
  by_cases hv : v ∈ s
  · have h3 : a v - b v = 0 := (hc v).symm.trans (h2 v (Finset.mem_map_of_mem _ hv))
    exact sub_eq_zero.mp h3
  · rw [ha.eq_zero v hv, hb.eq_zero v hv]

end IsMean

/-! ## The homeomorphism -/

theorem sum_pos {y : K.vertices → ℝ} (hy : y ∈ (combinatorial K).space) : 0 < ∑ v, y v := by
  obtain ⟨h0, ⟨v, hv⟩, -⟩ := hy
  exact Finset.sum_pos' (fun w _ ↦ (h0 w).1) ⟨v, Finset.mem_univ v, by rw [hv]; exact one_pos⟩

/-- The mean of the vertices with weights in proportion to `y`. -/
noncomputable def mean (y : K.vertices → ℝ) : E := (∑ v, y v)⁻¹ • ∑ v, y v • (v : E)

theorem isMean_mean {y : K.vertices → ℝ} (hy : y ∈ (combinatorial K).space) :
    ∃ s, face K s ∈ K.faces ∧ IsMean K s (mean y) ((∑ v, y v)⁻¹ • y) := by
  have hS := sum_pos hy
  obtain ⟨h0, ⟨v₀, hv₀⟩, s, hs, hsupp⟩ := hy
  have hs' : face K s ∈ K.faces := by
    rcases hs with rfl | hs
    · exact absurd (hsupp v₀ (by rw [hv₀]; exact one_pos)) (Finset.notMem_empty v₀)
    · exact hs
  refine ⟨s, hs', fun v ↦ mul_nonneg (inv_nonneg.mpr hS.le) (h0 v).1, fun v hv ↦ ?_, ?_, ?_⟩
  · have h : y v = 0 := le_antisymm (not_lt.mp fun h ↦ hv (hsupp v h)) (h0 v).1
    change (∑ w, y w)⁻¹ * y v = 0
    rw [h, mul_zero]
  · change ∑ v, (∑ w, y w)⁻¹ * y v = 1
    rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
  · change ∑ v, ((∑ w, y w)⁻¹ * y v) • (v : E) = (∑ w, y w)⁻¹ • ∑ v, y v • (v : E)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ mul_smul _ _ _

theorem mean_mem_space {y : K.vertices → ℝ} (hy : y ∈ (combinatorial K).space) :
    mean y ∈ K.space := by
  obtain ⟨s, hs, h⟩ := isMean_mean hy
  exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨_, hs, h.mem_convexHull⟩

theorem mean_injective {y y' : K.vertices → ℝ} (hy : y ∈ (combinatorial K).space)
    (hy' : y' ∈ (combinatorial K).space) (h : mean y = mean y') : y = y' := by
  classical
  obtain ⟨s, hs, ha⟩ := isMean_mean hy
  obtain ⟨s', hs', ha'⟩ := isMean_mean hy'
  rw [← h] at ha'
  -- the point lies in the common face
  have h1 : mean y ∈ convexHull ℝ (face K (s ∩ s') : Set E) := by
    have h2 := K.inter_subset_convexHull hs hs' ⟨ha.mem_convexHull, ha'.mem_convexHull⟩
    rw [← Finset.coe_inter, face, face, ← Finset.map_inter] at h2
    exact h2
  obtain ⟨b, hb⟩ := exists_isMean h1
  have h3 : (∑ v, y v)⁻¹ • y = (∑ v, y' v)⁻¹ • y' :=
    (ha.unique hs (hb.mono Finset.inter_subset_left)).trans
      (ha'.unique hs' (hb.mono Finset.inter_subset_right)).symm
  have hn : ∀ z ∈ (combinatorial K).space, ‖(∑ v, z v)⁻¹ • z‖ = (∑ v, z v)⁻¹ := by
    intro z hz
    rw [norm_smul, norm_eq_one_of_mem_space hz, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (sum_pos hz).le)]
  have h4 : (∑ v, y v)⁻¹ = (∑ v, y' v)⁻¹ := by
    rw [← hn y hy, ← hn y' hy', h3]
  rw [← h4] at h3
  exact smul_right_injective _ (inv_ne_zero (sum_pos hy).ne') h3

theorem exists_mean_eq {x : E} (hx : x ∈ K.space) :
    ∃ y ∈ (combinatorial K).space, mean y = x := by
  classical
  obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  have hts : face K (t.subtype (· ∈ K.vertices)) = t := Finset.subtype_map_of_mem fun e he ↦
    K.down_closed ht (Finset.singleton_subset_iff.mpr he) (Finset.singleton_nonempty e)
  rw [← hts] at ht hxt
  obtain ⟨a, ha⟩ := exists_isMean hxt
  have h0 : a ≠ 0 := by
    rintro rfl
    have h1 : ∑ v : K.vertices, (0 : K.vertices → ℝ) v = 0 := Finset.sum_eq_zero fun _ _ ↦ rfl
    exact zero_ne_one (h1.symm.trans ha.sum_eq)
  have hc : ‖a‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr h0)
  have hs : t.subtype (· ∈ K.vertices) ∈ (combinatorial K).faces := Or.inr ht
  refine ⟨‖a‖⁻¹ • a, normalize_mem_space hs ha.nonneg h0 fun v hv ↦ ?_, ?_⟩
  · by_contra h
    exact hv.ne' (ha.eq_zero v h)
  · have h1 : ∑ v, (‖a‖⁻¹ • a) v = ‖a‖⁻¹ := by
      change ∑ v, ‖a‖⁻¹ * a v = ‖a‖⁻¹
      rw [← Finset.mul_sum, ha.sum_eq, mul_one]
    have h2 : ∑ v, (‖a‖⁻¹ • a) v • (v : E) = ‖a‖⁻¹ • x := by
      change ∑ v, (‖a‖⁻¹ * a v) • (v : E) = ‖a‖⁻¹ • x
      rw [← ha.sum_smul_eq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ mul_smul _ _ _
    rw [mean, h1, h2, inv_smul_smul₀ hc]

theorem continuous_mean :
    Continuous fun y : (combinatorial K).space ↦ (⟨mean y.1, mean_mem_space y.2⟩ : K.space) := by
  have h1 : ∀ v, Continuous fun y : (combinatorial K).space ↦ y.1 v := fun v ↦
    (continuous_apply v).comp continuous_subtypeVal
  have h2 : Continuous fun y : (combinatorial K).space ↦ (∑ v, y.1 v)⁻¹ :=
    (continuous_finsetSum _ fun v _ ↦ h1 v).inv₀ fun y ↦ (sum_pos y.2).ne'
  exact (h2.smul (continuous_finsetSum _ fun v _ ↦ (h1 v).smul continuous_const)).subtype_mk _

variable (K) in
omit [Fintype K.vertices] in
/-- **The space of a finite simplicial complex is homeomorphic to the space of a `FinComplex` with
the same number of vertices.** -/
theorem exists_homeomorph (hK : K.faces.Finite) :
    ∃ (V : Type) (_ : Fintype V) (L : FinComplex V), Fintype.card V = K.vertices.ncard ∧
      Nonempty (K.space ≃ₜ L.space) := by
  have hV : K.vertices.Finite := by
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact hK.biUnion fun s _ ↦ s.finite_toSet
  have : Fintype K.vertices := hV.fintype
  have : CompactSpace (combinatorial K).space :=
    isCompact_iff_compactSpace.mp (isCompact_space (combinatorial K))
  have hbij : Function.Bijective fun y : (combinatorial K).space ↦
      (⟨mean y.1, mean_mem_space y.2⟩ : K.space) := by
    constructor
    · intro y y' h
      exact Subtype.ext (mean_injective y.2 y'.2 (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, h⟩ := exists_mean_eq hx
      exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  refine ⟨K.vertices, inferInstance, combinatorial K, ?_, ⟨Homeomorph.symm
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) continuous_mean)⟩⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]

end FiniteComplex

/-- **Every self-domination of a finite simplicial complex sits inside a self-map of degree `±1` of
a closed manifold.**  Let `K` be a finite connected simplicial complex with `v` vertices, and let
`r ∘ s` be homotopic to the identity of `K`.  Then in every dimension `n ≥ 2 v + 2` there are a
closed connected orientable smooth manifold `M` that contains `K` as a retract up to homotopy, and a
map `f : M → M` that is an isomorphism on the top homology and is `r` on `K`. -/
theorem exists_manifold_of_finiteComplex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) (hconn : ConnectedSpace K.space)
    (r s : C(K.space, K.space)) (hrs : (r.comp s).Homotopic (.id K.space)) {n : ℕ}
    (hn : 2 * K.vertices.ncard + 2 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)), IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        IsIso (homologyMap n f) ∧ HasDegreeOne n (f.comp f) ∧ RestrictsTo f r := by
  obtain ⟨V, _, L, hcard, ⟨e⟩⟩ := FiniteComplex.exists_homeomorph K hK
  obtain ⟨x⟩ := hconn.toNonempty
  obtain ⟨-, ⟨v, -⟩, -⟩ := (e x).2
  have : Nonempty V := ⟨v⟩
  exact exists_manifold_of_selfDomination L e.toHomotopyEquiv hconn r s hrs (by omega)

end DegreeOneSelfMap.Construction
