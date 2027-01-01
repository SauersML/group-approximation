/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Cut

/-!
# A compact polytope given by inequalities, and its faces

A compact set `{x | ∀ j, l j x ≤ 1}`, with finitely many affine functions `l j`, is the convex hull of
its finitely many extreme points `vertices l`.  Its proper faces, with for each face the mean of the
functions `l j` that are `1` on it, form the data `Faces` that the cutting lemma (`Cut.lean`) needs.
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} [Finite J] (l : J → E →ᵃ[ℝ] ℝ)

/-- The set of the inequalities. -/
def poly : Set E := {x | ∀ j, l j x ≤ 1}

omit [Finite J] in
theorem convex_poly : Convex ℝ (poly l) := by
  have h : poly l = ⋂ j, l j ⁻¹' Iic 1 := by
    ext x
    simp [poly]
  rw [h]
  exact convex_iInter fun j => (convex_Iic 1).affine_preimage (l j)

omit [Finite J] in
theorem affine_add_smul (f : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    f (x + t • (x - y)) = f x + t * (f x - f y) := by
  have h1 := f.map_vadd x (t • (x - y))
  have h2 := f.linearMap_vsub x y
  rw [vsub_eq_sub, vsub_eq_sub] at h2
  rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul, h2] at h1
  rw [add_comm x, h1, add_comm]

/-- From a point of the polytope one can go a little in the direction of `x - y`, if the same
inequalities are equalities at `x` and `y`. -/
theorem eventually_mem_poly {x y : E} (hx : x ∈ poly l) (h : ∀ j, l j x = 1 → l j y = 1) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • (x - y) ∈ poly l := by
  refine eventually_all.2 fun j => ?_
  rcases (hx j).eq_or_lt with h1 | h1
  · refine Eventually.of_forall fun t => ?_
    rw [affine_add_smul, h1, h j h1]
    simp
  · have hc : Tendsto (fun t : ℝ => l j x + t * (l j x - l j y)) (𝓝 0) (𝓝 (l j x)) := by
      have : Continuous fun t : ℝ => l j x + t * (l j x - l j y) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually_lt_const h1] with t ht
    rw [affine_add_smul]
    exact ht.le

/-- An extreme point is determined by the equalities that hold at it. -/
theorem finite_extremePoints : ((poly l).extremePoints ℝ).Finite := by
  refine Set.Finite.of_finite_image (f := fun x => {j | l j x = 1}) (Set.toFinite _) ?_
  intro x hx y hy hxy
  have h : ∀ j, l j x = 1 ↔ l j y = 1 := fun j => Set.ext_iff.1 hxy j
  have e1 := eventually_mem_poly l hx.1 (fun j => (h j).1)
  have e2 : ∀ᶠ t : ℝ in 𝓝 0, x + (-t) • (x - y) ∈ poly l := by
    have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact this.eventually e1
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
    (((e1.and e2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
  have hseg : x ∈ openSegment ℝ (x + t • (x - y)) (x + (-t) • (x - y)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have h3 := ((mem_extremePoints.1 hx).2 _ h1 _ h2 hseg).1
  have h4 : t • (x - y) = 0 := by simpa using h3
  rcases smul_eq_zero.1 h4 with h5 | h5
  · exact absurd h5 (ne_of_gt ht)
  · exact sub_eq_zero.1 h5

/-- The vertices. -/
def vertices : Finset E := (finite_extremePoints l).toFinset

theorem mem_poly_of_mem_vertices {v : E} (hv : v ∈ vertices l) : v ∈ poly l :=
  extremePoints_subset ((finite_extremePoints l).mem_toFinset.1 hv)

/-- **A compact polytope is the convex hull of its vertices.** -/
theorem convexHull_vertices (hc : IsCompact (poly l)) :
    convexHull ℝ (vertices l : Set E) = poly l := by
  have h := closure_convexHull_extremePoints hc (convex_poly l)
  rw [((finite_extremePoints l).isClosed_convexHull ℝ).closure_eq] at h
  rw [vertices, Set.Finite.coe_toFinset]
  exact h

/-- The vertices at which all the functions of `T` are `1`. -/
def faceOf (T : Set J) : Finset E := by
  classical
  exact (vertices l).filter fun v => ∀ j ∈ T, l j v = 1

theorem mem_faceOf {T : Set J} {v : E} : v ∈ faceOf l T ↔ v ∈ vertices l ∧ ∀ j ∈ T, l j v = 1 := by
  classical
  unfold faceOf
  exact Finset.mem_filter

/-- A proper face: nonempty, not everything, and cut out by some of the functions. -/
def IsProperFace (R : Finset E) : Prop :=
  (∃ T : Set J, T.Nonempty ∧ R = faceOf l T) ∧ R.Nonempty ∧ ¬ vertices l ⊆ R

/-- The type of the proper faces. -/
abbrev Face : Type _ := {R : Finset E // IsProperFace l R}

theorem subset_of_isProperFace {R : Finset E} (h : IsProperFace l R) : R ⊆ vertices l := by
  obtain ⟨⟨T, -, rfl⟩, -⟩ := h
  exact fun v hv => ((mem_faceOf l).1 hv).1

instance : Finite (Face l) := by
  have : Finite {R : Finset E // R ∈ (vertices l).powerset} := Finite.of_fintype _
  refine Finite.of_injective
    (β := {R : Finset E // R ∈ (vertices l).powerset})
    (fun R => ⟨R.1, Finset.mem_powerset.2 (subset_of_isProperFace l R.2)⟩) fun a b h => ?_
  exact Subtype.ext (congrArg (fun x => x.1) h)

/-- The functions that are `1` on all of `R`. -/
def activeOn (R : Finset E) : Finset J := by
  classical
  have := Fintype.ofFinite J
  exact Finset.univ.filter fun j => ∀ v ∈ R, l j v = 1

theorem mem_activeOn {R : Finset E} {j : J} : j ∈ activeOn l R ↔ ∀ v ∈ R, l j v = 1 := by
  classical
  unfold activeOn
  simp

theorem activeOn_nonempty {R : Finset E} (h : IsProperFace l R) : (activeOn l R).Nonempty := by
  obtain ⟨⟨T, ⟨j, hj⟩, hR⟩, -⟩ := h
  refine ⟨j, (mem_activeOn l).2 fun v hv => ?_⟩
  rw [hR] at hv
  exact ((mem_faceOf l).1 hv).2 j hj

/-- The mean of the functions that are `1` on `R`. -/
def meanOn (R : Finset E) : E →ᵃ[ℝ] ℝ := ((activeOn l R).card : ℝ)⁻¹ • ∑ j ∈ activeOn l R, l j

theorem meanOn_apply (R : Finset E) (x : E) :
    meanOn l R x = ((activeOn l R).card : ℝ)⁻¹ * ∑ j ∈ activeOn l R, l j x := by
  have h : ∀ s : Finset J, (∑ j ∈ s, l j) x = ∑ j ∈ s, l j x := fun s => by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [meanOn, AffineMap.coe_smul, Pi.smul_apply, h, smul_eq_mul]

theorem one_sub_meanOn {R : Finset E} (h : (activeOn l R).Nonempty) (x : E) :
    1 - meanOn l R x = ((activeOn l R).card : ℝ)⁻¹ * ∑ j ∈ activeOn l R, (1 - l j x) := by
  have hc : ((activeOn l R).card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [meanOn_apply, Finset.sum_sub_distrib, mul_sub]
  simp [hc]

theorem meanOn_le {R : Finset E} (h : (activeOn l R).Nonempty) {x : E} (hx : x ∈ poly l) :
    meanOn l R x ≤ 1 := by
  have h1 := one_sub_meanOn l h x
  have : 0 ≤ ((activeOn l R).card : ℝ)⁻¹ * ∑ j ∈ activeOn l R, (1 - l j x) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sub_nonneg.2 (hx j))
  linarith

theorem meanOn_eq_one_iff {R : Finset E} (h : (activeOn l R).Nonempty) {x : E} (hx : x ∈ poly l) :
    meanOn l R x = 1 ↔ ∀ j ∈ activeOn l R, l j x = 1 := by
  have h1 := one_sub_meanOn l h x
  have hc : ((activeOn l R).card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast h.card_pos.ne')
  rw [eq_comm, ← sub_eq_zero, h1, mul_eq_zero, or_iff_right hc,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hx j)]
  exact forall₂_congr fun j _ => by rw [sub_eq_zero, eq_comm]

/-- **The faces of a polytope, as the data for the cutting lemma.** -/
def polyFaces : Faces (vertices l) (Face l) where
  r R := R.1
  m R := meanOn l R.1
  sub R := subset_of_isProperFace l R.2
  le R v hv := meanOn_le l (activeOn_nonempty l R.2) (mem_poly_of_mem_vertices l hv)
  eq_iff R v hv := by
    rw [meanOn_eq_one_iff l (activeOn_nonempty l R.2) (mem_poly_of_mem_vertices l hv)]
    constructor
    · intro h
      obtain ⟨⟨T, -, hR⟩, -⟩ := R.2
      rw [hR]
      refine (mem_faceOf l).2 ⟨hv, fun j hj => h j ((mem_activeOn l).2 fun w hw => ?_)⟩
      rw [hR] at hw
      exact ((mem_faceOf l).1 hw).2 j hj
    · exact fun h j hj => (mem_activeOn l).1 hj v h
  nonempty R := R.2.2.1
  proper R := R.2.2.2
  inj _ _ h := Subtype.ext h
  inter R S _ h := by
    obtain ⟨⟨T, hT, hR⟩, -, hp⟩ := R.2
    obtain ⟨⟨U, -, hS⟩, -, -⟩ := S.2
    have e : R.1 ∩ S.1 = faceOf l (T ∪ U) := by
      ext v
      rw [Finset.mem_inter, hR, hS, mem_faceOf, mem_faceOf, mem_faceOf]
      constructor
      · rintro ⟨⟨hv, h1⟩, -, h2⟩
        exact ⟨hv, fun j hj => hj.elim (h1 j) (h2 j)⟩
      · rintro ⟨hv, h1⟩
        exact ⟨⟨hv, fun j hj => h1 j (Or.inl hj)⟩, hv, fun j hj => h1 j (Or.inr hj)⟩
    refine ⟨⟨R.1 ∩ S.1, ⟨T ∪ U, hT.mono subset_union_left, e⟩, h, fun h' => hp ?_⟩, rfl⟩
    exact h'.trans Finset.inter_subset_left

end SmoothAsphericalDimFour.Geometry
