/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.StraightLines

/-!
# The complex of the corners of convex sets

`exists_homotopyEquiv_nerve`: let `𝒬` be finitely many closed convex sets in a normed space and `W`
finitely many points, such that for every point `x` of the union one point of `W` lies in all
members of `𝒬` that contain `x`.  Then the union is homotopy equivalent to the finite complex with
the vertices `W`, where a set of vertices is a face if one member of `𝒬` contains it.

The weight of `v` at `x` is the product of the distances from `x` to the members of `𝒬` that do not
contain `v`.  So if `v` has positive weight at a point of a member of `𝒬`, then `v` lies in this
member.  Hence all homotopies are straight lines inside one convex set or inside one face.  This is
a form of the nerve theorem of Borsuk, Leray and Weil.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open BorsukMutualDomination.Construction ContinuousMap
open scoped unitInterval

noncomputable section

/-! ## Maps to a complex given by weights -/

section Weights

variable {V : Type} [Fintype V] {L : FinComplex V}

/-- A nonnegative function, not zero, that is positive on a face only. -/
structure IsWeight (L : FinComplex V) (y : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ y v
  ne_zero : y ≠ 0
  supp : ∃ s ∈ L.faces, ∀ v, 0 < y v → v ∈ s

theorem isWeight_of_mem {y : V → ℝ} (hy : y ∈ L.space) : IsWeight L y := by
  have hn := norm_eq_one_of_mem_space hy
  refine ⟨fun v ↦ (hy.1 v).1, fun h ↦ ?_, hy.2.2⟩
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem IsWeight.normalize_mem {y : V → ℝ} (hy : IsWeight L y) : ‖y‖⁻¹ • y ∈ L.space := by
  obtain ⟨s, hs, h⟩ := hy.supp
  exact normalize_mem_space hs hy.nonneg hy.ne_zero h

theorem sum_pos_of_weight {y : V → ℝ} (h0 : ∀ v, 0 ≤ y v) (hy : y ≠ 0) : 0 < ∑ v, y v := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun v _ ↦ h0 v) ⟨v, Finset.mem_univ v, lt_of_le_of_ne (h0 v) (Ne.symm hv)⟩

variable {X : Type*} [TopologicalSpace X]

/-- The map to the complex that divides the weights by the largest one. -/
def toSpace (f : C(X, V → ℝ)) (h : ∀ x, IsWeight L (f x)) : C(X, L.space) :=
  ⟨fun x ↦ ⟨‖f x‖⁻¹ • f x, (h x).normalize_mem⟩,
    ((f.continuous.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (h x).ne_zero).smul
      f.continuous).subtype_mk _⟩

theorem toSpace_pos {f : C(X, V → ℝ)} {h : ∀ x, IsWeight L (f x)} {x : X} {v : V}
    (hv : 0 < (toSpace f h x).1 v) : 0 < f x v := by
  have h1 : 0 < ‖f x‖⁻¹ * f x v := hv
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (h x).ne_zero))).mp h1

/-- Two maps into a complex are homotopic if for each point one face carries both values. -/
theorem homotopic_of_common_face (f g : C(X, L.space))
    (h : ∀ x, ∃ s ∈ L.faces, (∀ v, 0 < (f x).1 v → v ∈ s) ∧ ∀ v, 0 < (g x).1 v → v ∈ s) :
    f.Homotopic g := by
  have hcont : Continuous fun p : I × X ↦
      (1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g p.2).1 := by fun_prop
  have hw : ∀ p : I × X, IsWeight L ((1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g p.2).1) := by
    rintro ⟨τ, x⟩
    have hf0 := (isWeight_of_mem (f x).2).nonneg
    have hg0 := (isWeight_of_mem (g x).2).nonneg
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
    refine ⟨fun v ↦ add_nonneg (mul_nonneg hτ1 (hf0 v)) (mul_nonneg hτ0 (hg0 v)), fun h0 ↦ ?_, ?_⟩
    · obtain ⟨-, ⟨v, hv⟩, -⟩ := (f x).2
      obtain ⟨-, ⟨w, hw⟩, -⟩ := (g x).2
      have h1 : (1 - (τ : ℝ)) * (f x).1 v + (τ : ℝ) * (g x).1 v = 0 := congrFun h0 v
      have h2 : (1 - (τ : ℝ)) * (f x).1 w + (τ : ℝ) * (g x).1 w = 0 := congrFun h0 w
      have h3 := mul_nonneg hτ0 (hg0 v)
      have h4 := mul_nonneg hτ1 (hf0 w)
      rw [hv] at h1
      rw [hw] at h2
      linarith
    · obtain ⟨s, hs, h1, h2⟩ := h x
      refine ⟨s, hs, fun v hv ↦ ?_⟩
      by_contra hvs
      have h3 : (f x).1 v = 0 := le_antisymm (not_lt.mp fun h ↦ hvs (h1 v h)) (hf0 v)
      have h4 : (g x).1 v = 0 := le_antisymm (not_lt.mp fun h ↦ hvs (h2 v h)) (hg0 v)
      have h5 : 0 < (1 - (τ : ℝ)) * (f x).1 v + (τ : ℝ) * (g x).1 v := hv
      rw [h3, h4, mul_zero, mul_zero, add_zero] at h5
      exact lt_irrefl _ h5
  let H : C(I × X, L.space) := toSpace ⟨_, hcont⟩ hw
  exact ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun x ↦ Subtype.ext (by
      have h1 : (1 - ((0 : I) : ℝ)) • (f x).1 + ((0 : I) : ℝ) • (g x).1 = (f x).1 := by
        rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      change ‖(1 - ((0 : I) : ℝ)) • (f x).1 + ((0 : I) : ℝ) • (g x).1‖⁻¹ •
        ((1 - ((0 : I) : ℝ)) • (f x).1 + ((0 : I) : ℝ) • (g x).1) = (f x).1
      rw [h1, norm_eq_one_of_mem_space (f x).2, inv_one, one_smul])
    map_one_left := fun x ↦ Subtype.ext (by
      have h1 : (1 - ((1 : I) : ℝ)) • (f x).1 + ((1 : I) : ℝ) • (g x).1 = (g x).1 := by
        rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
      change ‖(1 - ((1 : I) : ℝ)) • (f x).1 + ((1 : I) : ℝ) • (g x).1‖⁻¹ •
        ((1 - ((1 : I) : ℝ)) • (f x).1 + ((1 : I) : ℝ) • (g x).1) = (g x).1
      rw [h1, norm_eq_one_of_mem_space (g x).2, inv_one, one_smul]) }⟩

end Weights

/-! ## The complex of the corners -/

section Nerve

variable {T : Type} {𝒬 : Set (Set T)} {W : Set T}

/-- A set of corners is a face if one of the sets contains it. -/
def nerve (hWQ : ∀ w ∈ W, ∃ q ∈ 𝒬, w ∈ q) : FinComplex W where
  faces := {s | ∃ q ∈ 𝒬, ∀ v ∈ s, (v : T) ∈ q}
  down_closed := fun _ _ ⟨q, hq, h⟩ hts ↦ ⟨q, hq, fun v hv ↦ h v (hts hv)⟩
  singleton_mem := fun v ↦ by
    obtain ⟨q, hq, h⟩ := hWQ v v.2
    refine ⟨q, hq, fun v' hv' ↦ ?_⟩
    rw [Finset.mem_singleton.mp hv']
    exact h

variable [NormedAddCommGroup T]

open Classical in
/-- The weight of a corner: the product of the distances to the sets that do not contain it. -/
def cornerWeight [Fintype 𝒬] (x : T) (v : W) : ℝ :=
  ∏ q : 𝒬, if (v : T) ∈ q.1 then 1 else Metric.infDist x q.1

section Weight

variable [Fintype 𝒬]

theorem cornerWeight_nonneg (x : T) (v : W) : 0 ≤ cornerWeight (𝒬 := 𝒬) x v := by
  refine Finset.prod_nonneg fun q _ ↦ ?_
  split_ifs
  · exact zero_le_one
  · exact Metric.infDist_nonneg

theorem continuous_cornerWeight :
    Continuous fun (x : T) (v : W) ↦ cornerWeight (𝒬 := 𝒬) x v := by
  refine continuous_pi fun v ↦ continuous_finsetProd _ fun q _ ↦ ?_
  by_cases h : (v : T) ∈ q.1
  · simp only [if_pos h]
    exact continuous_const
  · simp only [if_neg h]
    exact Metric.continuous_infDist_pt _

theorem mem_of_cornerWeight_pos {x : T} {q : Set T} (hq : q ∈ 𝒬) (hx : x ∈ q) {v : W}
    (hv : 0 < cornerWeight (𝒬 := 𝒬) x v) : (v : T) ∈ q := by
  by_contra h
  refine hv.ne' (Finset.prod_eq_zero (Finset.mem_univ (⟨q, hq⟩ : 𝒬)) ?_)
  rw [if_neg h]
  exact Metric.infDist_zero_of_mem hx

theorem cornerWeight_pos (hc : ∀ q ∈ 𝒬, IsClosed q) (hne : ∀ q ∈ 𝒬, q.Nonempty) {x : T} {v : W}
    (h : ∀ q ∈ 𝒬, x ∈ q → (v : T) ∈ q) : 0 < cornerWeight (𝒬 := 𝒬) x v := by
  refine Finset.prod_pos fun q _ ↦ ?_
  split_ifs with hvq
  · exact one_pos
  · exact ((hc q.1 q.2).notMem_iff_infDist_pos (hne q.1 q.2)).mp fun hx ↦ hvq (h q.1 q.2 hx)

end Weight

variable [NormedSpace ℝ T] [Fintype W]

/-- The centre of mass of the corners. -/
def cornerCenter (y : W → ℝ) : T := Finset.univ.centerMass y Subtype.val

theorem cornerCenter_mem {q : Set T} (hx : Convex ℝ q) {y : W → ℝ} (h0 : ∀ v, 0 ≤ y v)
    (hy : y ≠ 0) (h : ∀ v, 0 < y v → (v : T) ∈ q) : cornerCenter y ∈ q := by
  classical
  have hfilter := Finset.centerMass_filter_ne_zero (t := Finset.univ) (w := y)
    (z := (Subtype.val : W → T))
  have hpos : ∀ v ∈ Finset.univ.filter fun v ↦ y v ≠ 0, 0 < y v := fun v hv ↦
    lt_of_le_of_ne (h0 v) (Ne.symm (Finset.mem_filter.mp hv).2)
  rw [cornerCenter, ← hfilter]
  refine hx.centerMass_mem (fun v _ ↦ h0 v) (Finset.sum_pos hpos ?_) fun v hv ↦ h v (hpos v hv)
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

theorem continuous_cornerCenter {X : Type*} [TopologicalSpace X] {f : X → W → ℝ}
    (hf : Continuous f) (h : ∀ x, ∑ v, f x v ≠ 0) : Continuous fun x ↦ cornerCenter (f x) := by
  have hv : ∀ v, Continuous fun x ↦ f x v := fun v ↦ (continuous_apply v).comp hf
  have h1 : Continuous fun x ↦ ∑ v, f x v := continuous_finsetSum _ fun v _ ↦ hv v
  have h2 : Continuous fun x ↦ ∑ v, f x v • (v : T) :=
    continuous_finsetSum _ fun v _ ↦ (hv v).smul continuous_const
  exact (h1.inv₀ h).smul h2

end Nerve

/-- **A finite union of closed convex sets is homotopy equivalent to the complex of the corners.**
-/
theorem exists_homotopyEquiv_nerve {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {𝒬 : Set (Set T)} (hfin : 𝒬.Finite) (hc : ∀ q ∈ 𝒬, IsClosed q) (hx : ∀ q ∈ 𝒬, Convex ℝ q)
    (hne : ∀ q ∈ 𝒬, q.Nonempty) {W : Set T} (hW : W.Finite) (hWQ : ∀ w ∈ W, ∃ q ∈ 𝒬, w ∈ q)
    (hv : ∀ x ∈ ⋃₀ 𝒬, ∃ w ∈ W, ∀ q ∈ 𝒬, x ∈ q → w ∈ q) :
    ∃ (_ : Fintype W) (L : FinComplex W),
      (∀ s : Finset W, s ∈ L.faces ↔ ∃ q ∈ 𝒬, ∀ v ∈ s, (v : T) ∈ q) ∧
        Nonempty ((⋃₀ 𝒬 : Set T) ≃ₕ L.space) := by
  classical
  let _ : Fintype 𝒬 := hfin.fintype
  let hWfin : Fintype W := hW.fintype
  refine ⟨hWfin, nerve hWQ, fun s ↦ Iff.rfl, ?_⟩
  -- the corners in one of the sets form a face
  have hface : ∀ q ∈ 𝒬, (Finset.univ.filter fun v : W ↦ (v : T) ∈ q) ∈ (nerve hWQ).faces :=
    fun q hq ↦ ⟨q, hq, fun v hv ↦ (Finset.mem_filter.mp hv).2⟩
  have hweight : ∀ x : (⋃₀ 𝒬 : Set T),
      IsWeight (nerve hWQ) (cornerWeight (𝒬 := 𝒬) (W := W) x.1) := by
    rintro ⟨x, hxQ⟩
    obtain ⟨w, hw, hwq⟩ := hv x hxQ
    have hpos : 0 < cornerWeight (𝒬 := 𝒬) x (⟨w, hw⟩ : W) := cornerWeight_pos hc hne hwq
    obtain ⟨q, hq, hxq⟩ := hxQ
    refine ⟨cornerWeight_nonneg x, fun h0 ↦ hpos.ne' (congrFun h0 _), _, hface q hq, fun v hv ↦ ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, mem_of_cornerWeight_pos hq hxq hv⟩
  let φ : C((⋃₀ 𝒬 : Set T), (nerve hWQ).space) :=
    toSpace ⟨fun x ↦ cornerWeight (𝒬 := 𝒬) (W := W) x.1,
      continuous_cornerWeight.comp continuous_subtype_val⟩ hweight
  -- the corners that carry the value at `x` lie in every set that contains `x`
  have hφ : ∀ (x : (⋃₀ 𝒬 : Set T)), ∀ q ∈ 𝒬, x.1 ∈ q → ∀ v, 0 < (φ x).1 v → (v : T) ∈ q :=
    fun x q hq hxq v hv ↦ mem_of_cornerWeight_pos hq hxq (toSpace_pos hv)
  have hcenter : ∀ y ∈ (nerve hWQ).space, ∀ q ∈ 𝒬, (∀ v, 0 < y v → (v : T) ∈ q) →
      cornerCenter y ∈ q := fun y hy q hq h ↦
    cornerCenter_mem (hx q hq) (isWeight_of_mem hy).nonneg (isWeight_of_mem hy).ne_zero h
  have hsupp : ∀ y ∈ (nerve hWQ).space, ∃ q ∈ 𝒬, ∀ v, 0 < y v → (v : T) ∈ q := by
    intro y hy
    obtain ⟨s, ⟨q, hq, hsq⟩, hys⟩ := (isWeight_of_mem hy).supp
    exact ⟨q, hq, fun v hv ↦ hsq v (hys v hv)⟩
  have hmem : ∀ y : (nerve hWQ).space, cornerCenter y.1 ∈ ⋃₀ 𝒬 := by
    intro y
    obtain ⟨q, hq, h⟩ := hsupp y.1 y.2
    exact ⟨q, hq, hcenter y.1 y.2 q hq h⟩
  let ψ : C((nerve hWQ).space, (⋃₀ 𝒬 : Set T)) :=
    ⟨fun y ↦ ⟨cornerCenter y.1, hmem y⟩,
      (continuous_cornerCenter continuous_subtype_val fun y ↦
        (sum_pos_of_weight (isWeight_of_mem y.2).nonneg
          (isWeight_of_mem y.2).ne_zero).ne').subtype_mk hmem⟩
  refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
  · refine homotopic_of_segment _ _ fun x τ ↦ ?_
    obtain ⟨q, hq, hxq⟩ := x.2
    exact ⟨q, hq, segment_mem_of_convex (hx q hq)
      (hcenter (φ x).1 (φ x).2 q hq (hφ x q hq hxq)) hxq τ⟩
  · refine homotopic_of_common_face _ _ fun y ↦ ?_
    obtain ⟨q, hq, h⟩ := hsupp y.1 y.2
    refine ⟨_, hface q hq, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        hφ (ψ y) q hq (hcenter y.1 y.2 q hq h) v hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h v hv⟩

end

end BorsukMutualDomination
