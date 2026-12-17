/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Basic

/-!
# Finite unions of closed convex sets

* `exists_finComplex_of_convex`: a finite union of closed convex sets in a normed space is homotopy
  equivalent to a finite simplicial complex.
* `nonempty_homotopyEquiv_of_retract`: let `F` embed a compact space `P` in a set `A` of a normed
  space, and let `Φ` map `A` to the image of `F`.  If the segment from `z` to `Φ z` stays in `A`,
  and stays in the image of `F` if `z` is there, then `F` is a homotopy equivalence from `P` to `A`.

For the first statement, let `Q j` be the convex sets.  The vertices are one point in each nonempty
intersection of some of the `Q j`.  A set of vertices is a face if one `Q j` contains it.  The
weight of a vertex `v` at `x` is the product of the distances from `x` to those `Q j` that do not
contain `v`.  So if `v` has positive weight at a point of `Q j`, then `v` lies in `Q j`.  Hence all
homotopies are straight lines inside one `Q j` or inside one simplex.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open ContinuousMap
open scoped unitInterval

noncomputable section

/-! ## Straight lines -/

section Segment

theorem segment_mem_of_convex {T : Type*} [AddCommGroup T] [Module ℝ T] {Q : Set T}
    (hQ : Convex ℝ Q) {x y : T} (hx : x ∈ Q) (hy : y ∈ Q) (τ : I) :
    (1 - (τ : ℝ)) • x + (τ : ℝ) • y ∈ Q :=
  hQ hx hy (sub_nonneg.mpr τ.2.2) τ.2.1 (sub_add_cancel 1 (τ : ℝ))

variable {X T : Type*} [TopologicalSpace X] [NormedAddCommGroup T] [NormedSpace ℝ T] {A : Set T}

/-- Two maps into `A` are homotopic if the segments between their values stay in `A`. -/
theorem homotopic_of_segment (f g : C(X, A))
    (h : ∀ (x : X) (τ : I), (1 - (τ : ℝ)) • (f x : T) + (τ : ℝ) • (g x : T) ∈ A) :
    f.Homotopic g :=
  ⟨{ toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (f p.2 : T) + (p.1 : ℝ) • (g p.2 : T), h p.2 p.1⟩
     continuous_toFun := Continuous.subtype_mk (by fun_prop) _
     map_zero_left := fun x ↦ Subtype.ext (by
      change (1 - ((0 : I) : ℝ)) • (f x : T) + ((0 : I) : ℝ) • (g x : T) = f x
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero])
     map_one_left := fun x ↦ Subtype.ext (by
      change (1 - ((1 : I) : ℝ)) • (f x : T) + ((1 : I) : ℝ) • (g x : T) = g x
      rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]) }⟩

/-- A compact space embedded in `A` is homotopy equivalent to `A` if straight lines retract `A` onto
its image and keep the image in itself. -/
theorem nonempty_homotopyEquiv_of_retract {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (F : C(P, T)) (hF : Function.Injective F) (hFA : ∀ p, F p ∈ A) (Φ : C(T, T))
    (h1 : ∀ z ∈ A, Φ z ∈ Set.range F)
    (h2 : ∀ z ∈ A, ∀ τ : I, (1 - (τ : ℝ)) • z + (τ : ℝ) • Φ z ∈ A)
    (h3 : ∀ (p : P) (τ : I), (1 - (τ : ℝ)) • F p + (τ : ℝ) • Φ (F p) ∈ Set.range F) :
    Nonempty (P ≃ₕ A) := by
  let E : P ≃ₜ Set.range F := (F.continuous.isClosedEmbedding hF).isEmbedding.toHomeomorph
  have hE : ∀ y : Set.range F, F (E.symm y) = y := fun y ↦
    congrArg Subtype.val (E.apply_symm_apply y)
  let i : C(P, A) := ⟨fun p ↦ ⟨F p, hFA p⟩, F.continuous.subtype_mk _⟩
  let G : C(A, P) := ⟨fun z ↦ E.symm ⟨Φ z, h1 z z.2⟩,
    E.symm.continuous.comp ((Φ.continuous.comp continuous_subtypeVal).subtype_mk _)⟩
  have hG : ∀ z : A, F (G z) = Φ z := fun z ↦ hE ⟨Φ z, h1 z z.2⟩
  have hl : (ContinuousMap.id P).Homotopic (G.comp i) :=
    ⟨{ toFun := fun q ↦ E.symm ⟨(1 - (q.1 : ℝ)) • F q.2 + (q.1 : ℝ) • Φ (F q.2), h3 q.2 q.1⟩
       continuous_toFun := E.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
       map_zero_left := fun p ↦ hF ((hE _).trans (by
        change (1 - ((0 : I) : ℝ)) • F p + ((0 : I) : ℝ) • Φ (F p) = F p
        rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]))
       map_one_left := fun p ↦ hF ((hE _).trans (by
        refine Eq.trans ?_ (hG (i p)).symm
        change (1 - ((1 : I) : ℝ)) • F p + ((1 : I) : ℝ) • Φ (F p) = Φ (F p)
        rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add])) }⟩
  have hr : (ContinuousMap.id A).Homotopic (i.comp G) := by
    refine homotopic_of_segment _ _ fun z τ ↦ ?_
    change (1 - (τ : ℝ)) • (z : T) + (τ : ℝ) • F (G z) ∈ A
    rw [hG]
    exact h2 z z.2 τ
  exact ⟨⟨i, G, hl.symm, hr.symm⟩⟩

end Segment

/-! ## Points of a simplicial complex -/

section Space

variable {V : Type} [Fintype V] {L : FinComplex V}

theorem norm_eq_one_of_mem_space {y : V → ℝ} (hy : y ∈ L.space) : ‖y‖ = 1 := by
  obtain ⟨h0, ⟨v, hv⟩, -⟩ := hy
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (h0 w).1]
    exact (h0 w).2
  · calc (1 : ℝ) = y v := hv.symm
      _ ≤ ‖y v‖ := le_abs_self _
      _ ≤ ‖y‖ := norm_le_pi_norm y v

/-- A nonnegative function, not zero, that is supported on a face becomes a point of the complex
when it is divided by its largest value. -/
theorem normalize_mem_space {s : Finset V} (hs : s ∈ L.faces) {y : V → ℝ} (h0 : ∀ v, 0 ≤ y v)
    (hy : y ≠ 0) (hsupp : ∀ v, 0 < y v → v ∈ s) : ‖y‖⁻¹ • y ∈ L.space := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hle : ∀ v, y v ≤ ‖y‖ := fun v ↦ (le_abs_self _).trans (norm_le_pi_norm y v)
  obtain ⟨v₁, -⟩ := Function.ne_iff.mp hy
  have : Nonempty V := ⟨v₁⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_max y
  have hv : ‖y‖ = y v₀ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (h0 v₀)).mpr fun v ↦ ?_) (hle v₀)
    rw [Real.norm_of_nonneg (h0 v)]
    exact hv₀ v
  have hinv : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  refine ⟨fun v ↦ ⟨mul_nonneg hinv.le (h0 v), ?_⟩, ⟨v₀, ?_⟩, s, hs, fun v h ↦ hsupp v ?_⟩
  · calc ‖y‖⁻¹ * y v ≤ ‖y‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left (hle v) hinv.le
      _ = 1 := inv_mul_cancel₀ hn.ne'
  · calc ‖y‖⁻¹ * y v₀ = ‖y‖⁻¹ * ‖y‖ := by rw [hv]
      _ = 1 := inv_mul_cancel₀ hn.ne'
  · exact (mul_pos_iff_of_pos_left hinv).mp h

end Space

/-! ## The complex of a family of convex sets -/

namespace ConvexUnion

variable {T J : Type}

/-- The vertices: sets of indices whose convex sets have a common point. -/
def Vert (Q : J → Set T) : Type := {τ : Set J // τ.Nonempty ∧ (⋂ j ∈ τ, Q j).Nonempty}

variable {Q : J → Set T}

instance [Finite J] : Finite (Vert Q) :=
  inferInstanceAs (Finite {τ : Set J // τ.Nonempty ∧ (⋂ j ∈ τ, Q j).Nonempty})

instance [Finite J] : Fintype (Vert Q) := Fintype.ofFinite _

/-- The chosen common point. -/
def Vert.pt (v : Vert Q) : T := v.2.2.some

theorem Vert.pt_mem (v : Vert Q) {j : J} (hj : j ∈ v.1) : v.pt ∈ Q j :=
  Set.mem_iInter₂.mp v.2.2.some_mem j hj

variable (Q) in
/-- A set of vertices is a face if one of the convex sets contains it. -/
def cov : FinComplex (Vert Q) where
  faces := {s | ∃ j, ∀ v ∈ s, v.pt ∈ Q j}
  down_closed := fun _ _ ⟨j, hj⟩ hts ↦ ⟨j, fun v hv ↦ hj v (hts hv)⟩
  singleton_mem := fun v ↦ by
    obtain ⟨j, hj⟩ := v.2.1
    refine ⟨j, fun v' hv' ↦ ?_⟩
    rw [Finset.mem_singleton.mp hv']
    exact v.pt_mem hj

/-- What it means to be a point of the complex, up to a positive factor. -/
structure IsPoint (y : Vert Q → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ y v
  ne_zero : y ≠ 0
  supp : ∃ j, ∀ v, 0 < y v → v.pt ∈ Q j

variable [Fintype J]

theorem sum_pos_of_ne_zero {y : Vert Q → ℝ} (h0 : ∀ v, 0 ≤ y v) (hy : y ≠ 0) : 0 < ∑ v, y v := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun v _ ↦ h0 v) ⟨v, Finset.mem_univ v, lt_of_le_of_ne (h0 v) (Ne.symm hv)⟩

theorem isPoint_of_mem {y : Vert Q → ℝ} (hy : y ∈ (cov Q).space) : IsPoint y := by
  have hn := norm_eq_one_of_mem_space hy
  obtain ⟨h0, -, s, ⟨j, hj⟩, hs⟩ := hy
  refine ⟨fun v ↦ (h0 v).1, fun h ↦ ?_, j, fun v hv ↦ hj v (hs v hv)⟩
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem IsPoint.normalize_mem {y : Vert Q → ℝ} (hy : IsPoint y) : ‖y‖⁻¹ • y ∈ (cov Q).space := by
  classical
  obtain ⟨j, hj⟩ := hy.supp
  have hs : (Finset.univ.filter fun v ↦ 0 < y v) ∈ (cov Q).faces :=
    ⟨j, fun v hv ↦ hj v (Finset.mem_filter.mp hv).2⟩
  exact normalize_mem_space hs hy.nonneg hy.ne_zero fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩

theorem continuous_normalize {X : Type*} [TopologicalSpace X] {f : X → Vert Q → ℝ}
    (hf : Continuous f) (h : ∀ x, IsPoint (f x)) : Continuous fun x ↦ ‖f x‖⁻¹ • f x :=
  (hf.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (h x).ne_zero).smul hf

/-- Two maps into the complex are homotopic if for each point one of the convex sets contains the
vertices of both values. -/
theorem homotopic_of_common_face {X : Type*} [TopologicalSpace X] (f g : C(X, (cov Q).space))
    (h : ∀ x, ∃ j, (∀ v, 0 < (f x).1 v → v.pt ∈ Q j) ∧ ∀ v, 0 < (g x).1 v → v.pt ∈ Q j) :
    f.Homotopic g := by
  have hp : ∀ p : I × X, IsPoint ((1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g p.2).1) := by
    rintro ⟨τ, x⟩
    have hf0 := (isPoint_of_mem (f x).2).nonneg
    have hg0 := (isPoint_of_mem (g x).2).nonneg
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
    · obtain ⟨j, hj1, hj2⟩ := h x
      refine ⟨j, fun v hv ↦ ?_⟩
      by_contra hvj
      have h1 : (f x).1 v = 0 := le_antisymm (not_lt.mp fun h ↦ hvj (hj1 v h)) (hf0 v)
      have h2 : (g x).1 v = 0 := le_antisymm (not_lt.mp fun h ↦ hvj (hj2 v h)) (hg0 v)
      have h3 : 0 < (1 - (τ : ℝ)) * (f x).1 v + (τ : ℝ) * (g x).1 v := hv
      rw [h1, h2, mul_zero, mul_zero, add_zero] at h3
      exact lt_irrefl _ h3
  have hcont : Continuous fun p : I × X ↦
      (1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g p.2).1 := by fun_prop
  exact ⟨{
    toFun := fun p ↦ ⟨_, (hp p).normalize_mem⟩
    continuous_toFun := (continuous_normalize hcont hp).subtype_mk _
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

variable [NormedAddCommGroup T]

open Classical in
/-- The weight of a vertex: the product of the distances to the sets that do not contain it. -/
def weight (x : T) (v : Vert Q) : ℝ :=
  ∏ j, if v.pt ∈ Q j then 1 else Metric.infDist x (Q j)

theorem weight_nonneg (x : T) (v : Vert Q) : 0 ≤ weight x v := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · exact zero_le_one
  · exact Metric.infDist_nonneg

theorem continuous_weight : Continuous (weight (Q := Q)) := by
  refine continuous_pi fun v ↦ continuous_finsetProd _ fun j _ ↦ ?_
  by_cases h : v.pt ∈ Q j
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact Metric.continuous_infDist_pt _

theorem pt_mem_of_weight_pos {x : T} {j : J} (hx : x ∈ Q j) {v : Vert Q} (hv : 0 < weight x v) :
    v.pt ∈ Q j := by
  by_contra h
  refine hv.ne' (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [ite_eq_right h]
  exact Metric.infDist_zero_of_mem hx

theorem weight_ne_zero (hc : ∀ j, IsClosed (Q j)) (hne : ∀ j, (Q j).Nonempty) {x : T} {j : J}
    (hx : x ∈ Q j) : weight (Q := Q) x ≠ 0 := by
  let v : Vert Q := ⟨{i | x ∈ Q i}, ⟨j, hx⟩, ⟨x, Set.mem_iInter₂.mpr fun _ hi ↦ hi⟩⟩
  have hv : 0 < weight x v := by
    refine Finset.prod_pos fun i _ ↦ ?_
    split_ifs with h
    · exact one_pos
    · exact ((hc i).notMem_iff_infDist_pos (hne i)).mp fun hi ↦ h (v.pt_mem hi)
  exact fun h ↦ hv.ne' (congrFun h v)

theorem isPoint_weight (hc : ∀ j, IsClosed (Q j)) (hne : ∀ j, (Q j).Nonempty) {x : T}
    (hx : x ∈ ⋃ j, Q j) : IsPoint (weight (Q := Q) x) := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  exact ⟨weight_nonneg x, weight_ne_zero hc hne hj, j, fun _ hv ↦ pt_mem_of_weight_pos hj hv⟩

variable [NormedSpace ℝ T]

/-- The centre of mass of the vertices. -/
def center (y : Vert Q → ℝ) : T := Finset.univ.centerMass y Vert.pt

theorem center_mem (hx : ∀ j, Convex ℝ (Q j)) {y : Vert Q → ℝ} (h0 : ∀ v, 0 ≤ y v) (hy : y ≠ 0)
    {j : J} (h : ∀ v, 0 < y v → v.pt ∈ Q j) : center y ∈ Q j := by
  classical
  have hfilter := Finset.centerMass_filter_ne_zero (t := Finset.univ) (w := y) (z := Vert.pt)
  have hpos : ∀ v ∈ Finset.univ.filter fun v ↦ y v ≠ 0, 0 < y v := fun v hv ↦
    lt_of_le_of_ne (h0 v) (Ne.symm (Finset.mem_filter.mp hv).2)
  rw [center, ← hfilter]
  refine (hx j).centerMass_mem (fun v _ ↦ h0 v) (Finset.sum_pos hpos ?_) fun v hv ↦ h v (hpos v hv)
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

theorem continuous_center {X : Type*} [TopologicalSpace X] {f : X → Vert Q → ℝ} (hf : Continuous f)
    (h : ∀ x, ∑ v, f x v ≠ 0) : Continuous fun x ↦ center (f x) := by
  have hv : ∀ v, Continuous fun x ↦ f x v := fun v ↦ (continuous_apply v).comp hf
  have h1 : Continuous fun x ↦ ∑ v, f x v := continuous_finsetSum _ fun v _ ↦ hv v
  have h2 : Continuous fun x ↦ ∑ v, f x v • v.pt :=
    continuous_finsetSum _ fun v _ ↦ (hv v).smul continuous_const
  exact (h1.inv₀ h).smul h2

theorem nonempty_homotopyEquiv (hc : ∀ j, IsClosed (Q j)) (hx : ∀ j, Convex ℝ (Q j))
    (hne : ∀ j, (Q j).Nonempty) : Nonempty ((⋃ j, Q j : Set T) ≃ₕ (cov Q).space) := by
  let φ : C((⋃ j, Q j : Set T), (cov Q).space) :=
    ⟨fun x ↦ ⟨‖weight (Q := Q) x.1‖⁻¹ • weight x.1, (isPoint_weight hc hne x.2).normalize_mem⟩,
      (continuous_normalize (continuous_weight.comp continuous_subtypeVal)
        fun x ↦ isPoint_weight hc hne x.2).subtype_mk _⟩
  have hcenter : ∀ y : (cov Q).space, center y.1 ∈ ⋃ j, Q j := fun y ↦ by
    have hy := isPoint_of_mem y.2
    obtain ⟨j, hj⟩ := hy.supp
    exact Set.mem_iUnion.mpr ⟨j, center_mem hx hy.nonneg hy.ne_zero hj⟩
  let ψ : C((cov Q).space, (⋃ j, Q j : Set T)) :=
    ⟨fun y ↦ ⟨center y.1, hcenter y⟩, (continuous_center continuous_subtypeVal fun y ↦
      (sum_pos_of_ne_zero (isPoint_of_mem y.2).nonneg (isPoint_of_mem y.2).ne_zero).ne').subtype_mk
        _⟩
  -- the vertices that carry `φ x` lie in every `Q j` that contains `x`
  have hφ : ∀ (x : (⋃ j, Q j : Set T)) (j : J), x.1 ∈ Q j → ∀ v, 0 < (φ x).1 v → v.pt ∈ Q j := by
    intro x j hxj v hv
    have h1 : 0 < ‖weight (Q := Q) x.1‖⁻¹ * weight x.1 v := hv
    have h2 : 0 < ‖weight (Q := Q) x.1‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (isPoint_weight hc hne x.2).ne_zero)
    exact pt_mem_of_weight_pos hxj ((mul_pos_iff_of_pos_left h2).mp h1)
  refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
  · refine homotopic_of_segment _ _ fun x τ ↦ ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp x.2
    have hy := isPoint_of_mem (φ x).2
    exact Set.mem_iUnion.mpr
      ⟨j, segment_mem_of_convex (hx j) (center_mem hx hy.nonneg hy.ne_zero (hφ x j hj)) hj τ⟩
  · refine homotopic_of_common_face _ _ fun y ↦ ?_
    have hy := isPoint_of_mem y.2
    obtain ⟨j, hj⟩ := hy.supp
    exact ⟨j, hφ (ψ y) j (center_mem hx hy.nonneg hy.ne_zero hj), hj⟩

end ConvexUnion

/-- **A finite union of closed convex sets in a normed space is homotopy equivalent to a finite
simplicial complex.** -/
theorem exists_finComplex_of_convex {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {𝒬 : Set (Set T)} (hfin : 𝒬.Finite) (hc : ∀ q ∈ 𝒬, IsClosed q) (hx : ∀ q ∈ 𝒬, Convex ℝ q) :
    ∃ (V : Type) (_ : Fintype V) (L : FinComplex V), Nonempty ((⋃₀ 𝒬 : Set T) ≃ₕ L.space) := by
  let 𝒬' : Set (Set T) := {q ∈ 𝒬 | q.Nonempty}
  have hsub : 𝒬' ⊆ 𝒬 := fun _ h ↦ And.left h
  have : Finite 𝒬' := (hfin.subset hsub).to_subtype
  have : Fintype 𝒬' := Fintype.ofFinite _
  have hU : ⋃₀ 𝒬 = ⋃ q : 𝒬', q.1 := by
    ext x
    constructor
    · rintro ⟨q, hq, hxq⟩
      exact Set.mem_iUnion.mpr ⟨⟨q, hq, x, hxq⟩, hxq⟩
    · intro h
      obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp h
      exact ⟨q.1, q.2.1, hxq⟩
  rw [hU]
  exact ⟨ConvexUnion.Vert fun q : 𝒬' ↦ q.1, inferInstance, ConvexUnion.cov fun q : 𝒬' ↦ q.1,
    ConvexUnion.nonempty_homotopyEquiv
    (fun q ↦ hc q.1 q.2.1) (fun q ↦ hx q.1 q.2.1) fun q ↦ q.2.2⟩

end

end BorsukMutualDomination.Construction
