/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.ManifoldDegree.ChartBalls

/-!
# When the top homology of a closed manifold is not zero

Let `M` be a compact connected Hausdorff space with balls of dimension `k + 1 ≥ 2` (`HasBalls`), for
example a closed connected topological manifold.  Its top homology `H_{k+1}(M; ℤ)` is `0` or `ℤ`.
This file moves the statement "it is not `0`" from one space to another one.  No orientation is
defined.

* `eq_zero_of_bd_eq_zero`: if `M` is the union of two open sets `A` and `B`, both different from
  `M`, then the boundary map `H_{k+1}(M) → H_k(A ∩ B)` of Mayer-Vietoris is injective.
* `not_isZero_of_line`: if `H_{k+1}(M) ≠ 0` and `F × ℝ` is an open piece of `M`, where `F` is
  compact and not empty, then `H_k(F) ≠ 0`.  Here `k ≥ 2`.
* `not_isZero_of_plane`: the same for `F × ℂ`, for a closed connected manifold `F` of dimension
  `k ≥ 2` in a manifold of dimension `k + 2`.
* `not_isZero_of_exchange`: let `H_{k+1}(M) ≠ 0` and `M = A ∪ B`, with `A` and `B` open and both
  different from `M`.  Let `N` be a space that one gets from `M` when the open piece `B` is
  exchanged for an open piece `B'` with `H_k(B') = 0`.  Then `H_{k+1}(N) ≠ 0`.

The reason for the first item: a class that comes from an open set `A ≠ M` has local class zero at
the points outside of `A`, so it is zero.

No human expert has reviewed this.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Topology

namespace AsphericalHopfQuestion.ManifoldDegree

open AsphericalHopfQuestion.Construction

noncomputable section

/-! ## 1. More about the boundary map -/

section Boundary

variable {X : Type} [TopologicalSpace X] {U V : Set X}

theorem isZero_of_forall_eq_zero {i : ℕ} (h : ∀ a : Homology i X, a = 0) :
    IsZero (Homology i X) := by
  haveI : Subsingleton (Homology i X) := ⟨fun a b ↦ (h a).trans (h b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem exists_ne_zero {i : ℕ} (h : ¬ IsZero (Homology i X)) : ∃ a : Homology i X, a ≠ 0 := by
  by_contra hn
  exact h (isZero_of_forall_eq_zero fun a ↦ by_contra fun ha ↦ hn ⟨a, ha⟩)

/-- A class that comes from `U` has boundary zero. -/
theorem mvδ_setIncl_left {k : ℕ} (hk : 1 ≤ k) (hU : IsOpen U) (hV : IsOpen V)
    (b : Homology (k + 1) U) :
    (mvδ k hU hV).hom ((setIncl (k + 1) (Set.subset_union_left : U ⊆ U ∪ V)).hom b) = 0 := by
  have h₁ : Set.MapsTo (ContinuousMap.id X) U U := mapsTo_id_of_subset subset_rfl
  have h₂ : Set.MapsTo (ContinuousMap.id X) (∅ : Set X) V :=
    mapsTo_id_of_subset (Set.empty_subset V)
  obtain ⟨c, hc⟩ : ∃ c : Homology (k + 1) ↥(U ∪ (∅ : Set X)),
      c = (setIncl (k + 1) (Set.subset_union_left : U ⊆ U ∪ (∅ : Set X))).hom b := ⟨_, rfl⟩
  have e₁ : (setMap (k + 1) (ContinuousMap.id X) (h₁.union_union h₂)).hom c
      = (setIncl (k + 1) (Set.subset_union_left : U ⊆ U ∪ V)).hom b := by
    rw [hc]
    exact setIncl_setIncl (k + 1) (Set.subset_union_left : U ⊆ U ∪ (∅ : Set X))
      (Set.union_subset_union_right U (Set.empty_subset V)) b
  haveI : IsEmpty ↥(U ∩ (∅ : Set X)) := ⟨fun x ↦ Set.notMem_empty _ x.2.2⟩
  haveI := ModuleCat.subsingleton_of_isZero
    (isZero_homology_of_isEmpty (X := ↥(U ∩ (∅ : Set X))) hk)
  have e₂ := congrArg (fun m ↦ m.hom c)
    (mvδ_natural k (ContinuousMap.id X) hU isOpen_empty hU hV h₁ h₂)
  have e₃ : (mvδ k hU isOpen_empty).hom c = 0 := Subsingleton.elim _ _
  rw [← e₁]
  exact e₂.trans ((congrArg (fun x ↦ (setMap k (ContinuousMap.id X)
    (h₁.inter_inter h₂)).hom x) e₃).trans (map_zero _))

/-- A class that comes from `V` has boundary zero. -/
theorem mvδ_setIncl_right {k : ℕ} (hk : 1 ≤ k) (hU : IsOpen U) (hV : IsOpen V)
    (b : Homology (k + 1) V) :
    (mvδ k hU hV).hom ((setIncl (k + 1) (Set.subset_union_right : V ⊆ U ∪ V)).hom b) = 0 := by
  have h₁ : Set.MapsTo (ContinuousMap.id X) (∅ : Set X) U :=
    mapsTo_id_of_subset (Set.empty_subset U)
  have h₂ : Set.MapsTo (ContinuousMap.id X) V V := mapsTo_id_of_subset subset_rfl
  obtain ⟨c, hc⟩ : ∃ c : Homology (k + 1) ↥((∅ : Set X) ∪ V),
      c = (setIncl (k + 1) (Set.subset_union_right : V ⊆ (∅ : Set X) ∪ V)).hom b := ⟨_, rfl⟩
  have e₁ : (setMap (k + 1) (ContinuousMap.id X) (h₁.union_union h₂)).hom c
      = (setIncl (k + 1) (Set.subset_union_right : V ⊆ U ∪ V)).hom b := by
    rw [hc]
    exact setIncl_setIncl (k + 1) (Set.subset_union_right : V ⊆ (∅ : Set X) ∪ V)
      (Set.union_subset_union_left V (Set.empty_subset U)) b
  haveI : IsEmpty ↥((∅ : Set X) ∩ V) := ⟨fun x ↦ Set.notMem_empty _ x.2.1⟩
  haveI := ModuleCat.subsingleton_of_isZero
    (isZero_homology_of_isEmpty (X := ↥((∅ : Set X) ∩ V)) hk)
  have e₂ := congrArg (fun m ↦ m.hom c)
    (mvδ_natural k (ContinuousMap.id X) isOpen_empty hV hU hV h₁ h₂)
  have e₃ : (mvδ k isOpen_empty hV).hom c = 0 := Subsingleton.elim _ _
  rw [← e₁]
  exact e₂.trans ((congrArg (fun x ↦ (setMap k (ContinuousMap.id X)
    (h₁.inter_inter h₂)).hom x) e₃).trans (map_zero _))

/-- A boundary dies in `U`. -/
theorem setIncl_mvδ_left {k : ℕ} (hk : 1 ≤ k) (hU : IsOpen U) (hV : IsOpen V)
    (a : Homology (k + 1) ↥(U ∪ V)) :
    (setIncl k (Set.inter_subset_left : U ∩ V ⊆ U)).hom ((mvδ k hU hV).hom a) = 0 := by
  have h₁ : Set.MapsTo (ContinuousMap.id X) U U := mapsTo_id_of_subset subset_rfl
  have h₂ : Set.MapsTo (ContinuousMap.id X) V (Set.univ : Set X) :=
    mapsTo_id_of_subset (Set.subset_univ V)
  -- the boundary map for `U` and the whole space is zero
  have e₀ : ∀ c : Homology (k + 1) ↥(U ∪ (Set.univ : Set X)),
      (mvδ k hU isOpen_univ).hom c = 0 := by
    intro c
    have hi : IsIso (setIncl (k + 1)
        (Set.subset_union_right : (Set.univ : Set X) ⊆ U ∪ (Set.univ : Set X))) :=
      isIso_setMap_id_of_eq_univ _ rfl (k + 1)
    obtain ⟨b, hb⟩ := ((ConcreteCategory.isIso_iff_bijective (setIncl (k + 1)
      (Set.subset_union_right : (Set.univ : Set X) ⊆ U ∪ (Set.univ : Set X)))).1 hi).2 c
    rw [← hb]
    exact mvδ_setIncl_right hk hU isOpen_univ b
  have e₁ := congrArg (fun m ↦ m.hom a)
    (mvδ_natural k (ContinuousMap.id X) hU hV hU isOpen_univ h₁ h₂)
  have e₂ : (setMap k (ContinuousMap.id X) (h₁.inter_inter h₂)).hom ((mvδ k hU hV).hom a) = 0 :=
    e₁.symm.trans (e₀ _)
  have e₃ := setIncl_setIncl k (Set.inter_subset_inter_right U (Set.subset_univ V))
    (Set.inter_subset_left : U ∩ (Set.univ : Set X) ⊆ U) ((mvδ k hU hV).hom a)
  exact e₃.symm.trans ((congrArg (fun x ↦ (setIncl k
    (Set.inter_subset_left : U ∩ (Set.univ : Set X) ⊆ U)).hom x) e₂).trans (map_zero _))

/-- The boundary map `bd` of the whole space, in terms of `mvδ`. -/
theorem exists_mvδ_eq_bd (k : ℕ) (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ)
    (a : Homology (k + 1) X) : ∃ c : Homology (k + 1) ↥(U ∪ V),
      (homologyMap (k + 1) (valMap (U ∪ V))).hom c = a ∧
        (mvδ k hU hV).hom c = (bd k hU hV h).hom a := by
  obtain ⟨c, hc⟩ : ∃ c : Homology (k + 1) ↥(U ∪ V),
      (homologyMap (k + 1) (valMap (U ∪ V))).hom c = a :=
    ((ConcreteCategory.isIso_iff_bijective (homologyMap (k + 1) (valMap (U ∪ V)))).1
      (isIso_valMap (k + 1) h)).2 a
  refine ⟨c, hc, ?_⟩
  rw [← hc]
  exact (congrArg (fun m ↦ m.hom c) (valMap_bd k hU hV h)).symm

theorem bd_valMap_left {k : ℕ} (hk : 1 ≤ k) (hU : IsOpen U) (hV : IsOpen V)
    (h : U ∪ V = Set.univ) (b : Homology (k + 1) U) :
    (bd k hU hV h).hom ((homologyMap (k + 1) (valMap U)).hom b) = 0 := by
  rw [← setIncl_valMap_apply (k + 1) (Set.subset_union_left : U ⊆ U ∪ V) b]
  exact (congrArg (fun m ↦ m.hom ((setIncl (k + 1)
    (Set.subset_union_left : U ⊆ U ∪ V)).hom b)) (valMap_bd k hU hV h)).trans
      (mvδ_setIncl_left hk hU hV b)

end Boundary

/-! ## 2. Cutting a closed manifold -/

section Cut

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M] {k : ℕ}

/-- **A top class that comes from an open set `A ≠ M` is zero.** -/
theorem eq_zero_of_comes (hM : HasBalls E M) (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    {A : Set M} (hA : A ≠ Set.univ) {a : Homology (k + 1) M} (ha : Comes a A) : a = 0 := by
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem A).1 hA
  obtain ⟨p, V, h, hyV, -⟩ := hM y Set.univ isOpen_univ (Set.mem_univ y)
  refine eq_zero_of_loc_eq_zero hM hk hE h hyV ?_
  obtain ⟨b, hb⟩ := ha
  have hAy : A ⊆ ({y}ᶜ : Set M) := Set.subset_compl_singleton_iff.2 hy
  rw [← hb, ← setIncl_valMap_apply (k + 1) hAy b]
  exact bd_valMap_left hk isOpen_compl_singleton h.isOpen (compl_singleton_union hyV) _

/-- **Cut.**  If `M` is the union of two open sets that are both different from `M`, then the
boundary map `H_{k+1}(M) → H_k(A ∩ B)` is injective. -/
theorem eq_zero_of_bd_eq_zero (hM : HasBalls E M) (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (h : A ∪ B = Set.univ) (hA' : A ≠ Set.univ)
    (hB' : B ≠ Set.univ) {a : Homology (k + 1) M} (ha : (bd k hA hB h).hom a = 0) : a = 0 := by
  obtain ⟨c, hc, hδ⟩ := exists_mvδ_eq_bd k hA hB h a
  obtain ⟨u, v, huv⟩ := exists_of_mvδ_eq_zero k hA hB c (hδ.trans ha)
  have hu : (homologyMap (k + 1) (valMap A)).hom u = 0 := eq_zero_of_comes hM hk hE hA' ⟨u, rfl⟩
  have hv : (homologyMap (k + 1) (valMap B)).hom v = 0 := eq_zero_of_comes hM hk hE hB' ⟨v, rfl⟩
  rw [← hc, ← huv, map_add, setIncl_valMap_apply, setIncl_valMap_apply, hu, hv, add_zero]

theorem not_isZero_inter (hM : HasBalls E M) (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (h : A ∪ B = Set.univ) (hA' : A ≠ Set.univ)
    (hB' : B ≠ Set.univ) (h₀ : ¬ IsZero (Homology (k + 1) M)) :
    ¬ IsZero (Homology k ↥(A ∩ B)) := by
  intro hz
  haveI := ModuleCat.subsingleton_of_isZero hz
  exact h₀ (isZero_of_forall_eq_zero fun a ↦
    eq_zero_of_bd_eq_zero hM hk hE hA hB h hA' hB' (Subsingleton.elim _ _))

/-- **Exchange.** `M` is the union of the open sets `A` and `B`, both different from `M`; `N` is
the union of the open sets `A'` and `B'`, and `e : A ≃ₜ A'` takes `A ∩ B` to `A' ∩ B'`. -/
theorem not_isZero_of_exchange (hM : HasBalls E M) (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (h : A ∪ B = Set.univ) (hA' : A ≠ Set.univ)
    (hB' : B ≠ Set.univ) (h₀ : ¬ IsZero (Homology (k + 1) M)) {N : Type} [TopologicalSpace N]
    {A' B' : Set N} (hAo : IsOpen A') (hBo : IsOpen B') (h' : A' ∪ B' = Set.univ) (e : A ≃ₜ A')
    (he : ∀ x : A, (x : M) ∈ B ↔ (e x : N) ∈ B') (hz : IsZero (Homology k B')) :
    ¬ IsZero (Homology (k + 1) N) := by
  obtain ⟨a, ha⟩ := exists_ne_zero h₀
  obtain ⟨c, -, hδ⟩ := exists_mvδ_eq_bd k hA hB h a
  obtain ⟨w, hw⟩ : ∃ w : Homology k ↥(A ∩ B), w = (mvδ k hA hB).hom c := ⟨_, rfl⟩
  have hw₀ : w ≠ 0 := fun hw₀ ↦
    ha (eq_zero_of_bd_eq_zero hM hk hE hA hB h hA' hB' (hδ.symm.trans (hw.symm.trans hw₀)))
  have hwA : (setIncl k (Set.inter_subset_left : A ∩ B ⊆ A)).hom w = 0 := by
    rw [hw]
    exact setIncl_mvδ_left hk hA hB c
  -- the homeomorphism of the intersections
  have hs : ∀ x : ↥(A' ∩ B'), ((e.symm ⟨x.1, x.2.1⟩ : A) : M) ∈ B := fun x ↦ by
    rw [he, e.apply_symm_apply]
    exact x.2.2
  have hl : ∀ x : ↥(A ∩ B), ((e.symm (e ⟨x.1, x.2.1⟩) : A) : M) = x.1 := fun x ↦
    congrArg (fun y : A ↦ (y : M)) (e.symm_apply_apply ⟨x.1, x.2.1⟩)
  have hr : ∀ x : ↥(A' ∩ B'), ((e (e.symm ⟨x.1, x.2.1⟩) : A') : N) = x.1 := fun x ↦
    congrArg (fun y : A' ↦ (y : N)) (e.apply_symm_apply ⟨x.1, x.2.1⟩)
  let g : ↥(A ∩ B) ≃ₜ ↥(A' ∩ B') :=
    { toFun := fun x ↦ ⟨(e ⟨x.1, x.2.1⟩).1, (e ⟨x.1, x.2.1⟩).2, (he ⟨x.1, x.2.1⟩).1 x.2.2⟩
      invFun := fun x ↦ ⟨(e.symm ⟨x.1, x.2.1⟩).1, (e.symm ⟨x.1, x.2.1⟩).2, hs x⟩
      left_inv := fun x ↦ Subtype.ext (hl x)
      right_inv := fun x ↦ Subtype.ext (hr x)
      continuous_toFun := (continuous_subtypeVal.comp
        (e.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp
        (e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _ }
  let g' : C(↥(A ∩ B), ↥(A' ∩ B')) := ⟨g, g.continuous⟩
  obtain ⟨w', hw'⟩ : ∃ w' : Homology k ↥(A' ∩ B'), w' = (homologyMap k g').hom w := ⟨_, rfl⟩
  have hw'₀ : w' ≠ 0 := by
    intro h0
    have hi := ((ConcreteCategory.isIso_iff_bijective (homologyMap k g')).1
      (isIso_homologyMap_of_homeomorph k g)).1
    exact hw₀ (hi ((hw'.symm.trans h0).trans (map_zero (homologyMap k g').hom).symm))
  have h₁ : (setIncl k (Set.inter_subset_left : A' ∩ B' ⊆ A')).hom w' = 0 := by
    have e₀ : (restrictMap (ContinuousMap.id N)
        (mapsTo_id_of_subset (Set.inter_subset_left : A' ∩ B' ⊆ A'))).comp g'
        = (⟨e, e.continuous⟩ : C(A, A')).comp (restrictMap (ContinuousMap.id M)
          (mapsTo_id_of_subset (Set.inter_subset_left : A ∩ B ⊆ A))) :=
      ContinuousMap.ext fun _ ↦ rfl
    have e₁ : homologyMap k g' ≫ setIncl k (Set.inter_subset_left : A' ∩ B' ⊆ A')
        = setIncl k (Set.inter_subset_left : A ∩ B ⊆ A)
          ≫ homologyMap k (⟨e, e.continuous⟩ : C(A, A')) :=
      (homologyMap_comp k g' _).symm.trans
        ((congrArg (homologyMap k) e₀).trans (homologyMap_comp k _ _))
    have e₂ := congrArg (fun m ↦ m.hom w) e₁
    rw [hw']
    exact e₂.trans ((congrArg (fun x ↦ (homologyMap k
      (⟨e, e.continuous⟩ : C(A, A'))).hom x) hwA).trans (map_zero _))
  haveI := ModuleCat.subsingleton_of_isZero hz
  obtain ⟨a', ha'⟩ := exists_mvδ_eq k hAo hBo w' h₁ (Subsingleton.elim _ _)
  intro hN
  haveI := ModuleCat.subsingleton_of_isZero (isZero_homology_of_eq_univ hN h')
  refine hw'₀ ?_
  rw [← ha', Subsingleton.elim a' 0, map_zero]

end Cut

/-! ## 3. Products with a convex set -/

section Products

variable {F : Type} [TopologicalSpace F]

/-- The product of `F` with a convex set has no homology where `F` has none. -/
theorem isZero_prod_convex {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {C : Set E'}
    (hC : Convex ℝ C) (hne : C.Nonempty) {i : ℕ} (hF : IsZero (Homology i F)) :
    IsZero (Homology i ({p : F × E' | p.2 ∈ C} : Set (F × E'))) := by
  obtain ⟨c, hc⟩ := hne
  let r : C(({p : F × E' | p.2 ∈ C} : Set (F × E')), F) :=
    ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtypeVal⟩
  let s : C(F, ({p : F × E' | p.2 ∈ C} : Set (F × E'))) :=
    ⟨fun x ↦ ⟨(x, c), hc⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hmem : ∀ q : unitInterval × ({p : F × E' | p.2 ∈ C} : Set (F × E')),
      c + (q.1 : ℝ) • (q.2.1.2 - c) ∈ C := fun q ↦ hC.add_smul_sub_mem hc q.2.2 q.1.2
  refine isZero_of_factor r s ⟨
    { toFun := fun q ↦ ⟨(q.2.1.1, c + (q.1 : ℝ) • (q.2.1.2 - c)), hmem q⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      map_zero_left := fun p ↦ Subtype.ext (Prod.ext rfl ?_)
      map_one_left := fun p ↦ Subtype.ext (Prod.ext rfl ?_) }⟩ hF
  · change c + ((0 : unitInterval) : ℝ) • (p.1.2 - c) = c
    rw [Set.Icc.coe_zero, zero_smul, add_zero]
  · change c + ((1 : unitInterval) : ℝ) • (p.1.2 - c) = p.1.2
    rw [Set.Icc.coe_one, one_smul, add_sub_cancel]

theorem norm_smul_inv_self {z : ℂ} (hz : z ≠ 0) : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

/-- `F × (ℂ - 0)` has no homology where the product of `F` with the circle has none. -/
theorem isZero_punctured_plane {i : ℕ}
    (hF : IsZero (Homology i (F × Metric.sphere (0 : ℂ) 1))) :
    IsZero (Homology i ({p : F × ℂ | p.2 ≠ 0} : Set (F × ℂ))) := by
  have hcont : Continuous fun p : ({p : F × ℂ | p.2 ≠ 0} : Set (F × ℂ)) ↦ p.1.2 :=
    continuous_snd.comp continuous_subtypeVal
  have hinv : Continuous fun p : ({p : F × ℂ | p.2 ≠ 0} : Set (F × ℂ)) ↦ ‖p.1.2‖⁻¹ :=
    hcont.norm.inv₀ fun p ↦ norm_ne_zero_iff.2 p.2
  let r : C(({p : F × ℂ | p.2 ≠ 0} : Set (F × ℂ)), F × Metric.sphere (0 : ℂ) 1) :=
    ⟨fun p ↦ (p.1.1, ⟨(‖p.1.2‖⁻¹ : ℝ) • p.1.2,
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_self p.2)⟩),
      (continuous_fst.comp continuous_subtypeVal).prodMk ((hinv.smul hcont).subtype_mk _)⟩
  have hne : ∀ u : Metric.sphere (0 : ℂ) 1, (u : ℂ) ≠ 0 := fun u hu ↦ by
    have h := mem_sphere_zero_iff_norm.1 u.2
    rw [hu, norm_zero] at h
    exact zero_ne_one h
  let s : C(F × Metric.sphere (0 : ℂ) 1, ({p : F × ℂ | p.2 ≠ 0} : Set (F × ℂ))) :=
    ⟨fun x ↦ ⟨(x.1, (x.2 : ℂ)), hne x.2⟩,
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩
  have hmem : ∀ q : unitInterval × ({p : F × ℂ | p.2 ≠ 0} : Set (F × ℂ)),
      ((1 - (q.1 : ℝ)) * ‖q.2.1.2‖⁻¹ + (q.1 : ℝ)) • q.2.1.2 ≠ 0 := by
    intro q
    refine smul_ne_zero (ne_of_gt ?_) q.2.2
    have h₁ : 0 < ‖q.2.1.2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 q.2.2)
    rcases q.1.2.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, add_zero]
      exact h₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 q.1.2.2) h₁.le) h
  refine isZero_of_factor r s ⟨
    { toFun := fun q ↦ ⟨(q.2.1.1, ((1 - (q.1 : ℝ)) * ‖q.2.1.2‖⁻¹ + (q.1 : ℝ)) • q.2.1.2), hmem q⟩
      continuous_toFun := by
        have h₁ : Continuous fun q : unitInterval × ({p : F × ℂ | p.2 ≠ 0} : Set (F × ℂ)) ↦
            (q.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
        exact ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
          ((((continuous_const.sub h₁).mul (hinv.comp continuous_snd)).add h₁).smul
            (hcont.comp continuous_snd))).subtype_mk _
      map_zero_left := fun p ↦ Subtype.ext (Prod.ext rfl ?_)
      map_one_left := fun p ↦ Subtype.ext (Prod.ext rfl ?_) }⟩ hF
  · change ((1 - ((0 : unitInterval) : ℝ)) * ‖p.1.2‖⁻¹ + ((0 : unitInterval) : ℝ)) • p.1.2
      = (‖p.1.2‖⁻¹ : ℝ) • p.1.2
    rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
  · change ((1 - ((1 : unitInterval) : ℝ)) * ‖p.1.2‖⁻¹ + ((1 : unitInterval) : ℝ)) • p.1.2
      = p.1.2
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_smul]

/-- The product of two spaces with balls has balls. -/
theorem HasBalls.prod {E₁ E₂ M₁ M₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace M₁] [TopologicalSpace M₂]
    (h₁ : HasBalls E₁ M₁) (h₂ : HasBalls E₂ M₂) : HasBalls (E₁ × E₂) (M₁ × M₂) := by
  rintro ⟨y₁, y₂⟩ O hO hy
  obtain ⟨O₁, O₂, hO₁, hO₂, hy₁, hy₂, hsub⟩ := isOpen_prod_iff.1 hO y₁ y₂ hy
  obtain ⟨p₁, V₁, b₁, hV₁, s₁⟩ := h₁ y₁ O₁ hO₁ hy₁
  obtain ⟨p₂, V₂, b₂, hV₂, s₂⟩ := h₂ y₂ O₂ hO₂ hy₂
  refine ⟨p₁.prodMap p₂, V₁ ×ˢ V₂, ⟨b₁.isOpen.prod b₂.isOpen, ?_, ?_⟩, ⟨hV₁, hV₂⟩,
    (Set.prod_mono s₁ s₂).trans hsub⟩
  · exact (b₁.emb.prodMap b₂.emb).comp (Homeomorph.Set.prod V₁ V₂).isOpenEmbedding
  · have e : (p₁.prodMap p₂) '' (V₁ ×ˢ V₂) = (p₁ '' V₁) ×ˢ (p₂ '' V₂) :=
      Set.prodMap_image_prod p₁ p₂ V₁ V₂
    rw [e]
    exact b₁.convex.prod b₂.convex

end Products

/-! ## 4. Open pieces that are products -/

section Pieces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M] {k : ℕ} {F : Type}
  [TopologicalSpace F] [CompactSpace F]

/-- Cut `M` along `F × 0`. -/
theorem not_isZero_punctured [Nonempty F] {E' : Type} [NormedAddCommGroup E'] [NoncompactSpace E']
    (hM : HasBalls E M) (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    (h₀ : ¬ IsZero (Homology (k + 1) M)) (φ : C(F × E', M)) (hφ : IsOpenEmbedding φ) :
    ¬ IsZero (Homology k ({p : F × E' | p.2 ≠ 0} : Set (F × E'))) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Set M, Z = φ '' ((Set.univ : Set F) ×ˢ ({0} : Set E')) := ⟨_, rfl⟩
  have hZc : IsClosed Z := by
    rw [hZ]
    exact ((isCompact_univ.prod isCompact_singleton).image φ.continuous).isClosed
  have hmem : ∀ p : F × E', φ p ∈ Z ↔ p.2 = 0 := by
    intro p
    rw [hZ]
    constructor
    · rintro ⟨p', hp', e⟩
      rw [← hφ.injective e]
      exact hp'.2
    · exact fun hp ↦ ⟨p, ⟨Set.mem_univ _, hp⟩, rfl⟩
  have hcov : Zᶜ ∪ Set.range φ = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ Z
    · right
      rw [hZ] at hx
      obtain ⟨p, -, hp⟩ := hx
      exact ⟨p, hp⟩
    · exact Or.inl hx
  have hZ' : Zᶜ ≠ Set.univ := by
    obtain ⟨x⟩ := ‹Nonempty F›
    exact fun h ↦ (Set.ext_iff.1 h (φ (x, 0))).2 (Set.mem_univ _) ((hmem (x, 0)).2 rfl)
  have hr : Set.range φ ≠ Set.univ := by
    intro h
    have h₁ : IsCompact (φ ⁻¹' (Set.univ : Set M)) :=
      hφ.isEmbedding.isInducing.isCompact_preimage' isCompact_univ h.symm.subset
    rw [Set.preimage_univ] at h₁
    have h₂ := h₁.image (continuous_snd : Continuous (Prod.snd : F × E' → E'))
    rw [Set.image_univ, Set.range_eq_univ.2 Prod.snd_surjective] at h₂
    exact noncompact_univ E' h₂
  have h₁ := not_isZero_inter hM hk hE hZc.isOpen_compl hφ.isOpen_range hcov hZ' hr h₀
  intro hz
  have hmaps : Set.MapsTo φ ({p : F × E' | p.2 ≠ 0} : Set (F × E')) (Zᶜ ∩ Set.range φ) :=
    fun p hp ↦ ⟨fun h ↦ hp ((hmem p).1 h), ⟨p, rfl⟩⟩
  have hsurj : Set.SurjOn φ ({p : F × E' | p.2 ≠ 0} : Set (F × E')) (Zᶜ ∩ Set.range φ) := by
    rintro _ ⟨hx, ⟨p, rfl⟩⟩
    exact ⟨p, fun h ↦ hx ((hmem p).2 h), rfl⟩
  have hi := isIso_setMap_of_isEmbedding hmaps (hφ.isEmbedding.comp IsEmbedding.subtypeVal) hsurj k
  exact h₁ (hz.of_iso (asIso (setMap k φ hmaps)).symm)

/-- **An open piece `F × ℝ`** of a closed manifold of dimension `k + 1`. -/
theorem not_isZero_of_line [Nonempty F] (hM : HasBalls E M) (hk : 2 ≤ k)
    (hE : Module.finrank ℝ E = k + 1) (h₀ : ¬ IsZero (Homology (k + 1) M)) (φ : C(F × ℝ, M))
    (hφ : IsOpenEmbedding φ) : ¬ IsZero (Homology k F) := by
  intro hF
  refine not_isZero_punctured hM (by omega) hE h₀ φ hφ ?_
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have h₁ : IsZero (Homology (i + 1) ({p : F × ℝ | p.2 ∈ Set.Iio (0 : ℝ)} : Set (F × ℝ))) :=
    isZero_prod_convex (convex_Iio 0) ⟨-1, neg_one_lt_zero⟩ hF
  have h₂ : IsZero (Homology (i + 1) ({p : F × ℝ | p.2 ∈ Set.Ioi (0 : ℝ)} : Set (F × ℝ))) :=
    isZero_prod_convex (convex_Ioi 0) ⟨1, one_pos⟩ hF
  haveI : IsEmpty ↥((Prod.snd ⁻¹' Set.Iio (0 : ℝ) : Set (F × ℝ))
      ∩ (Prod.snd ⁻¹' Set.Ioi (0 : ℝ) : Set (F × ℝ))) := ⟨fun x ↦ by
    have h : x.1.2 < 0 := x.2.1
    have h' : 0 < x.1.2 := x.2.2
    exact lt_asymm h h'⟩
  refine isZero_homology_congr ?_ (isZero_homology_union i (isOpen_Iio.preimage continuous_snd)
    (isOpen_Ioi.preimage continuous_snd) h₁ h₂ (isZero_homology_of_isEmpty (by omega)))
  ext p
  exact (lt_or_lt_iff_ne : p.2 < 0 ∨ 0 < p.2 ↔ p.2 ≠ 0)

/-- **An open piece `F × ℂ`** of a closed manifold of dimension `k + 2`, for a closed connected
manifold `F` of dimension `k`. -/
theorem not_isZero_of_plane [T2Space F] [ConnectedSpace F] {E₀ : Type} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] (hF : HasBalls E₀ F) (hk : 2 ≤ k)
    (hE₀ : Module.finrank ℝ E₀ = k) (hM : HasBalls E M) (hE : Module.finrank ℝ E = k + 2)
    (h₀ : ¬ IsZero (Homology (k + 2) M)) (φ : C(F × ℂ, M)) (hφ : IsOpenEmbedding φ) :
    ¬ IsZero (Homology k F) := by
  haveI : NoncompactSpace ℂ := NormedSpace.noncompactSpace ℝ ℂ
  have h₁ := not_isZero_punctured (k := k + 1) hM (by omega) hE h₀ φ hφ
  have h₂ : ¬ IsZero (Homology (k + 1) (F × Metric.sphere (0 : ℂ) 1)) := fun hz ↦
    h₁ (isZero_punctured_plane hz)
  -- the circle is a closed manifold of dimension one
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  haveI : ConnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [Complex.rank_real_complex]
      exact Nat.one_lt_ofNat) 0 zero_le_one)
  have hS : HasBalls (EuclideanSpace ℝ (Fin 1)) (Metric.sphere (0 : ℂ) 1) :=
    hasBalls_of_chartedSpace (EuclideanSpace ℝ (Fin 1)) (Metric.sphere (0 : ℂ) 1)
  -- a line in the circle
  let L : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) := ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)).symm
  let v : Metric.sphere (0 : ℂ) 1 := ⟨1, mem_sphere_zero_iff_norm.2 norm_one⟩
  have harc : IsOpenEmbedding ((stereographic' 1 v).symm ∘ L) :=
    ((stereographic' 1 v).symm.isOpenEmbedding (by
      rw [OpenPartialHomeomorph.symm_source, stereographic'_target])).comp L.isOpenEmbedding
  have hψ : IsOpenEmbedding (Prod.map (Homeomorph.refl F) ((stereographic' 1 v).symm ∘ L)) :=
    (Homeomorph.refl F).isOpenEmbedding.prodMap harc
  exact not_isZero_of_line (hF.prod hS) hk (by
    rw [Module.finrank_prod, hE₀, finrank_euclideanSpace_fin]) h₂ ⟨_, hψ.continuous⟩ hψ

end Pieces

end

end AsphericalHopfQuestion.ManifoldDegree
