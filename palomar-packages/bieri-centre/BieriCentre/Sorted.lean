/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Compat
public import BieriCentre.Cliques
public import BieriCentre.ListComplex

/-!
# Chains of cliques as chains of sorted lists

Every vertex `v` has a type `ty v` in a linear order, and joined vertices have different types. So
every clique can be written in one way as a list with increasing types. The map `wm` sends a list
to the product of its members in the exterior algebra. It commutes with the boundaries, it maps the
chains of sorted cliques onto the chains of cliques, and it is injective there. So a statement about
cycles and boundaries in the exterior algebra is one about lists:

* `exists_sorted_bd`: if `AcycAt r A q` holds, every cycle of sorted cliques with `q` members in `A`
  is the boundary of a chain of sorted cliques with `q + 1` members in `A`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre.Cliques

open Finsupp

variable {V ι : Type*} [LinearOrder ι]

/-- A list as a product in the exterior algebra. -/
noncomputable def wm : (List V →₀ ℤ) →ₗ[ℤ] Ext V := Finsupp.linearCombination ℤ wedge

lemma wm_single (l : List V) (n : ℤ) : wm (single l n) = n • wedge l := by
  rw [wm, Finsupp.linearCombination_single]

lemma wm_push (v : V) (z : List V →₀ ℤ) : wm (ListComplex.push v z) = vx v * wm z := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero, mul_zero]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | single l n => rw [ListComplex.push_single, wm_single, wm_single, wedge_cons, mul_smul_comm]

lemma wm_bdList (l : List V) : wm (ListComplex.bdList l) = bd (wedge l) := by
  induction l with
  | nil => rw [ListComplex.bdList, map_zero, wedge_nil, bd_one]
  | cons a l ih =>
    rw [ListComplex.bdList, map_sub, wm_push, ih, wm_single, one_smul, wedge_cons, bd_vx_mul]

/-- The map commutes with the boundaries. -/
lemma wm_bd (z : List V →₀ ℤ) : wm (ListComplex.bd z) = bd (wm z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l n => rw [ListComplex.bd_single, map_zsmul, wm_bdList, wm_single, map_zsmul]

/-! ## Coefficients -/

/-- The coefficient of a list. -/
noncomputable def coef : List V → (Ext V →ₗ[ℤ] ℤ)
  | [] => (ExteriorAlgebra.algebraMapInv : Ext V →ₐ[ℤ] ℤ).toLinearMap
  | v :: l => (coef l).comp (con (Finsupp.lapply v))

lemma lapply_single (v a : V) [Decidable (a = v)] :
    (Finsupp.lapply v : (V →₀ ℤ) →ₗ[ℤ] ℤ) (single a 1) = if a = v then 1 else 0 := by
  classical
  rw [Finsupp.lapply_apply, single_apply_ite]

/-- Contraction with a coordinate only takes out this vertex. -/
lemma con_wedge (v : V) (l : List V) : con (Finsupp.lapply v) (wedge l) ∈
    Submodule.span ℤ {x : Ext V | ∃ l' : List V, (∀ w ∈ l, w ≠ v → w ∈ l') ∧ wedge l' = x} := by
  classical
  induction l with
  | nil => rw [wedge_nil, con_one]; exact Submodule.zero_mem _
  | cons a l ih =>
    rw [wedge_cons, con_vx_mul, lapply_single]
    refine Submodule.sub_mem _ ?_ ?_
    · by_cases h : a = v
      · rw [ite_eq_left h, one_smul]
        refine Submodule.subset_span ⟨l, fun w hw hwv => ?_, rfl⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact absurd h hwv
        · exact hw
      · rw [ite_eq_right h, zero_smul]
        exact Submodule.zero_mem _
    · refine Submodule.span_induction (p := fun x _ => vx a * x ∈ Submodule.span ℤ
        {x : Ext V | ∃ l' : List V, (∀ w ∈ a :: l, w ≠ v → w ∈ l') ∧ wedge l' = x})
        ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨l', h1, rfl⟩
        refine Submodule.subset_span ⟨a :: l', fun w hw hwv => ?_, wedge_cons a l'⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h1 w hw hwv)
      · rw [mul_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [mul_add]
        exact Submodule.add_mem _ hx hy
      · intro n x _ hx
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ n hx

lemma con_wedge_of_notMem {v : V} {l : List V} (hv : v ∉ l) :
    con (Finsupp.lapply v) (wedge l) = 0 := by
  classical
  induction l with
  | nil => rw [wedge_nil, con_one]
  | cons a l ih =>
    have h1 : a ≠ v := fun h => hv (h ▸ List.mem_cons_self)
    rw [wedge_cons, con_vx_mul, lapply_single, ite_eq_right h1, zero_smul,
      ih fun h => hv (List.mem_cons_of_mem _ h), mul_zero, sub_zero]

/-- The coefficient at `l` is zero for a list that is not contained in `l`. -/
lemma coef_eq_zero (l : List V) : ∀ {l' : List V} {w : V}, w ∈ l' → w ∉ l →
    coef l (wedge l') = 0 := by
  induction l with
  | nil =>
    intro l' w hw _
    cases l' with
    | nil => exact absurd hw List.not_mem_nil
    | cons a l' =>
      change (ExteriorAlgebra.algebraMapInv : Ext V →ₐ[ℤ] ℤ) (wedge (a :: l')) = 0
      rw [wedge_cons, map_mul, vx, ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply,
        LinearMap.zero_apply, zero_mul]
  | cons v l ih =>
    intro l' w hw hwl
    have hwv : w ≠ v := fun h => hwl (h ▸ List.mem_cons_self)
    have hwl' : w ∉ l := fun h => hwl (List.mem_cons_of_mem _ h)
    change coef l (con (Finsupp.lapply v) (wedge l')) = 0
    refine Submodule.span_induction (p := fun x _ => coef l x = 0) ?_ ?_ ?_ ?_ (con_wedge v l')
    · rintro _ ⟨l'', h1, rfl⟩
      exact ih (h1 w hw hwv) hwl'
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro n x _ hx
      rw [map_smul, hx, smul_zero]

lemma coef_self (l : List V) (hl : l.Nodup) : coef l (wedge l) = 1 := by
  classical
  induction l with
  | nil =>
    change (ExteriorAlgebra.algebraMapInv : Ext V →ₐ[ℤ] ℤ) (wedge []) = 1
    rw [wedge_nil, map_one]
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    change coef l (con (Finsupp.lapply v) (wedge (v :: l))) = 1
    rw [wedge_cons, con_vx_mul, lapply_single, ite_eq_left rfl, one_smul, con_wedge_of_notMem h1,
      mul_zero, sub_zero, ih h2]

/-- On chains of lists that are not contained in each other the map `wm` is injective. -/
lemma eq_zero_of_wm {z : List V →₀ ℤ} (h1 : ∀ l ∈ z.support, l.Nodup)
    (h2 : ∀ l ∈ z.support, ∀ l' ∈ z.support, l' ≠ l → ∃ w ∈ l', w ∉ l) (h0 : wm z = 0) :
    z = 0 := by
  classical
  refine Finsupp.ext fun l => ?_
  by_contra hl
  have hl' : l ∈ z.support := Finsupp.mem_support_iff.2 hl
  have h3 : coef l (wm z) = z l := by
    rw [wm, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      Finset.sum_eq_single_of_mem l hl' fun l' hl' hne => ?_]
    · rw [map_smul, coef_self l (h1 l hl'), smul_eq_mul, mul_one]
    · obtain ⟨w, hw, hwl⟩ := h2 l ‹_› l' hl' hne
      rw [map_smul, coef_eq_zero l hw hwl, smul_zero]
  rw [h0, map_zero] at h3
  exact hl h3.symm

/-! ## Sorted cliques -/

variable {r : V → V → Prop} {ty : V → ι} {A : Set V} {q : ℕ}

/-- Cliques in `A`, written with increasing types. -/
def SortedClique (r : V → V → Prop) (ty : V → ι) (A : Set V) (l : List V) : Prop :=
  (∀ v ∈ l, v ∈ A) ∧ l.Pairwise r ∧ l.Pairwise fun v w => ty v < ty w

lemma sorted_nodup {l : List V} (h : l.Pairwise fun v w => ty v < ty w) : l.Nodup := by
  refine List.Pairwise.imp ?_ h
  intro v w hvw hEq
  have h1 : ty v < ty w := hvw
  rw [hEq] at h1
  exact lt_irrefl _ h1

/-- Lists with increasing types are determined by their members. -/
lemma sorted_ext : ∀ (l l' : List V), l.Pairwise (fun v w => ty v < ty w) →
    l'.Pairwise (fun v w => ty v < ty w) → (∀ w, w ∈ l ↔ w ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l', _, _, h => absurd ((h a).2 List.mem_cons_self) List.not_mem_nil
  | a :: l, [], _, _, h => absurd ((h a).1 List.mem_cons_self) List.not_mem_nil
  | a :: l, a' :: l', h1, h2, h => by
    obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h1
    obtain ⟨h5, h6⟩ := List.pairwise_cons.1 h2
    have haa : a = a' := by
      rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with h7 | h7
      · exact h7
      rcases List.mem_cons.1 ((h a').2 List.mem_cons_self) with h8 | h8
      · exact h8.symm
      exact absurd (h3 a' h8) (lt_asymm (h5 a h7))
    subst haa
    rw [sorted_ext l l' h4 h6 fun w => ?_]
    constructor
    · intro hw
      rcases List.mem_cons.1 ((h w).1 (List.mem_cons_of_mem _ hw)) with h7 | h7
      · exact absurd (h3 w hw) (h7 ▸ lt_irrefl _)
      · exact h7
    · intro hw
      rcases List.mem_cons.1 ((h w).2 (List.mem_cons_of_mem _ hw)) with h7 | h7
      · exact absurd (h5 w hw) (h7 ▸ lt_irrefl _)
      · exact h7

lemma sorted_not_subset {l l' : List V} (h1 : l.Pairwise fun v w => ty v < ty w)
    (h2 : l'.Pairwise fun v w => ty v < ty w) (h3 : l.length = l'.length) (hne : l' ≠ l) :
    ∃ w ∈ l', w ∉ l := by
  classical
  by_contra h
  have h4 : ∀ w ∈ l', w ∈ l := fun w hw => by
    by_contra h5
    exact h ⟨w, hw, h5⟩
  have h5 : l'.toFinset = l.toFinset := by
    refine Finset.eq_of_subset_of_card_le
      (fun w hw => List.mem_toFinset.2 (h4 w (List.mem_toFinset.1 hw))) ?_
    rw [List.toFinset_card_of_nodup (sorted_nodup h1), List.toFinset_card_of_nodup
      (sorted_nodup h2), h3]
  exact hne (sorted_ext l' l h2 h1 fun w => by
    rw [← List.mem_toFinset, h5, List.mem_toFinset])

/-- Every clique can be sorted. -/
lemma exists_sort (hs : ∀ u v, r u v → r v u) (hty : ∀ u v, r u v → ty u ≠ ty v) (m : ℕ) :
    ∀ l : List V, l.length = m → (∀ v ∈ l, v ∈ A) → l.Pairwise r →
      ∃ (n : ℤ) (l' : List V), l'.length = m ∧ SortedClique r ty A l' ∧ (∀ v ∈ l', v ∈ l) ∧
        wedge l = n • wedge l' := by
  induction m with
  | zero =>
    intro l hl _ _
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact ⟨1, [], rfl, ⟨by simp, List.Pairwise.nil, List.Pairwise.nil⟩, by simp, by
      rw [one_smul]⟩
  | succ m ih =>
    intro l hl hA hr
    have hne : l ≠ [] := by
      rintro rfl
      simp at hl
    classical
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image l.toFinset ty
      (List.toFinset_nonempty_iff l |>.2 hne)
    have hv' := List.mem_toFinset.1 hv
    obtain ⟨n, l₁, h1, h2, h3, h4⟩ := wedge_split hs v l hr hv'
    obtain ⟨n', l₂, h5, ⟨h6, h7, h8⟩, h9, h10⟩ := ih l₁ (by omega) (fun u hu => hA u (h3 u hu).1) h2
    refine ⟨n * n', v :: l₂, by rw [List.length_cons, h5], ⟨fun u hu => ?_,
      List.pairwise_cons.2 ⟨fun u hu => (h3 u (h9 u hu)).2, h7⟩,
      List.pairwise_cons.2 ⟨fun u hu => ?_, h8⟩⟩, fun u hu => ?_, ?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact hA _ hv'
      · exact h6 u hu
    · obtain ⟨h11, h12⟩ := h3 u (h9 u hu)
      exact lt_of_le_of_ne (hmin u (List.mem_toFinset.2 h11)) (hty _ _ h12)
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact hv'
      · exact (h3 u (h9 u hu)).1
    · rw [h4, h10, wedge_cons, mul_smul_comm, smul_smul]

/-- Chains of sorted cliques with `q` members. -/
def SortedChain (r : V → V → Prop) (ty : V → ι) (A : Set V) (q : ℕ) (z : List V →₀ ℤ) : Prop :=
  ∀ l ∈ z.support, SortedClique r ty A l ∧ l.length = q

lemma wm_mem {z : List V →₀ ℤ} (hz : SortedChain r ty A q z) : wm z ∈ chains r A q := by
  rw [wm, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_
  obtain ⟨⟨h1, h2, _⟩, h3⟩ := hz l hl
  exact wedge_mem h3 h1 h2

/-- Every chain of cliques comes from a chain of sorted ones. -/
lemma exists_wm (hs : ∀ u v, r u v → r v u) (hty : ∀ u v, r u v → ty u ≠ ty v) {x : Ext V}
    (hx : x ∈ chains r A q) : ∃ z, SortedChain r ty A q z ∧ wm z = x := by
  classical
  refine chains_induction (p := fun x => ∃ z, SortedChain r ty A q z ∧ wm z = x) ?_ ?_ ?_ ?_ hx
  · intro l h1 h2 h3
    obtain ⟨n, l', h4, h5, _, h6⟩ := exists_sort hs hty q l h1 h2 h3
    refine ⟨single l' n, fun l'' hl'' => ?_, by rw [wm_single, h6]⟩
    have h7 := Finsupp.support_single_subset hl''
    rw [Finset.mem_singleton.1 h7]
    exact ⟨h5, h4⟩
  · exact ⟨0, fun l hl => by simp at hl, map_zero _⟩
  · rintro x y ⟨z, h1, rfl⟩ ⟨z', h1', rfl⟩
    refine ⟨z + z', fun l hl => ?_, map_add _ _ _⟩
    exact (Finset.mem_union.1 (Finsupp.support_add hl)).elim (h1 l) (h1' l)
  · rintro n x ⟨z, h1, rfl⟩
    exact ⟨n • z, fun l hl => h1 l (Finsupp.support_smul hl), map_smul _ _ _⟩

/-- The boundary of a chain of sorted cliques is one. -/
lemma bd_sorted {z : List V →₀ ℤ} (hz : SortedChain r ty A (q + 1) z) :
    SortedChain r ty A q (ListComplex.bd z) := by
  refine ListComplex.mem_chains.1 (ListComplex.bd_mem_chains (Good := SortedClique r ty A)
    (fun l l' h hl => ⟨fun v hv => hl.1 v (h.subset hv), hl.2.1.sublist h, hl.2.2.sublist h⟩) ?_)
  exact ListComplex.mem_chains.2 hz

/-- **Cycles and boundaries of sorted cliques.** -/
theorem exists_sorted_bd (hs : ∀ u v, r u v → r v u) (hty : ∀ u v, r u v → ty u ≠ ty v)
    (h : AcycAt r A q) {z : List V →₀ ℤ} (hz : SortedChain r ty A q z)
    (h0 : ListComplex.bd z = 0) :
    ∃ c, SortedChain r ty A (q + 1) c ∧ ListComplex.bd c = z := by
  obtain ⟨x, hx, h1⟩ := h (wm z) (wm_mem hz) (by rw [← wm_bd, h0, map_zero])
  obtain ⟨c, hc, rfl⟩ := exists_wm hs hty hx
  refine ⟨c, hc, sub_eq_zero.1 ?_⟩
  have h2 : ∀ l ∈ (ListComplex.bd c - z).support, SortedClique r ty A l ∧ l.length = q := by
    classical
    intro l hl
    exact (Finset.mem_union.1 (Finsupp.support_sub hl)).elim (bd_sorted hc l) (hz l)
  refine eq_zero_of_wm (fun l hl => sorted_nodup (h2 l hl).1.2.2) (fun l hl l' hl' hne => ?_) ?_
  · exact sorted_not_subset (h2 l hl).1.2.2 (h2 l' hl').1.2.2
      ((h2 l hl).2.trans (h2 l' hl').2.symm) hne
  · rw [map_sub, wm_bd, h1, sub_self]

end BieriCentre.Cliques
