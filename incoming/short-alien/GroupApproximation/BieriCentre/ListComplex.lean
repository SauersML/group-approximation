/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic

/-!
# The complex of good lists

Let `Ω` be a set, and call some finite lists of elements of `Ω` *good*, such that every part of a
good list is good. The good lists with `k` members span the group of `k`-chains, with the usual
boundary. The empty list spans the group of `0`-chains, so this is an augmented complex.

* `exists_bd_eq_of_cone`: if for any finitely many good lists there is one element `v` that can be
  put before all of them, then the complex is exact.

Two cases are used. For increasing lists in a directed poset without a largest element the element
`v` lies above everything. For columns of a matrix group it is a column with a fresh index.
-/

set_option autoImplicit false

namespace BieriCentre.ListComplex

open Finsupp

variable {Ω Ω' : Type*}

/-- Put `a` before every list of a chain. -/
noncomputable def push (a : Ω) : (List Ω →₀ ℤ) →ₗ[ℤ] (List Ω →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (List.cons a)

@[simp] lemma push_single (a : Ω) (l : List Ω) (n : ℤ) :
    push a (single l n) = single (a :: l) n := by
  simp [push]

/-- The boundary of one list: the alternating sum of the lists with one member left out. -/
noncomputable def bdList : List Ω → (List Ω →₀ ℤ)
  | [] => 0
  | a :: l => single l 1 - push a (bdList l)

/-- The boundary of a chain. -/
noncomputable def bd : (List Ω →₀ ℤ) →ₗ[ℤ] (List Ω →₀ ℤ) :=
  Finsupp.linearCombination ℤ bdList

@[simp] lemma bd_single (l : List Ω) (n : ℤ) : bd (single l n) = n • bdList l := by
  simp [bd]

/-- The boundary of a cone. -/
lemma bd_push (a : Ω) (z : List Ω →₀ ℤ) : bd (push a z) = z - push a (bd z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]; abel
  | single l n =>
    have h : n • (single l (1 : ℤ)) = single l n := by simp
    rw [push_single, bd_single, bd_single, bdList, smul_sub, h, map_zsmul]

lemma bd_bdList (l : List Ω) : bd (bdList l) = 0 := by
  induction l with
  | nil => simp [bdList]
  | cons a l ih =>
    rw [bdList, map_sub, bd_push, ih, bd_single]
    simp

/-- The boundary of a boundary is zero. -/
lemma bd_bd (z : List Ω →₀ ℤ) : bd (bd z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single l n => rw [bd_single, map_zsmul, bd_bdList, smul_zero]

/-- A map of the vertices acts on chains. -/
noncomputable def mapCh (f : Ω → Ω') : (List Ω →₀ ℤ) →ₗ[ℤ] (List Ω' →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (List.map f)

@[simp] lemma mapCh_single (f : Ω → Ω') (l : List Ω) (n : ℤ) :
    mapCh f (single l n) = single (l.map f) n := by
  simp [mapCh]

lemma mapCh_push (f : Ω → Ω') (a : Ω) (z : List Ω →₀ ℤ) :
    mapCh f (push a z) = push (f a) (mapCh f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l n => simp

lemma mapCh_bdList (f : Ω → Ω') (l : List Ω) : mapCh f (bdList l) = bdList (l.map f) := by
  induction l with
  | nil => simp [bdList]
  | cons a l ih => rw [bdList, map_sub, mapCh_push, ih, mapCh_single, List.map_cons, bdList]

/-- The boundary commutes with maps of the vertices. -/
lemma mapCh_bd (f : Ω → Ω') (z : List Ω →₀ ℤ) : mapCh f (bd z) = bd (mapCh f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l n => rw [bd_single, map_zsmul, mapCh_bdList, mapCh_single, bd_single]

/-- The chains made of good lists with `k` members. -/
def chains (Good : List Ω → Prop) (k : ℕ) : Submodule ℤ (List Ω →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {l | Good l ∧ l.length = k}

lemma mem_chains {Good : List Ω → Prop} {k : ℕ} {z : List Ω →₀ ℤ} :
    z ∈ chains Good k ↔ ∀ l ∈ z.support, Good l ∧ l.length = k := by
  rw [chains, Finsupp.mem_supported]
  exact Iff.rfl

lemma push_mem_supported (a : Ω) {s : Set (List Ω)} {z : List Ω →₀ ℤ}
    (hz : z ∈ Finsupp.supported ℤ ℤ s) :
    push a z ∈ Finsupp.supported ℤ ℤ (List.cons a '' s) := by
  rw [← Finsupp.lmapDomain_supported]
  exact Submodule.mem_map_of_mem hz

lemma bdList_mem_supported (l : List Ω) :
    bdList l ∈ Finsupp.supported ℤ ℤ {l' : List Ω | l'.Sublist l ∧ l'.length + 1 = l.length} := by
  induction l with
  | nil => simp [bdList]
  | cons a l ih =>
    rw [bdList]
    refine Submodule.sub_mem _ ?_ ?_
    · exact Finsupp.single_mem_supported ℤ 1 ⟨List.sublist_cons_self a l, by simp⟩
    · refine Finsupp.supported_mono ?_ (push_mem_supported a ih)
      rintro _ ⟨l', ⟨h1, h2⟩, rfl⟩
      exact ⟨List.cons_sublist_cons.2 h1, by simp only [List.length_cons]; omega⟩

/-- The boundary of a chain of good lists is a chain of good lists. -/
lemma bd_mem_chains {Good : List Ω → Prop}
    (hsub : ∀ l l' : List Ω, l'.Sublist l → Good l → Good l') {k : ℕ} {z : List Ω →₀ ℤ}
    (hz : z ∈ chains Good (k + 1)) : bd z ∈ chains Good k := by
  rw [bd, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_
  obtain ⟨h1, h2⟩ := mem_chains.1 hz l hl
  refine Finsupp.supported_mono ?_ (bdList_mem_supported l)
  rintro l' ⟨h3, h4⟩
  exact ⟨hsub l l' h3 h1, by omega⟩

/-- **A complex of good lists with a cone is exact.** -/
theorem exists_bd_eq_of_cone {Good : List Ω → Prop}
    (hcone : ∀ s : Finset (List Ω), (∀ l ∈ s, Good l) → ∃ v : Ω, ∀ l ∈ s, Good (v :: l))
    {k : ℕ} {z : List Ω →₀ ℤ} (hz : z ∈ chains Good k) (h0 : bd z = 0) :
    ∃ w ∈ chains Good (k + 1), bd w = z := by
  have hz' := mem_chains.1 hz
  obtain ⟨v, hv⟩ := hcone z.support fun l hl => (hz' l hl).1
  refine ⟨push v z, ?_, by rw [bd_push, h0, map_zero, sub_zero]⟩
  have h1 : z ∈ Finsupp.supported ℤ ℤ (z.support : Set (List Ω)) := by
    rw [Finsupp.mem_supported]
  refine Finsupp.supported_mono ?_ (push_mem_supported v h1)
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨hv l hl, by rw [List.length_cons, (hz' l hl).2]⟩

/-! ## Increasing lists in a directed poset -/

section Directed

variable [PartialOrder Ω] [IsDirectedOrder Ω] [NoMaxOrder Ω] [Nonempty Ω]

/-- For any finitely many decreasing lists there is one element above all of them. -/
theorem exists_cone_of_directed (s : Finset (List Ω))
    (hs : ∀ l ∈ s, l.Pairwise (fun a b => b < a)) :
    ∃ v : Ω, ∀ l ∈ s, (v :: l).Pairwise (fun a b => b < a) := by
  classical
  obtain ⟨u, hu⟩ := (s.biUnion List.toFinset).exists_le
  obtain ⟨v, hv⟩ := exists_gt u
  refine ⟨v, fun l hl => List.pairwise_cons.2 ⟨fun a ha => ?_, hs l hl⟩⟩
  exact lt_of_le_of_lt (hu a (Finset.mem_biUnion.2 ⟨l, hl, List.mem_toFinset.2 ha⟩)) hv

end Directed

end BieriCentre.ListComplex
