/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Slab

/-!
# A field of columns and its class

Lemma L1 of `DESIGN-P7.md`.  A class `(b₀, S)` is the same thing as its field `compose b₀ S`.

* `compose_injective_special`: the class is determined by the field.
* `exists_field`: a field which agrees with the ground state outside the box, stays in the slab, and
  whose finite walls are all in the group of the infinite one is the field of an interface in the
  class of its walls; in particular the class is `Special`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site Bond bd spins cost Escapes)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder mem_cylinder)

variable {k : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {H M : ℕ}

theorem compose_injective_special (hk : 2 ≤ k) {b₀ b₀' : Cell k → Col}
    {S S' : Finset (Cell k → Col)} (h : Special g Q b₀ S) (h' : Special g Q b₀' S')
    (e : compose b₀ S = compose b₀' S') : b₀ = b₀' ∧ S = S' := by
  have P := facts_of_two_le hk
  exact ⟨by rw [← rest_compose P h.family, e, rest_compose P h'.family],
    by rw [← family_compose P h.family, e, family_compose P h'.family]⟩

/-- **A field is the field of an interface of its class.** -/
theorem exists_field (hk : 2 ≤ k) (hD : StepData g Q H) (M : ℕ) {a : Cell k → Col}
    (ha : IsConfig g a) (hi : IsInterface a) (hout : ∀ x, x ∉ Q → a x = flat (g x))
    (hlow : Low g H a)
    (hstd : Groups.IsStd Groups.plaqs (Groups.root k) (insert (rest a) (family a))) :
    ∃ U ∈ stepClass g Q H M (rest a) (family a), cols g U = a := by
  obtain ⟨U, hU, -⟩ := Columns.existsUnique_sites ha
  have e : cols g U = a := hU
  have hb : baseWall g U = rest a := by unfold baseWall; rw [e]
  have hw : walls g U = family a := by unfold walls; rw [e]
  have hsub : U ⊆ cylinder Q H H := by
    intro y hy
    have hne : a (Fin.tail y) (y 0) ≠ flat (g (Fin.tail y)) (y 0) := by
      intro h
      rw [← hU] at h
      have h' := Columns.columns_spins_iff.1 h
      have es : Columns.site (Fin.tail y) (y 0) = y := Fin.cons_self_tail y
      exact h' (es.symm ▸ hy)
    have h1 : ¬((H : ℤ) ≤ y 0 ∨ y 0 < -(H : ℤ)) := fun h ↦ hne (hlow _ _ h)
    have h2 : Fin.tail y ∈ Q := by
      by_contra h
      exact hne (congrFun (hout _ h) _)
    exact mem_cylinder.2 ⟨⟨by omega, by omega⟩, h2⟩
  have hstdg : stdGroups g U = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun G hG ↦ ?_
    obtain ⟨hnb, hG'⟩ := (mem_stdGroups hk hD.tame).1 hG
    rw [hb, hw] at hG'
    rw [hb] at hnb
    obtain ⟨c, hc⟩ := hG'.nonempty
    exact hnb (hG'.eq_of_mem hstd hc (hG'.subset hc) ▸ Finset.mem_insert_self _ _)
  refine ⟨U, mem_stepClass.2 ⟨(mem_stepInterfaces hk).2 ⟨hsub, e.symm ▸ hi⟩, hb, ?_, ?_⟩, e⟩
  · rw [hstdg, hw, Finset.biUnion_empty, Finset.sdiff_empty]
  · rw [hstdg]
    exact fun G hG ↦ absurd hG (Finset.notMem_empty G)

/-- The class of such a field is special. -/
theorem special_of_field (hk : 2 ≤ k) (hD : StepData g Q H) {a : Cell k → Col}
    (ha : IsConfig g a) (hi : IsInterface a) (hout : ∀ x, x ∉ Q → a x = flat (g x))
    (hlow : Low g H a)
    (hstd : Groups.IsStd Groups.plaqs (Groups.root k) (insert (rest a) (family a))) :
    Special g Q (rest a) (family a) := by
  obtain ⟨U, hU, -⟩ := exists_field hk hD 0 ha hi hout hlow hstd
  exact special_of_mem hk hD hU

/-- A field is the composition of its walls. -/
theorem compose_field (hk : 2 ≤ k) (hD : StepData g Q H) {a : Cell k → Col} (ha : IsConfig g a) :
    compose (rest a) (family a) = a :=
  (family_of_config (facts_of_two_le hk) hD.tame ha).2

end ColdIsing.Stepped
