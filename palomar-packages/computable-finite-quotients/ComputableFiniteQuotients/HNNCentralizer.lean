/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ComputableFiniteQuotients.HNNFinitePresentation
public import Mathlib.GroupTheory.HNNExtension

/-!
# HNN extensions whose stable letter commutes with a subgroup

For a subgroup `L` of `K` let `CentHNN L` be the HNN extension of `K` with a stable letter `t` that
commutes with the elements of `L`.  By Britton's lemma, `t` commutes with an element of `K` only if
the element lies in `L` (`commute_t_of_iff`).  If `K` is finitely presented and `L` is finitely
generated, then `CentHNN L` is finitely presented (`isFinitelyPresented_centHNN`).
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients
namespace Higman

open HNNExtension

variable {K : Type} [Group K] (L : Subgroup K)

/-- **The HNN extension whose stable letter centralizes `L`.** -/
abbrev CentHNN : Type := HNNExtension K L L (MulEquiv.refl L)

/-- Both associated subgroups are `L`, whichever sign of the stable letter is
being looked at. -/
theorem toSubgroup_self (u : ℤˣ) : toSubgroup L L u = L := by
  rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> simp

/-- The stable letter commutes with the elements of `L`. -/
theorem conj_eq_self_of_mem {l : K} (hl : l ∈ L) :
    (t : CentHNN L)⁻¹ * of l * t = of l := by
  have h := equiv_symm_eq_conj (φ := MulEquiv.refl L) (⟨l, hl⟩ : L)
  simpa using h.symm

/-- **Britton's lemma, in the form used here.**  A conjugate
of an element of the base by the stable letter lies in the base only when the
element lies in the centralized subgroup.

The reduced word is `t⁻¹ · g · t`, whose list is `[(-1, g), (1, 1)]`; the
chain condition on a reduced word demands exactly that `g ∉ L`, so if `g ∉ L`
the word is reduced and nonempty, and Britton's lemma forbids its product
from lying in the image of the base. -/
theorem mem_of_conj_mem_range {g : K}
    (h : (t : CentHNN L)⁻¹ * of g * t ∈ (of : K →* CentHNN L).range) : g ∈ L := by
  by_contra hg
  have hchain : List.IsChain
      (fun a b : ℤˣ × K => a.2 ∈ toSubgroup L L a.1 → a.1 = b.1)
      [((-1 : ℤˣ), g), ((1 : ℤˣ), (1 : K))] := by
    refine List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩
    intro hmem
    rw [toSubgroup_self L] at hmem
    exact absurd hmem hg
  let w : NormalWord.ReducedWord K L L :=
    { head := 1
      toList := [((-1 : ℤˣ), g), ((1 : ℤˣ), (1 : K))]
      chain := hchain }
  have hprod : w.prod (MulEquiv.refl L) = (t : CentHNN L)⁻¹ * of g * t := by
    show (of (1 : K) : CentHNN L) *
      (([((-1 : ℤˣ), g), ((1 : ℤˣ), (1 : K))].map
        (fun x : ℤˣ × K => (t : CentHNN L) ^ (x.1 : ℤ) * of x.2)).prod)
      = (t : CentHNN L)⁻¹ * of g * t
    simp [mul_assoc]
  have hnil : w.toList = [] := by
    refine ReducedWord.toList_eq_nil_of_mem_of_range (MulEquiv.refl L) w ?_
    rw [hprod]
    exact h
  simp [w] at hnil

/-- **The stable letter detects membership by commutation.**  In the central
HNN extension, the stable letter commutes with the image of a base element
exactly when that element belongs to the associated subgroup.  One
direction is the defining relation, the other one is Britton's lemma. -/
theorem commute_t_of_iff (g : K) :
    Commute (t : CentHNN L) (of g) ↔ g ∈ L := by
  constructor
  · intro hcomm
    apply mem_of_conj_mem_range L
    refine ⟨g, ?_⟩
    calc
      of g = (t : CentHNN L)⁻¹ * (t * of g) := by group
      _ = (t : CentHNN L)⁻¹ * (of g * t) := by rw [hcomm.eq]
      _ = (t : CentHNN L)⁻¹ * of g * t := by rw [mul_assoc]
  · intro hg
    have hconj := conj_eq_self_of_mem L hg
    apply (commute_iff_eq _ _).2
    calc
      (t : CentHNN L) * of g = t * (t⁻¹ * of g * t) := by rw [hconj]
      _ = of g * t := by group

/-! ## Finite presentation -/

/-- `K ∗_L t` is finitely presented when `K` is finitely presented and `L` is
finitely generated. -/
theorem isFinitelyPresented_centHNN [Group.IsFinitelyPresented K]
    (hL : L.FG) : Group.IsFinitelyPresented (CentHNN L) := by
  let : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr hL
  exact HNNFinitePresentation.isFinitelyPresented_hnnExtension (MulEquiv.refl L)

/-- The embedding of the base into the extension is injective. -/
theorem of_injective_centHNN :
    Function.Injective (of : K →* CentHNN L) :=
  of_injective (φ := MulEquiv.refl L)

end Higman
end ComputableFiniteQuotients
