/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FirstOrderRadicalClass.Main
public import Mathlib.Algebra.Group.PUnit

/-!
# Tests of the definitions in the statement

Each definition is tried on a case where it holds and on one where it fails.

* The language of groups: the sentence "all elements commute" holds in a group exactly if the group is
  commutative (`realize_commSentence`).
* `Defined`: no sentence at all defines the class of all groups; a false sentence defines the empty class.
* `IsRadical`: the class of all groups is radical; the class of groups with more than one element is not.
* `IsLocallyFinite`: finite groups are locally finite; the infinite cyclic group is not.

This file is not part of the statement.
-/

@[expose] public section

universe u

namespace FirstOrderRadicalClass

open FirstOrder

/-! ### The language of groups -/

/-- The sentence "all elements commute". -/
def commSentence : groupLanguage.Sentence :=
  (tcomm (tv 0) (tv 1) : groupLanguage.BoundedFormula Empty 2).all.all

theorem realize_commSentence (G : Type u) [Group G] :
    Language.Sentence.Realize G commSentence ↔ ∀ x y : G, x * y = y * x := by
  refine Language.BoundedFormula.realize_all.trans (forall_congr' fun x => ?_)
  refine Language.BoundedFormula.realize_all.trans (forall_congr' fun y => ?_)
  exact (realize_tcomm G _ _ _ _).trans Iff.rfl

/-! ### Classes defined by sentences -/

theorem defined_empty (G : Type u) [Group G] : Defined.{u} ∅ G :=
  fun _ h => absurd h (Set.notMem_empty _)

theorem not_defined_falsum (G : Type u) [Group G] :
    ¬ Defined.{u} {(Language.BoundedFormula.falsum : groupLanguage.Sentence)} G :=
  fun h => h Language.BoundedFormula.falsum (Set.mem_singleton _)

/-! ### Radical classes -/

theorem isRadical_all : IsRadical.{u} (fun (G : Type u) [Group G] => True) where
  image _ _ _ _ _ _ _ := trivial
  normal _ _ _ _ _ := trivial
  generated _ _ _ := trivial

theorem not_isRadical_nontrivial : ¬ IsRadical.{u} (fun (G : Type u) [Group G] => Nontrivial G) := by
  intro h
  have h0 : Nontrivial (ULift.{u} (Multiplicative (ZMod 2))) := inferInstance
  have h1 : Nontrivial PUnit.{u + 1} :=
    h.image (ULift.{u} (Multiplicative (ZMod 2))) PUnit.{u + 1} 1
      (fun _ => ⟨1, Subsingleton.elim _ _⟩) h0
  exact not_nontrivial PUnit.{u + 1} h1

/-! ### Locally finite groups -/

theorem isLocallyFinite_of_finite (G : Type u) [Group G] [Finite G] : IsLocallyFinite G :=
  fun _ _ => inferInstance

theorem not_isLocallyFinite_int : ¬ IsLocallyFinite (Multiplicative ℤ) := by
  refine not_isLocallyFinite_of_pow_ne_one (Multiplicative.ofAdd (1 : ℤ)) fun n hn e => ?_
  have h : (n : ℤ) = 0 := by
    have h1 := congrArg Multiplicative.toAdd e
    rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one] at h1
    exact h1
  omega

end FirstOrderRadicalClass
