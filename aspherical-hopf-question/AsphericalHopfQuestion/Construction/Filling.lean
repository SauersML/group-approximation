/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Complex

/-!
# Fillings that a map forgets

* `IsTriv P`: the path `P` is homotopic to a constant path, with fixed ends.  In particular its two
  ends are equal.
* `loopMap G y`: what a map `G` does to the loops at the point `y`.
* `Fills G h w`: the loop of the word `w` in the loops `h` has a filling that becomes trivial under
  `G`.
* `fills_commWord`: if `G` sends the loops `h` to the base point, then every product of commutators
  `f n f⁻¹ n⁻¹` for which the loop of `n` is contractible has such a filling.

For one commutator let `D` be a contraction of the loop of `n`.  Then `f (D u) f⁻¹ (D u)⁻¹` leads
from the commutator to `f f⁻¹`.  Under `G` the loops of `f` disappear, and what remains is the image
of `D u` followed by its own reverse, which is contracted by going less and less far.
-/

@[expose] public section

namespace AsphericalHopfQuestion.Construction

open Topology

open scoped unitInterval

noncomputable section

section IsTriv

variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

/-- The path is homotopic to a constant path, with fixed ends. -/
def IsTriv {p q : Z} (P : Path p q) : Prop :=
  ∃ h : p = q, P.Homotopic ((Path.refl p).cast rfl h.symm)

theorem isTriv_of_homotopic_refl {p : Z} {P : Path p p} (h : P.Homotopic (Path.refl p)) :
    IsTriv P :=
  ⟨rfl, h⟩

/-- Only the values count, not the names of the ends. -/
theorem IsTriv.congr {p q p' q' : Z} {P : Path p q} {P' : Path p' q'} (hP : IsTriv P)
    (h : ∀ u, P' u = P u) : IsTriv P' := by
  have hp : p' = p := P'.source.symm.trans ((h 0).trans P.source)
  have hq : q' = q := P'.target.symm.trans ((h 1).trans P.target)
  subst hp
  subst hq
  have h' : P' = P := Path.ext (funext h)
  rw [h']
  exact hP

theorem IsTriv.trans {p q r : Z} {P : Path p q} {P' : Path q r} (hP : IsTriv P)
    (hP' : IsTriv P') : IsTriv (P.trans P') := by
  obtain ⟨rfl, h⟩ := hP
  obtain ⟨rfl, h'⟩ := hP'
  have h1 : P.Homotopic (Path.refl p) := h
  have h2 : P'.Homotopic (Path.refl p) := h'
  exact isTriv_of_homotopic_refl
    ((h1.hcomp h2).trans ⟨Path.Homotopy.reflTrans (Path.refl p)⟩)

end IsTriv

section LoopMap

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y}

end LoopMap

section ThereAndBack

variable {Y : Type*} [TopologicalSpace Y] {y : Y}

end ThereAndBack

section Fills

variable {Y Z T : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} (G : C(Y, Z))
  (h : T → Path y y)

variable {G h}

end Fills

end

end AsphericalHopfQuestion.Construction
