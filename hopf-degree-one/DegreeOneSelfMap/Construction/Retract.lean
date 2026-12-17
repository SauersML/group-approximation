/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Basic
public import DegreeOneSelfMap.Construction.Definitions

/-!
# A map that is `r` on a retract

Let `X` be a retract of `M` up to homotopy, and let `f : M → M` be `r : X → X` on `X` up to homotopy
(`RestrictsTo f r`).  Then what goes wrong for `r` goes wrong for `f`: if `r` kills a loop, so does
`f`, and if `f` is a homotopy equivalence and `r` has a right inverse, then `r` is a homotopy
equivalence.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open ContinuousMap

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

/-- A map with a left inverse and a right inverse, both up to homotopy, is a homotopy
equivalence. -/
theorem isHomotopyEquivalence_of_inverses {r s l : C(X, X)} (hl : (l.comp r).Homotopic (.id X))
    (hs : (r.comp s).Homotopic (.id X)) : IsHomotopyEquivalence r := by
  have h1 : ((l.comp r).comp s).Homotopic ((ContinuousMap.id X).comp s) := hl.comp (.refl s)
  have h2 : (l.comp (r.comp s)).Homotopic (l.comp (.id X)) := (Homotopic.refl l).comp hs
  have h3 : s.Homotopic l := h1.symm.trans h2
  exact ⟨{ toFun := r
           invFun := s
           left_inv := (h3.comp (.refl r)).trans hl
           right_inv := hs }, rfl⟩

/-! ## A map that is `r` on a retract -/

/-- `X` is a retract of `M` up to homotopy, and on `X` the map `f` is `r` up to homotopy. -/
def RestrictsTo (f : C(M, M)) (r : C(X, X)) : Prop :=
  ∃ (i : C(X, M)) (p : C(M, X)), (p.comp i).Homotopic (.id X) ∧ (f.comp i).Homotopic (i.comp r)

namespace RestrictsTo

variable {f : C(M, M)} {r s : C(X, X)}

/-- If `f` is `r` on `X`, then `f ∘ f` is `r ∘ r` on `X`. -/
theorem comp_self (h : RestrictsTo f r) : RestrictsTo (f.comp f) (r.comp r) := by
  obtain ⟨i, p, hp, hi⟩ := h
  have h1 : (f.comp (f.comp i)).Homotopic (f.comp (i.comp r)) := (Homotopic.refl f).comp hi
  have h2 : ((f.comp i).comp r).Homotopic ((i.comp r).comp r) := hi.comp (.refl r)
  exact ⟨i, p, hp, h1.trans h2⟩

/-- If `r` kills a loop, so does `f`. -/
theorem killsLoop (h : RestrictsTo f r) (hr : KillsLoop r) : KillsLoop f := by
  obtain ⟨i, p, hp, hi⟩ := h
  exact KillsLoop.of_retract hp hi hr

/-- If `f` is a homotopy equivalence and `r` has a right inverse up to homotopy, then `r` is a
homotopy equivalence. -/
theorem isHomotopyEquivalence (h : RestrictsTo f r) (hrs : (r.comp s).Homotopic (.id X))
    (hf : IsHomotopyEquivalence f) : IsHomotopyEquivalence r := by
  obtain ⟨i, p, hp, hi⟩ := h
  obtain ⟨e, rfl⟩ := hf
  -- the left inverse of `r` is the inverse of `f`, seen on `X`
  refine isHomotopyEquivalence_of_inverses (l := (p.comp e.invFun).comp i) ?_ hrs
  have h1 : ((p.comp e.invFun).comp (i.comp r)).Homotopic
      ((p.comp e.invFun).comp (e.toFun.comp i)) := (Homotopic.refl _).comp hi.symm
  have h2 : (p.comp ((e.invFun.comp e.toFun).comp i)).Homotopic
      (p.comp ((ContinuousMap.id M).comp i)) :=
    (Homotopic.refl p).comp (e.left_inv.comp (.refl i))
  exact (h1.trans h2).trans hp

/-- If `r` has a right inverse up to homotopy but is not a homotopy equivalence, then `f ∘ f` is
not a homotopy equivalence. -/
theorem not_isHomotopyEquivalence_comp_self (h : RestrictsTo f r)
    (hrs : (r.comp s).Homotopic (.id X)) (hr : ¬ IsHomotopyEquivalence r) :
    ¬ IsHomotopyEquivalence (f.comp f) := by
  intro hff
  -- `r ∘ r` has the right inverse `s ∘ s`
  have h1 : ((r.comp r).comp (s.comp s)).Homotopic (.id X) := by
    have h2 : (r.comp ((r.comp s).comp s)).Homotopic (r.comp ((ContinuousMap.id X).comp s)) :=
      (Homotopic.refl r).comp (hrs.comp (.refl s))
    exact h2.trans hrs
  -- so `r ∘ r` is a homotopy equivalence, and its inverse gives a left inverse of `r`
  obtain ⟨c, hc⟩ := h.comp_self.isHomotopyEquivalence h1 hff
  have h3 : (c.invFun.comp (r.comp r)).Homotopic (.id X) := by
    rw [← hc]
    exact c.left_inv
  exact hr (isHomotopyEquivalence_of_inverses (l := c.invFun.comp r) h3 hrs)

/-- The retract may be replaced by a homotopy equivalent space. -/
theorem congr {Y : Type} [TopologicalSpace Y] (e : X ≃ₕ Y)
    (h : RestrictsTo f (e.toFun.comp (r.comp e.invFun))) : RestrictsTo f r := by
  obtain ⟨i, p, hp, hi⟩ := h
  refine ⟨i.comp e.toFun, e.invFun.comp p, ?_, ?_⟩
  · have h1 : (e.invFun.comp ((p.comp i).comp e.toFun)).Homotopic
        (e.invFun.comp ((ContinuousMap.id Y).comp e.toFun)) :=
      (Homotopic.refl _).comp (hp.comp (.refl _))
    exact h1.trans e.left_inv
  · have h1 : ((f.comp i).comp e.toFun).Homotopic
        ((i.comp (e.toFun.comp (r.comp e.invFun))).comp e.toFun) := hi.comp (.refl _)
    have h2 : ((i.comp (e.toFun.comp r)).comp (e.invFun.comp e.toFun)).Homotopic
        ((i.comp (e.toFun.comp r)).comp (.id X)) := (Homotopic.refl _).comp e.left_inv
    exact h1.trans h2

end RestrictsTo

end DegreeOneSelfMap.Construction
