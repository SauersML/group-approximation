/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Defs
public import BorsukMutualDomination.Construction.Filling

/-!
# Dominations that kill a loop

* `KillsLoop f`: some loop is not contractible, and `f` makes it contractible.  Then `f` is not
  injective on the fundamental group (`KillsLoop.exists_not_injective`), and it is not a homotopy
  equivalence (`KillsLoop.toFun_ne`).
* `DominatesKilling X Y`: the space `X` dominates `Y` by a map that kills a loop.  This passes to
  homotopy equivalent spaces, and it stays true if a domination follows.
* `homotopic_refl_of_homotopic`: if `f` makes a loop contractible, so does every map homotopic to
  `f`, although the ends of the loop move.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open Construction
open scoped ContinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- If the image of a loop under `f` is contractible, so is its image under every map homotopic to
`f`. -/
theorem homotopic_refl_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) {x : X} (p : Path x x)
    (hp : (p.map f.continuous).Homotopic (Path.refl (f x))) :
    (p.map g.continuous).Homotopic (Path.refl (g x)) := by
  obtain ⟨F⟩ := h
  -- the way of the point `x`
  let q : Path (f x) (g x) := F.evalAt x
  have h1 : ((p.map f.continuous).trans q).Homotopic (q.trans (p.map g.continuous)) :=
    Path.Homotopic.map_trans_evalAt F p
  have h2 : (q.trans (p.map g.continuous)).Homotopic q :=
    (h1.symm.trans (hp.hcomp (Path.Homotopic.refl q))).trans ⟨Path.Homotopy.reflTrans q⟩
  have h3 : (q.symm.trans (q.trans (p.map g.continuous))).Homotopic (Path.refl (g x)) :=
    ((Path.Homotopic.refl q.symm).hcomp h2).trans ⟨(Path.Homotopy.reflSymmTrans q).symm⟩
  have h4 : (p.map g.continuous).Homotopic ((q.symm.trans q).trans (p.map g.continuous)) :=
    Path.Homotopic.trans ⟨(Path.Homotopy.reflTrans (p.map g.continuous)).symm⟩
      (Path.Homotopic.hcomp ⟨Path.Homotopy.reflSymmTrans q⟩
        (Path.Homotopic.refl (p.map g.continuous)))
  exact (h4.trans (Path.Homotopic.trans_assoc q.symm q (p.map g.continuous))).trans h3

/-- A homotopy equivalence does not make a loop contractible that was not. -/
theorem homotopic_refl_of_homotopyEquiv (e : X ≃ₕ Y) {x : X} (p : Path x x)
    (hp : (p.map e.toFun.continuous).Homotopic (Path.refl (e.toFun x))) :
    p.Homotopic (Path.refl x) := by
  have h : (p.map (ContinuousMap.id X).continuous).Homotopic (Path.refl x) :=
    homotopic_refl_of_homotopic e.left_inv p (hp.map e.invFun)
  have h' : p.Homotopic (p.map (ContinuousMap.id X).continuous) :=
    homotopic_of_apply_eq fun _ ↦ rfl
  exact h'.trans h

/-- The map `f` kills a loop: the loop is not contractible, and its image is. -/
def KillsLoop (f : C(X, Y)) : Prop :=
  ∃ (x : X) (p : Path x x), ¬ p.Homotopic (Path.refl x) ∧
    (p.map f.continuous).Homotopic (Path.refl (f x))

namespace KillsLoop

theorem comp_left {f : C(X, Y)} (h : KillsLoop f) (g : C(Y, Z)) : KillsLoop (g.comp f) := by
  obtain ⟨x, p, hp, hfp⟩ := h
  exact ⟨x, p, hp, hfp.map g⟩

/-- A map that kills a loop is not injective on the fundamental group at some point. -/
theorem exists_not_injective {f : C(X, Y)} (h : KillsLoop f) :
    ∃ x : X, ¬ Function.Injective (FundamentalGroup.map f x) := by
  obtain ⟨x, p, hp, hfp⟩ := h
  refine ⟨x, fun hinj ↦ hp ?_⟩
  let a : FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  have h1 : FundamentalGroup.map f x a = 1 := by
    have h : Path.Homotopic.Quotient.mk (p.map f.continuous) =
        Path.Homotopic.Quotient.mk (Path.refl (f x)) := Path.Homotopic.Quotient.eq.mpr hfp
    exact congrArg FundamentalGroup.fromPath h
  have h2 : a = 1 := hinj (h1.trans (map_one _).symm)
  have h3 : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk (Path.refl x) :=
    congrArg FundamentalGroup.toPath h2
  exact Path.Homotopic.Quotient.eq.mp h3

/-- A map that kills a loop is not a homotopy equivalence. -/
theorem toFun_ne {f : C(X, Y)} (h : KillsLoop f) (e : X ≃ₕ Y) : e.toFun ≠ f := by
  rintro rfl
  obtain ⟨x, p, hp, hfp⟩ := h
  exact hp (homotopic_refl_of_homotopyEquiv e p hfp)

end KillsLoop

/-- The space `X` dominates `Y` by a map that kills a loop. -/
def DominatesKilling (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ (r : C(X, Y)) (s : C(Y, X)), (r.comp s).Homotopic (ContinuousMap.id Y) ∧ KillsLoop r

namespace DominatesKilling

theorem dominates (h : DominatesKilling X Y) : Dominates X Y := by
  obtain ⟨r, s, h1, -⟩ := h
  exact ⟨r, s, h1⟩

theorem trans (h : DominatesKilling X Y) (h' : Dominates Y Z) : DominatesKilling X Z := by
  obtain ⟨r, s, h1, hr⟩ := h
  obtain ⟨r', s', h2⟩ := h'
  have h3 : (r'.comp ((r.comp s).comp s')).Homotopic
      (r'.comp ((ContinuousMap.id Y).comp s')) :=
    (ContinuousMap.Homotopic.refl r').comp (h1.comp (ContinuousMap.Homotopic.refl s'))
  exact ⟨r'.comp r, s.comp s', h3.trans h2, hr.comp_left r'⟩

/-- A domination of a space over itself that kills a loop passes to every homotopy equivalent
space. -/
theorem congr_self (h : DominatesKilling X X) (e : X ≃ₕ Y) : DominatesKilling Y Y := by
  obtain ⟨r, s, h1, x, p, hp, hrp⟩ := h
  have h2 : (r.comp (e.invFun.comp e.toFun)).Homotopic r :=
    (ContinuousMap.Homotopic.refl r).comp e.left_inv
  have h3 : DominatesKilling Y X := by
    refine ⟨r.comp e.invFun, e.toFun.comp s, ?_, e.toFun x, p.map e.toFun.continuous,
      fun h ↦ hp (homotopic_refl_of_homotopyEquiv e p h), ?_⟩
    · have h4 : ((r.comp (e.invFun.comp e.toFun)).comp s).Homotopic (r.comp s) :=
        h2.comp (ContinuousMap.Homotopic.refl s)
      exact h4.trans h1
    · exact homotopic_refl_of_homotopic h2.symm p hrp
  exact h3.trans ⟨e.toFun, e.invFun, e.right_inv⟩

end DominatesKilling

end BorsukMutualDomination
