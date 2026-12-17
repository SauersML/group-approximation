/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ProjectiveSpaceCohomology

/-! # Where the intersection is acyclic, the pair of restrictions is bijective -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace Gysin

open CategoryTheory

noncomputable section

variable {X U V W : TopCat.{0}}

/-- **The pair of restrictions is bijective where the intersection is acyclic.**
Both halves are one line of Mayer–Vietoris: a class killed by both restrictions
comes from the intersection one degree down, and a pair is in the image as soon as
its two restrictions to the intersection agree, which in a zero group is
automatic. -/
theorem bijective_resPair (mv : MVSequence X U V W) (n : ℕ)
    (hWn : ∀ w : Hmod2 W n, w = 0) (hWn1 : ∀ w : Hmod2 W (n + 1), w = 0) :
    Function.Bijective
      (fun z : Hmod2 X (n + 1) => (mv.resU (n + 1) z, mv.resV (n + 1) z)) := by
  constructor
  · have hzero : ∀ z : Hmod2 X (n + 1),
        mv.resU (n + 1) z = 0 → mv.resV (n + 1) z = 0 → z = 0 := by
      intro z hU hV
      obtain ⟨w, hw⟩ := (mv.exact_X n z).mp ⟨hU, hV⟩
      rw [← hw, hWn w, map_zero]
    intro z z' h
    have hu : mv.resU (n + 1) z = mv.resU (n + 1) z' := congrArg Prod.fst h
    have hv : mv.resV (n + 1) z = mv.resV (n + 1) z' := congrArg Prod.snd h
    have hU : mv.resU (n + 1) (z - z') = 0 := by rw [map_sub, hu, sub_self]
    have hV : mv.resV (n + 1) (z - z') = 0 := by rw [map_sub, hv, sub_self]
    exact sub_eq_zero.mp (hzero _ hU hV)
  · intro ab
    obtain ⟨z, hzU, hzV⟩ :=
      (mv.exact_sum (n + 1) ab.1 ab.2).mp
        ((hWn1 _).trans (hWn1 _).symm)
    exact ⟨z, by
      show (mv.resU (n + 1) z, mv.resV (n + 1) z) = ab
      rw [hzU, hzV]⟩

end

end Gysin
end CharClass
end K1Injectivity
