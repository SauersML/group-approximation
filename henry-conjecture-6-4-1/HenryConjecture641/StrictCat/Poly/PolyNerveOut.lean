/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.HomOfCat
public import HenryConjecture641.StrictCat.Poly.PolyNerve
public import Mathlib.CategoryTheory.NatIso

/-!
# The nerve of the polygraph `N(C)` is the nerve of `C`

Maps of polygraphs from the oriental `O_n` to `N(C)` are the same as functors from `O_n` to `C`
(S. Henry, arXiv:1807.02627, 6.2). So the nerve of the polygraph `N(C)` is the nerve of `C`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

namespace Polygraph

/-- **The nerve of `N(C)` is the nerve of `C`**, by the functor from `N(C)` to `C`. -/
theorem isIso_toNerve_out (C : NUCat.{0}) :
    IsIso (toNerve (ofCat C) ≫ streetNerve.map (out C)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨k⟩
  rw [isIso_iff_bijective]
  constructor
  · intro (f : orientals.obj k ⟶ ofCat C) (f' : orientals.obj k ⟶ ofCat C) h
    have h' : f.functor ≫ out C = f'.functor ≫ out C := h
    exact ofCat_hom_ext h'
  · intro (g : (orientals.obj k).cat ⟶ C)
    obtain ⟨f, hf, _⟩ := exists_hom_ofCat (orientals.obj k) g
    exact ⟨f, hf⟩

/-- The isomorphism between the two nerves. -/
noncomputable def nerveOfCat (C : NUCat.{0}) : nerve.obj (ofCat C) ≅ streetNerve.obj C :=
  @asIso _ _ _ _ (toNerve (ofCat C) ≫ streetNerve.map (out C)) (isIso_toNerve_out C)

theorem nerveOfCat_hom (C : NUCat.{0}) :
    (nerveOfCat C).hom = toNerve (ofCat C) ≫ streetNerve.map (out C) := rfl

end Polygraph

end HenryConjecture641.Lib
