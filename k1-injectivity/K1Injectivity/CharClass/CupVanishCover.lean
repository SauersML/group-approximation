/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanCoverRep
public import K1Injectivity.CharClass.CupVanishCochain
public import K1Injectivity.CharClass.CupVanishSmallAnn

/-! # Classes vanishing on the two halves of a cover have vanishing product -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity.CharClass

open CategoryTheory TopologicalSpace
open K1Injectivity.Singular

noncomputable section

variable {X : TopCat.{0}}

/-- The small-chain step at a degree that is only known to be positive.  The
successor is destructured **here**, where the degree is a variable and `subst`
applies, rather than at the call site, where it would be a compound term and the
defeq check between `p + (q + 1)` and `(p + q) + 1` runs `isDefEq` through the
whole cochain structure. -/
theorem cocycleClass_eq_zero_of_mem_smallAnn_pos (X : TopCat.{0})
    (𝒰 : OpenCoverData X) (m : ℕ) (hm : 0 < m)
    (φ : singularCochainGroup (ZMod 2) X m)
    (hmem : φ ∈ smallAnnSubmodule (ZMod 2) X 𝒰 m)
    (hφ : cochainCoboundary (ZMod 2) X m φ = 0) :
    cocycleClass X m φ hφ = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact cocycleClass_eq_zero_of_mem_smallAnn X 𝒰 n φ hmem hφ

/-- **The two-set theorem.**  If `a` restricts to zero on `U`, `b` restricts to
zero on `V`, and `U` and `V` cover, then `a ⌣ b = 0`.

The hypotheses are stated with `absToSub`, which is the shape
`exists_cocycle_vanishing_on` consumes and, by `absToSub_eq_cohPullback`, the
cohomology pullback along the inclusion of the subspace.  Both degrees stay free
with a single positivity hypothesis, so every degree in the proof is the same
term `p + q` and nothing is ever checked for definitional equality across two
spellings. -/
theorem cup_eq_zero_of_absToSub_eq_zero (U V : Opens X) (hUV : U ⊔ V = ⊤)
    {p q : ℕ} (hpq : 0 < p + q) (a : Hmod2 X p) (b : Hmod2 X q)
    (ha : (absToSub (ZMod 2) (U : Set X) p).hom a = 0)
    (hb : (absToSub (ZMod 2) (V : Set X) q).hom b = 0) :
    cup a b = 0 := by
  obtain ⟨α, hαmem, hαc, rfl⟩ := exists_cocycle_vanishing_on X (U : Set X) p a ha
  obtain ⟨β, hβmem, hβc, rfl⟩ := exists_cocycle_vanishing_on X (V : Set X) q b hb
  rw [cup_mk]
  exact cocycleClass_eq_zero_of_mem_smallAnn_pos X (twoSetCover U V hUV) (p + q) hpq
    (cochainCup p q α β) (cochainCup_mem_smallAnn U V hUV hαmem hβmem) _

end

end K1Injectivity.CharClass
