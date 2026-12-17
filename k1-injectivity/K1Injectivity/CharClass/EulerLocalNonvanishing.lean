/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ThomFieldTwo
public import K1Injectivity.CharClass.ThomPuncturedRecursion

/-! # Step C assembled: one zero, a local homeomorphism there, so `γ_r ≠ 0` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits
open K1Injectivity.Singular

section Transport

variable {R : Type*} [Ring R]

/-- **Nonvanishing pulls back.**  If some linear map does not kill `x`, then `x ≠ 0`.

This is the entire content of "the relative Euler class is nonzero": excision to a chart
around the single zero, followed by the homeomorphism of pairs given by the local
homeomorphism at that zero, carries `s^* u` to the generator of
`H^{2r}(ℂ^r, ℂ^r ∖ 0) ≅ F₂`, which is nonzero.  A homeomorphism of pairs induces an
isomorphism, and no degree is ever computed. -/
theorem ne_zero_of_map_ne_zero {M N : ModuleCat.{0} R} (f : M ⟶ N) {x : M}
    (h : f.hom x ≠ 0) : x ≠ 0 := by
  intro hx
  exact h (by rw [hx, map_zero])

/-- **One-dimensionality transports along an isomorphism.** -/
def rankOneOfIso {M N : ModuleCat.{0} R} (e : M ≅ N) (eN : N ≃ₗ[R] R) : M ≃ₗ[R] R :=
  e.toLinearEquiv.trans eN

end Transport

section StepC

variable {N : Type} [TopologicalSpace N] {twoR : ℕ} {z : N}

/-- **Step 4.**  The punctured-product recursion kills `H^{2r}(N ∖ z; F₂)`, and the long
exact sequence of the pair — exactness at `H^{2r}(N)`, given here as
`range j^* = ker i^*` — then makes `j^*` surjective. -/
theorem surjective_of_punctured_acyclic (hacyclic : PuncturedAcyclic N twoR z)
    {rel : ModuleCat.{0} (ZMod 2)}
    (j : rel ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (i : cohomologyZMod2 (TopCat.of N) twoR
          ⟶ cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set N)) twoR)
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom) :
    Function.Surjective j.hom := by
  have := hacyclic.subsingleton_punctured_top
  exact ModuleCat.hom_surjective_of_exact_of_subsingleton j i hexact

/-- **Step C, assembled.**  A rank-`r` bundle over `N` carrying a section whose only zero
is `z` and which is a local homeomorphism there has nonzero top mod-2 Chern class.

The hypotheses, in the order in which the mathematics produces them: -/
theorem topChernClass_ne_zero (hacyclic : PuncturedAcyclic N twoR z)
    {rel loc : ModuleCat.{0} (ZMod 2)}
    (j : rel ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (i : cohomologyZMod2 (TopCat.of N) twoR
          ⟶ cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set N)) twoR)
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom)
    (relEquiv : rel ≃ₗ[ZMod 2] ZMod 2)
    (absEquiv : cohomologyZMod2 (TopCat.of N) twoR ≃ₗ[ZMod 2] ZMod 2)
    (exc : rel ⟶ loc) {su : rel} {g : loc} (hexc : exc.hom su = g) (hg : g ≠ 0)
    {gamma : cohomologyZMod2 (TopCat.of N) twoR} (hgamma : gamma = j.hom su) :
    gamma ≠ 0 := by
  have hsu : su ≠ 0 := ne_zero_of_map_ne_zero exc (by rw [hexc]; exact hg)
  have hsurj := surjective_of_punctured_acyclic hacyclic j i hexact
  rw [hgamma]
  exact ModuleCat.ne_zero_of_surjective_of_linearEquiv relEquiv absEquiv hsurj hsu

end StepC

end K1Injectivity.CharClass
