/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # One-dimensional `F₂`-modules: surjections are isomorphisms -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open Function

section Finite

variable {R : Type*} [Ring R] [Finite R]
variable {M N P : Type*}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]

/-- **A surjection between one-dimensional modules is injective.**  If `M` and `N` are
both linearly equivalent to the finite base ring `R`, then any surjective `R`-linear
map `M → N` is injective: after transporting along the two equivalences it becomes a
surjective self-map of the finite type `R`. -/
theorem injective_of_surjective_of_linearEquiv (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R)
    {f : M →ₗ[R] N} (hf : Surjective f) : Injective f := by
  have : Finite M := Finite.of_equiv R eM.symm.toEquiv
  exact (Finite.injective_iff_surjective_of_equiv
    (eM.toEquiv.trans eN.symm.toEquiv)).2 hf

/-- **A surjection between one-dimensional modules does not kill anything.**  This is
the form in which Step C uses `injective_of_surjective_of_linearEquiv`: the relative
Euler class `s^* u` is a nonzero element of `H^{2r}(N, N ∖ z)`, and its restriction
`γ_r = j^*(s^* u)` is therefore nonzero. -/
theorem ne_zero_of_surjective_of_linearEquiv (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R)
    {f : M →ₗ[R] N} (hf : Surjective f) {x : M} (hx : x ≠ 0) : f x ≠ 0 := by
  intro hfx
  refine hx (injective_of_surjective_of_linearEquiv eM eN hf ?_)
  rw [hfx, map_zero]

omit [Finite R] in
/-- **Exactness plus a vanishing cokernel term gives surjectivity.**  If
`M →f→ N →g→ P` is exact at `N` (`range f = ker g`) and `P` is a subsingleton, then
`f` is surjective.  Applied to the long exact sequence of the pair `(N, N ∖ z)` with
`P = H^{2r}(N ∖ z; F₂) = 0`, this is the surjectivity of `j^*`. -/
theorem surjective_of_exact_of_subsingleton [Subsingleton P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hexact : LinearMap.range f = LinearMap.ker g) :
    Surjective f := by
  intro y
  have hy : y ∈ LinearMap.ker g := by
    simp [LinearMap.mem_ker, Subsingleton.elim (g y) 0]
  rw [← hexact] at hy
  exact LinearMap.mem_range.1 hy

end Finite

namespace ModuleCat

variable {R : Type*} [Ring R] [Finite R]

theorem ne_zero_of_surjective_of_linearEquiv {M N : ModuleCat.{0} R}
    (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R) {f : M ⟶ N} (hf : Surjective f.hom)
    {x : M} (hx : x ≠ 0) : f.hom x ≠ 0 :=
  CharClass.ne_zero_of_surjective_of_linearEquiv eM eN hf hx

omit [Finite R] in
/-- `ModuleCat` restatement of `surjective_of_exact_of_subsingleton`. -/
theorem hom_surjective_of_exact_of_subsingleton {M N P : ModuleCat.{0} R}
    [Subsingleton P] (f : M ⟶ N) (g : N ⟶ P)
    (hexact : LinearMap.range f.hom = LinearMap.ker g.hom) : Surjective f.hom :=
  CharClass.surjective_of_exact_of_subsingleton f.hom g.hom hexact

end ModuleCat

end K1Injectivity.CharClass
