/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # C⋆-simplicity -/

@[expose] public section

namespace K1Injectivity

universe u v

section Closure

variable {R : Type u} [TopologicalSpace R] [Ring R] [IsTopologicalRing R]

/-- **The closure of a two-sided ideal is two-sided.**  `Ideal.closure` records only that the
closure is a left ideal, because that is all `Submodule` sees; right absorption is the mirror
argument.

Two things have to be said by hand.  `map_mem_closure` must solve `f x =?= a * b` and takes the
first-order solution `f := (a * ·)`, `x := b`, which is the wrong splitting here, so the
multiplier is pinned with `(f := fun x => x * b)`.  And the continuity is
`continuous_mul_const`, not the `mulRight_continuous` that `Ideal.closure`'s own proof mirrors:
that name is a deprecated alias at this pin, and deprecation is an error under
`-DwarningAsError=true`. -/
instance isTwoSided_closure (I : Ideal R) [I.IsTwoSided] : I.closure.IsTwoSided := by
  constructor
  intro a b ha
  have ha' : a ∈ closure (I : Set R) := by
    rw [← Ideal.coe_closure]
    exact ha
  have hmaps : Set.MapsTo (fun x : R => x * b) (I : Set R) (I : Set R) :=
    fun _ hy => I.mul_mem_right b hy
  have hmem := map_mem_closure (f := fun x : R => x * b) (continuous_mul_const b) ha' hmaps
  rw [← Ideal.coe_closure] at hmem
  exact hmem

end Closure

section Def

variable (A : Type u) [CStarAlgebra A]

/-- **C⋆-simplicity**: every closed two-sided ideal is `⊥` or `⊤`.

This is the predicate STW Problem LIX quantifies over.  It is *not* Mathlib's `IsSimpleRing`,
which asks the same of every two-sided ideal, closed or not; for a unital C⋆-algebra the two agree
(`isSimpleCStar_iff_isSimpleRing`), but the endpoint should say what was asked. -/
def IsSimpleCStar : Prop :=
  ∀ I : Ideal A, I.IsTwoSided → IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

end Def

/-- **C⋆-simplicity and ring simplicity agree for a unital C⋆-algebra.**

`←` is trivial: a closed two-sided ideal is in particular a two-sided ideal.

`→` is the Banach-algebra argument.  Let `J` be a two-sided ideal with `J ≠ ⊤`.  Then `J` contains
no unit, so `(J : Set A) ⊆ nonunits A`; the latter is closed, so `closure J ⊆ nonunits A` and in
particular `1 ∉ closure J`, i.e. `J.closure ≠ ⊤` (Mathlib packages exactly this as
`Ideal.closure_ne_top`).  Now `J.closure` is a *closed two-sided* ideal, so C⋆-simplicity makes it
`⊥`, and `J ≤ J.closure` forces `J = ⊥`. -/
theorem isSimpleCStar_iff_isSimpleRing (A : Type u) [CStarAlgebra A] [Nontrivial A] :
    IsSimpleCStar A ↔ IsSimpleRing A := by
  constructor
  · intro h
    refine IsSimpleRing.of_eq_bot_or_eq_top fun J => ?_
    by_cases hJ : J.asIdeal = ⊤
    · right
      refine eq_top_iff.mpr ?_
      rw [SetLike.le_def]
      intro x _
      have hx : x ∈ J.asIdeal := hJ ▸ Submodule.mem_top
      exact TwoSidedIdeal.mem_asIdeal.mp hx
    · left
      have hne : J.asIdeal.closure ≠ ⊤ := J.asIdeal.closure_ne_top hJ
      have hclosed : IsClosed ((J.asIdeal.closure : Ideal A) : Set A) := isClosed_closure
      rcases h J.asIdeal.closure inferInstance hclosed with hbot | htop
      · refine eq_bot_iff.mpr ?_
        rw [SetLike.le_def]
        intro x hx
        have hx' : x ∈ J.asIdeal.closure :=
          subset_closure (TwoSidedIdeal.mem_asIdeal.mpr hx)
        have hzero : x = 0 := Ideal.mem_bot.mp (hbot ▸ hx')
        simpa using hzero
      · exact absurd htop hne
  · intro h I hI _
    have := hI
    rcases eq_bot_or_eq_top I.toTwoSided with h' | h'
    · left
      rw [← Ideal.asIdeal_toTwoSided I, h', TwoSidedIdeal.bot_asIdeal]
    · right
      rw [← Ideal.asIdeal_toTwoSided I, h', TwoSidedIdeal.top_asIdeal]

end K1Injectivity
