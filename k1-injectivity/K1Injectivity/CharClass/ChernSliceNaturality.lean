/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernTotalRing
public import K1Injectivity.CharClass.CohomologyDegreeZero
public import K1Injectivity.CharClass.CohomologyLHRingData
public import K1Injectivity.CharClass.CohomologyParitySlice
public import K1Injectivity.CharClass.LerayHirschCompact

/-! # Naturality of the mod-2 Chern classes, and the slice -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory
open K1Injectivity.CharClass.Bundle
open K1Injectivity.CharClass.LHCast

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 1. Naturality is a square of algebras -/

section Algebraic

variable {X P X' P' : TopCat.{0}}

/-- **Naturality of the mod-2 Chern classes, at the level of the algebra.**

`f` is the map of base rings and `g` the map of total rings.  The three
hypotheses say that `g` covers `f` over the two projections, that `g` carries the
tautological class to the tautological class, and that the ranks agree.  Nothing
else is used: the Chern classes are the coefficients of the unique monic relation
of the given degree satisfied by the generator, so the image of the relation is a
relation of the right degree for the new generator, and uniqueness identifies it
with the new relation. -/
theorem chern_map_of_square [Nonempty X] [Nonempty X']
    (D : LerayHirschData X P) (D' : LerayHirschData X' P')
    (f : TotalH X →+* TotalH X') (g : TotalH P →+* TotalH P')
    (hsq : ∀ a : TotalH X, g (TotalH.map D.proj a) = TotalH.map D'.proj (f a))
    (hgen : g (TotalH.of P 2 D.taut) = TotalH.of P' 2 D'.taut)
    (hdim : D'.rank = D.rank) (k : ℕ) :
    D'.chern k = f (D.chern k) := by
  let := D.algebra
  let := D'.algebra
  have hsquare : (algebraMap (TotalH X') (TotalH P')).comp f
      = g.comp (algebraMap (TotalH X) (TotalH P)) := RingHom.ext fun a => (hsq a).symm
  have hz : Polynomial.aeval (TotalH.of P 2 D.taut) D.chernPolynomial = 0 :=
    D.aeval_taut_chernPolynomial
  refine chernClass_map D.powerBasis D'.powerBasis f hdim ?_ k
  have hmap := Polynomial.map_aeval_eq_aeval_map hsquare D.chernPolynomial
    (TotalH.of P 2 D.taut)
  rw [hz, map_zero, hgen] at hmap
  exact hmap.symm

end Algebraic

/-! ## 2. The square a base change produces -/

section Comap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The projective bundles commute with a base change.**  In the projection
model `P(f^*E)` is literally the set of pairs `(y, ρ)` with `ρ` under `E (f y)`,
so both composites send `(y, ρ)` to `f y`. -/
theorem projComap_square (f : C(Y, X)) (q : Bundle X ι) :
    cmap (projComap f q) ≫ projMapOf q = projMapOf (comap f q) ≫ cmap f := by
  apply TopCat.Hom.ext
  ext z
  rfl

/-- **The tautological class is natural.** -/
theorem tautEulerOf_comap (f : C(Y, X)) (q : Bundle X ι) :
    pull (cmap (projComap f q)) 2 (tautEulerOf q) = tautEulerOf (comap f q) :=
  (eulerOfBundle_comap (show 1 ≤ 1 + tautCardOf ι by omega)
    (pushforward (tautEmbOf ι) (tautEmbOf_injective ι) (tautLine q))
    (CPn.trace_pushforward_one (tautEmbOf ι) (tautEmbOf_injective ι) (tautLine q)
      (trace_tautLine q))
    (projComap f q)).symm

/-- **Naturality of the mod-2 Chern classes.**  Over compact non-empty bases, the
Chern classes of the base change are the pullbacks of the Chern classes. -/
theorem chern_comap [CompactSpace X] [Nonempty X] [CompactSpace Y] [Nonempty Y]
    (f : C(Y, X)) (q : Bundle X ι) (s : ℕ) (hs : ∀ x, q.rank x = s) (hs1 : 1 ≤ s)
    (k : ℕ) :
    (lerayHirschData_of_graded
        (lerayHirschGraded_compact (comap f q) s (fun y => hs (f y)) hs1)).chern k
      = TotalH.map (cmap f)
          ((lerayHirschData_of_graded
            (lerayHirschGraded_compact q s hs hs1)).chern k) := by
  have : Nonempty (TopCat.of X) := ‹Nonempty X›
  have : Nonempty (TopCat.of Y) := ‹Nonempty Y›
  refine chern_map_of_square _ _ (TotalH.map (cmap f))
    (TotalH.map (cmap (projComap f q))) (fun a => ?_) ?_ rfl k
  · show TotalH.map (cmap (projComap f q)) (TotalH.map (projMapOf q) a)
      = TotalH.map (projMapOf (comap f q)) (TotalH.map (cmap f) a)
    rw [← Wu.totalH_map_comp, ← Wu.totalH_map_comp, projComap_square]
  · show TotalH.map (cmap (projComap f q))
        (TotalH.of (TopCat.of (Proj q)) 2 (tautEulerOf q))
      = TotalH.of (TopCat.of (Proj (comap f q))) 2 (tautEulerOf (comap f q))
    rw [TotalH.map_of, tautEulerOf_comap]

end Comap

/-! ## 3. The degreewise classes -/

section Degreewise

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The mod-2 Chern classes in their own degrees**, for a bundle of constant
rank `s ≥ 1` over a compact non-empty base. -/
def chernOf (q : Bundle X ι) (s : ℕ) (hs : ∀ x, q.rank x = s) (hs1 : 1 ≤ s)
    (k : ℕ) : Hmod2 (TopCat.of X) (2 * k) :=
  TotalH.component (TopCat.of X) (2 * k)
    ((lerayHirschData_of_graded (lerayHirschGraded_compact q s hs hs1)).chern k)

end Degreewise

/-! ## 4. The slice -/

section Slice

/-- The concrete sphere model is non-empty; the unit sphere of a non-trivial
normed space always is. -/
instance nonemptySphere (n : ℕ) :
    Nonempty (Singular.Sphere n) :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

end Slice

end

end LH
end CharClass
end K1Injectivity
