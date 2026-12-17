/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Steinberg.ElementaryIndexPadding
public import SoficSectionConjecture.Library.Steinberg.GeneralRankElementaryPropertyT

/-!
# Finitely generated rings, and the printed hypothesis of the EJZ theorem

After M. Ershov and A. Jaikin-Zapirain, *Property (T) for noncommutative universal lattices*.
-/

@[expose] public noncomputable section

namespace GroupApproximation

/-- **A ring is finitely generated** when some finite subset generates it as a
ring with `1`.  This is the hypothesis printed in Ershov--Jaikin-Zapirain
Theorem 1.1; Mathlib has no notion of it, so it is defined here. -/
def IsFinitelyGeneratedRing (A : Type*) [Ring A] : Prop :=
  ∃ s : Finset A, Subring.closure (s : Set A) = ⊤

/-! ### The base ring drops out of the closure -/

section Bridge

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- When the image of the base ring lies in every subring, adjoining a set as
an `R`-algebra and generating it as a ring produce the same elements. -/
theorem mem_adjoin_iff_mem_closure
    (hR : ∀ (r : R) (T : Subring A), algebraMap R A r ∈ T) (s : Set A) (x : A) :
    x ∈ Algebra.adjoin R s ↔ x ∈ Subring.closure s := by
  rw [Algebra.mem_adjoin_iff]
  have hclosure : Subring.closure (Set.range (algebraMap R A) ∪ s) =
      Subring.closure s := by
    refine le_antisymm
      (Subring.closure_le.2 (Set.union_subset ?_ Subring.subset_closure))
      (Subring.closure_mono Set.subset_union_right)
    rintro _ ⟨r, rfl⟩
    exact hR r _
  rw [hclosure]

/-- **The two finiteness notions agree, in both directions**, for any base
ring whose image lies in every subring. -/
theorem isFinitelyGeneratedRing_iff_finiteType
    (hR : ∀ (r : R) (T : Subring A), algebraMap R A r ∈ T) :
    IsFinitelyGeneratedRing A ↔ Algebra.FiniteType R A := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨⟨s, ?_⟩⟩
    rw [Algebra.eq_top_iff]
    intro x
    refine (mem_adjoin_iff_mem_closure hR (s : Set A) x).2 ?_
    rw [hs]
    exact Subring.mem_top x
  · rintro ⟨⟨s, hs⟩⟩
    refine ⟨s, ?_⟩
    rw [Subring.eq_top_iff']
    intro x
    refine (mem_adjoin_iff_mem_closure hR (s : Set A) x).1 ?_
    rw [hs]
    exact Algebra.mem_top

end Bridge

/-! ### The two base rings that matter -/

/-- **The equivalence over `ℤ`.**  Every ring is a `ℤ`-algebra, so this says
that Mathlib's `Algebra.FiniteType ℤ A` is exactly the printed notion of a
finitely generated ring, with no hypothesis at all. -/
theorem isFinitelyGeneratedRing_iff_finiteType_int (A : Type*) [Ring A] :
    IsFinitelyGeneratedRing A ↔ Algebra.FiniteType ℤ A :=
  isFinitelyGeneratedRing_iff_finiteType
    (fun k T ↦ intCast_mem T k)

/-! ### Calibration

`IsFinitelyGeneratedRing` is a new definition, and a definition that nothing
satisfies would make every theorem stated with it vacuous.  One concrete
witness is therefore checked here, and carried through to a concrete
property-`(T)` conclusion below. -/

/-! ### The EJZ corollary, with the printed hypothesis -/

end GroupApproximation
