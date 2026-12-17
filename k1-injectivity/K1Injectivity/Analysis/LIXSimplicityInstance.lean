/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXLimitCompletion
public import K1Injectivity.Analysis.LIXSimplicity

/-! # The simplicity input of the LIX tower, bundled -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity

namespace LIX

universe u v

/-! ### Transport along a ⋆-homomorphism -/

section Transport

variable {A : Type u} {C : Type v} [CStarAlgebra A] [CStarAlgebra C]

/-- **Fullness travels along a unital ⋆-homomorphism.**  If `a` is full in `C` and every value of
`f` lies in the subalgebra `T`, then `f a` is full in `T`: apply `f` to the finite sums, which it
preserves, and use that a ⋆-homomorphism of C⋆-algebras is contractive. -/
theorem isFullIn_of_isFull_map (f : C →⋆ₐ[ℂ] A) {T : StarSubalgebra ℂ A}
    (hT : ∀ c : C, f c ∈ T) {a : C} (h : IsFull a) : IsFullIn T (f a) := by
  intro ε hε
  obtain ⟨n, x, y, hxy⟩ := h ε hε
  refine ⟨n, fun i => f (x i), fun i => f (y i), fun i => hT _, fun i => hT _, ?_⟩
  have hmap : (1 : A) - ∑ i, f (x i) * f a * f (y i) = f (1 - ∑ i, x i * a * y i) := by
    rw [map_sub, map_one, map_sum]
    simp only [map_mul]
  rw [hmap]
  exact lt_of_le_of_lt (NonUnitalStarAlgHom.norm_apply_le f _) hxy

end Transport

/-! ### The bundled hypothesis -/

/-- **The data a stagewise-full tower supplies.**

`stage i` is the image of the `i`-th finite stage in the limit, as a closed ⋆-subalgebra; the
stages increase, their union is dense, and every nonzero positive element of a stage becomes full
in some later stage.  For the LIX tower `stage i = (ι i).range`, `isClosed_stage` is
`isClosed_range` and `full_stage` is `isFullIn_of_isFull_map` applied to the fullness of the
point-evaluation summand.

The order instances are those of the ambient algebra; the conclusion of
`StagewiseFullTower.isSimpleCStar` mentions none, so the endpoint can install
`CStarAlgebra.spectralOrder` locally and still get its order-free `IsSimpleCStar`. -/
structure StagewiseFullTower (A : Type u) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] where
  /-- The stages, as closed unital ⋆-subalgebras of the limit. -/
  stage : ℕ → StarSubalgebra ℂ A
  /-- Each stage is closed, which is what makes it a C⋆-algebra in its own right. -/
  isClosed_stage : ∀ i, IsClosed (stage i : Set A)
  /-- The stages increase. -/
  mono_stage : Monotone stage
  /-- Their union is dense: the algebra is the closure of the union of its stages. -/
  dense_stage : Dense (⋃ i, (stage i : Set A))
  /-- Every nonzero positive element of a stage becomes full in a later stage. -/
  full_stage : ∀ (k : ℕ) (a : A), a ∈ stage k → 0 ≤ a → a ≠ 0 →
    ∃ j, k ≤ j ∧ IsFullIn (stage j) a

/-- **A stagewise-full tower has a simple limit.**  This is `isSimpleCStar_of_stagewise_full` with
the hypotheses read off the structure. -/
theorem StagewiseFullTower.isSimpleCStar {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (T : StagewiseFullTower A) : IsSimpleCStar A :=
  isSimpleCStar_of_stagewise_full T.isClosed_stage T.mono_stage T.dense_stage T.full_stage

/-! ### The positivity-free variant -/

/-- `StagewiseFullTower` from fullness of every nonzero element of a stage, with no order on the
stages.  See the section note for why both this and `stagewiseFullTower` exist. -/
noncomputable def CStarTower.stagewiseFullTowerOfNeZero {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
    (T : CStarTower A) [PartialOrder T.Limit] [StarOrderedRing T.Limit]
    (hfull : ∀ (k : ℕ) (a : A k), a ≠ 0 → ∃ j, k ≤ j ∧ IsFull (T.climb j k a)) :
    StagewiseFullTower T.Limit where
  stage := T.stage
  isClosed_stage := T.isClosed_stage
  mono_stage := T.stage_mono
  dense_stage := T.dense_iUnion_stage
  full_stage := by
    intro k x hxk _ hxne
    obtain ⟨a, rfl⟩ := T.mem_stage_iff.mp hxk
    have hane : a ≠ 0 := by
      intro h
      apply hxne
      rw [h, map_zero]
    obtain ⟨j, hkj, hfullj⟩ := hfull k a hane
    refine ⟨j, hkj, ?_⟩
    have hpush := isFullIn_of_isFull_map (T.limIota j) (fun c => T.limIota_mem_stage j c) hfullj
    rwa [T.limIota_climb hkj] at hpush

/-- **`IsSimpleCStar` for the limit, from fullness of every nonzero element of a stage.**  The
positivity-free entry point: the finite stages carry no order. -/
theorem CStarTower.isSimpleCStar_limit_of_ne_zero {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
    (T : CStarTower A) [PartialOrder T.Limit] [StarOrderedRing T.Limit] [Nontrivial T.Limit]
    (hfull : ∀ (k : ℕ) (a : A k), a ≠ 0 → ∃ j, k ≤ j ∧ IsFull (T.climb j k a)) :
    IsSimpleCStar T.Limit :=
  (T.stagewiseFullTowerOfNeZero hfull).isSimpleCStar

end LIX

end K1Injectivity
