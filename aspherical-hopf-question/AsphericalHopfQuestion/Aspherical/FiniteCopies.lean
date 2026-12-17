/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.SingularChains

/-!
# Finitely many copies of a space

`isZero_homology_prod_finite`: if the homology of `X` vanishes in one positive degree, then so does that of
`X × F` for each finite discrete space `F`.

A simplex of `X × F` is connected, so it lies in one copy `X × {f}`.  So a chain of `X × F` is the sum of
its parts in the copies, and the boundary respects these parts.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory.Limits
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ZeroHomology

noncomputable section

variable {X F : Type} [TopologicalSpace X] [TopologicalSpace F] {n : ℕ}

/-- The copy of `X` in which a simplex of `X × F` lies: the one of its first corner. -/
def copyOf (σ : C(Simp n, X × F)) : F := (σ ⟨_, single_mem_stdSimplex ℝ 0⟩).2

theorem snd_eq_copyOf [DiscreteTopology F] (σ : C(Simp n, X × F)) (u : Simp n) :
    (σ u).2 = copyOf σ := by
  haveI : PreconnectedSpace (Simp n) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  exact PreconnectedSpace.constant inferInstance (f := fun u ↦ (σ u).2)
    (continuous_snd.comp σ.continuous)

/-- The inclusion of the copy `f`. -/
def inCopy (f : F) : C(X, X × F) := (ContinuousMap.id X).prodMk (ContinuousMap.const X f)

open Classical in
/-- The part of a chain that lies in the copy `f`, as a chain of `X`. -/
def part (n : ℕ) (f : F) : Chain n (X × F) →ₗ[ℤ] Chain n X :=
  Finsupp.linearCombination ℤ fun σ ↦
    if copyOf σ = f then (Finsupp.single (ContinuousMap.fst.comp σ) 1 : Chain n X) else 0

theorem part_single_of_eq (σ : C(Simp n, X × F)) (m : ℤ) :
    part n (copyOf σ) (Finsupp.single σ m) =
      (Finsupp.single (ContinuousMap.fst.comp σ) m : Chain n X) := by
  rw [part, Finsupp.linearCombination_single, if_pos rfl, Finsupp.smul_single_one]

theorem part_single_of_ne {f : F} {σ : C(Simp n, X × F)} (h : copyOf σ ≠ f) (m : ℤ) :
    part n f (Finsupp.single σ m) = 0 := by
  rw [part, Finsupp.linearCombination_single, if_neg h, smul_zero]

theorem copyOf_face [DiscreteTopology F] (w : C(Simp (n + 1), X × F)) (i : Fin (n + 2)) :
    copyOf (face i w) = copyOf w := snd_eq_copyOf w _

/-- The boundary respects the parts. -/
theorem part_bdry [DiscreteTopology F] (f : F) (c : Chain (n + 1) (X × F)) :
    part n f (bdry n c) = bdry n (part (n + 1) f c) := by
  have h : ((part (X := X) n f).comp (bdry n)).toAddMonoidHom =
      ((bdry n).comp (part (X := X) (n + 1) f)).toAddMonoidHom := by
    refine Chain.addHom_ext fun w ↦ ?_
    change part n f (bdry n (Finsupp.single w 1)) = bdry n (part (n + 1) f (Finsupp.single w 1))
    rw [bdry_single, bdryOne, map_sum]
    by_cases hw : copyOf w = f
    · subst hw
      rw [part_single_of_eq, bdry_single, bdryOne]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := part_single_of_eq (face i w) ((-1 : ℤ) ^ (i : ℕ))
      rw [copyOf_face] at h1
      exact h1
    · rw [part_single_of_ne hw, map_zero]
      exact Finset.sum_eq_zero fun i _ ↦ part_single_of_ne (by rwa [copyOf_face]) _
  exact DFunLike.congr_fun h c

/-- A chain is the sum of its parts. -/
theorem sum_part [DiscreteTopology F] [Fintype F] (c : Chain n (X × F)) :
    ∑ f, pushChain n (inCopy f) (part n f c) = c := by
  have h : (∑ f : F, (pushChain n (inCopy (X := X) f)).comp (part n f)).toAddMonoidHom =
      AddMonoidHom.id (Chain n (X × F)) := by
    refine Chain.addHom_ext fun σ ↦ ?_
    change (∑ f : F, (pushChain n (inCopy f)).comp (part n f)) (Finsupp.single σ 1) =
      Finsupp.single σ 1
    rw [LinearMap.sum_apply, Finset.sum_eq_single (copyOf σ)]
    · rw [LinearMap.comp_apply, part_single_of_eq, pushChain_single]
      exact congrArg (fun τ ↦ (Finsupp.single τ 1 : Chain n (X × F)))
        (ContinuousMap.ext fun u ↦ Prod.ext rfl (snd_eq_copyOf σ u).symm)
    · intro f _ hf
      rw [LinearMap.comp_apply, part_single_of_ne hf.symm, map_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have h1 := DFunLike.congr_fun h c
  change (∑ f : F, (pushChain n (inCopy f)).comp (part n f)) c = c at h1
  rwa [LinearMap.sum_apply] at h1

/-- **Finitely many copies.**  If the homology of `X` vanishes in one positive degree, then so does that
of `X × F` for each finite discrete space `F`. -/
theorem isZero_homology_prod_finite [DiscreteTopology F] [Finite F] (i : ℕ) (hi : 0 < i)
    (h : IsZero (Homology i X)) : IsZero (Homology i (X × F)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [isZero_homology_iff] at h ⊢
  intro c hc
  cases nonempty_fintype F
  have h1 : ∀ f : F, ∃ b, bdry (n + 1) b = part (n + 1) f c := fun f ↦
    h _ (by rw [← part_bdry, hc, map_zero])
  choose b hb using h1
  refine ⟨∑ f, pushChain (n + 2) (inCopy f) (b f), ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun f _ ↦ ?_) (sum_part c)
  rw [← pushChain_bdry, hb]

end

end AsphericalHopfQuestion.Aspherical
