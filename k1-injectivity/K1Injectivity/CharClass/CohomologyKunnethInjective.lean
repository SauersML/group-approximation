/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyDegreeZero
public import K1Injectivity.CharClass.CohomologyKunnethMap
public import K1Injectivity.CharClass.CohomologyKunnethZero

/-! # The Künneth map with a sphere factor is injective -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace KnHemi

/-- The chain of sphere classes: the generator of `H⁰(S⁰; F₂)` and its iterated
suspensions. -/
def sphereGen : (n : ℕ) → Hmod2 (TopCat.of (Sphere n)) n
  | 0 => zeroGen
  | n + 1 => sphereNext n (sphereGen n)

theorem knGen_sphereGen (n : ℕ) : KnGen n (sphereGen n) := by
  induction n with
  | zero => exact knGen_zeroGen
  | succ k ih =>
    refine knGen_of_injective (k + 1) (by omega) (sphereGen (k + 1)) ?_
    intro Y _ m v hv
    exact injective_sphereNext k (sphereGen k) ih Y m v hv

/-- **The inductive predicate forces the class to be nonzero.**  Otherwise it would
say that the unit class of a point vanishes. -/
theorem ne_zero_of_knGen (n : ℕ) (t : Hmod2 (TopCat.of (Sphere n)) n) (h : KnGen n t) :
    t ≠ 0 := by
  intro ht
  have : Nonempty ↥(TopCat.of Unit) := ⟨()⟩
  have hzero : cup (pull (knPrS Unit n) n t)
      (pull (knPrY Unit n) 0 (one (TopCat.of Unit)))
      = pull (knPrY Unit n) (n + 0) 0 := by
    rw [ht, pull_zero, zero_cup, pull_zero]
  exact one_ne_zero_cohZero (TopCat.of Unit)
    (h Unit 0 (one (TopCat.of Unit)) 0 hzero)

/-- In `H^n(S^n; F₂)`, `n ≥ 1`, there is exactly one nonzero class. -/
theorem sphere_coh_top_eq_of_ne_zero (n : ℕ) (hn : 1 ≤ n)
    (a : Hmod2 (TopCat.of (Sphere n)) n) (ha : a ≠ 0) : a = sphereTopClass n hn := by
  have hz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hne : (sphereTopEquiv n hn) a ≠ 0 := by
    intro h0
    refine ha ?_
    have hb := (sphereTopEquiv n hn).symm_apply_apply a
    rw [h0, map_zero] at hb
    exact hb.symm
  rw [sphere_coh_top_eq_smul n hn a, hz _ hne, one_smul]

/-- The chain reaches the mod-2 fundamental class. -/
theorem sphereGen_eq_top (n : ℕ) (hn : 1 ≤ n) : sphereGen n = sphereTopClass n hn :=
  sphere_coh_top_eq_of_ne_zero n hn (sphereGen n)
    (ne_zero_of_knGen n (sphereGen n) (knGen_sphereGen n))

/-- **The second component of the Künneth map with a sphere factor is injective.** -/
theorem kunnethSecondInjective (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    KunnethSecondInjective Y n := by
  intro hn m v hv
  refine knGen_sphereGen n Y m v 0 ?_
  rw [sphereGen_eq_top n hn, pull_zero]
  exact hv

end KnHemi

end

end K1Injectivity.CharClass
