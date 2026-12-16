/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import GubaThompson.X1Answer
public import GubaThompson.X1AnswerThompson

/-!
# Proof of the Guba Question 3.20 theorems

This file repeats the challenge's shared block byte for byte and proves the two theorems
`comparator-guba-thompson.json` selects.

* `question_3_20` and `question_3_20_common_multiple` are the two halves of
  `GroupApproximation.ThompsonOre.one_sub_x1_solution`, carried to the challenge's `F`.  On its own
  copy of presentation (1.2) the development proves that `K[F]` has no zero divisors, V. Guba's
  Theorem 3.18 for `x₀`, and that `x₁` lies in a subgroup `H` with `e : H ≃* F` and `e x₁ = x₀`,
  whose conjugates are nested.
* `toOre` is the identity from the challenge's `F` to `GroupApproximation.ThompsonOre.ThompsonF`,
  which has the same generators and relators.  `exists_solution_of_mulEquiv` and
  `exists_common_multiple_of_mulEquiv` carry solutions back along a group isomorphism, through
  `MonoidAlgebra.domCongr`.
* `question_3_20_of` and `question_3_20_common_multiple_of` prove the same statements with those
  three facts as hypotheses, from `GroupApproximation.ThompsonOre.one_sub_solution_of_nested`.
* `GubaThompson/ModelTests.lean` checks the statements on small models.

The prose of this module was written by Claude (Anthropic).
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `GubaThompson/Challenge.lean` and `GubaThompson/Solution.lean`)

set_option autoImplicit false

namespace GubaThompson

noncomputable section

/-- Guba's exponent notation `a^b = b⁻¹ab` (the survey, p. 3:6), in the free group on `x₀, x₁`. -/
def conjBy (a b : FreeGroup (Fin 2)) : FreeGroup (Fin 2) :=
  b⁻¹ * a * b

/-- The relators of presentation (1.2), `x₁^(x₀²) = x₁^(x₀x₁)` and `x₁^(x₀³) = x₁^(x₀²x₁)`, each
relation `u = v` written as `u * v⁻¹`, where `x₀ = FreeGroup.of 0` and `x₁ = FreeGroup.of 1`. -/
def thompsonRels : Set (FreeGroup (Fin 2)) :=
  {conjBy (FreeGroup.of 1) (FreeGroup.of 0 ^ 2) *
      (conjBy (FreeGroup.of 1) (FreeGroup.of 0 * FreeGroup.of 1))⁻¹,
    conjBy (FreeGroup.of 1) (FreeGroup.of 0 ^ 3) *
      (conjBy (FreeGroup.of 1) (FreeGroup.of 0 ^ 2 * FreeGroup.of 1))⁻¹}

/-- Thompson's group `F`, by presentation (1.2) of the survey. -/
abbrev ThompsonF : Type :=
  PresentedGroup thompsonRels

/-- The generator `x₀` of `F`. -/
def x0 : ThompsonF :=
  PresentedGroup.of 0

/-- The generator `x₁` of `F`. -/
def x1 : ThompsonF :=
  PresentedGroup.of 1

-- END SHARED BLOCK

/-! ## Transport along a group isomorphism -/

theorem domCongr_one_sub_of {K G G' : Type*} [CommRing K] [Group G] [Group G'] (φ : G ≃* G')
    (x : G) :
    MonoidAlgebra.domCongr K K φ (1 - MonoidAlgebra.of K G x) =
      1 - MonoidAlgebra.of K G' (φ x) := by
  rw [map_sub, map_one, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.domCongr_single]

/-- A solution of `(1 - φ x) u = φ(b) v` with `u ≠ 0 ∨ v ≠ 0` gives one of `(1 - x) u = b v`. -/
theorem exists_solution_of_mulEquiv {K G G' : Type*} [CommRing K] [Group G] [Group G']
    (φ : G ≃* G') (x : G) (b : MonoidAlgebra K G)
    (h : ∃ u v : MonoidAlgebra K G', (u ≠ 0 ∨ v ≠ 0) ∧
      (1 - MonoidAlgebra.of K G' (φ x)) * u = MonoidAlgebra.domCongr K K φ b * v) :
    ∃ u v : MonoidAlgebra K G, (u ≠ 0 ∨ v ≠ 0) ∧ (1 - MonoidAlgebra.of K G x) * u = b * v := by
  obtain ⟨u, v, huv, heq⟩ := h
  have hne : ∀ w : MonoidAlgebra K G', w ≠ 0 → (MonoidAlgebra.domCongr K K φ).symm w ≠ 0 := by
    intro w hw h0
    apply hw
    rw [← AlgEquiv.apply_symm_apply (MonoidAlgebra.domCongr K K φ) w, h0, map_zero]
  refine ⟨(MonoidAlgebra.domCongr K K φ).symm u, (MonoidAlgebra.domCongr K K φ).symm v,
    huv.imp (hne u) (hne v), ?_⟩
  apply (MonoidAlgebra.domCongr K K φ).injective
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
    domCongr_one_sub_of, heq]

/-- A solution of `(1 - φ x) u = φ(b) v` with `φ(b) v ≠ 0` gives one of `(1 - x) u = b v` with
`b v ≠ 0`. -/
theorem exists_common_multiple_of_mulEquiv {K G G' : Type*} [CommRing K] [Group G] [Group G']
    (φ : G ≃* G') (x : G) (b : MonoidAlgebra K G)
    (h : ∃ u v : MonoidAlgebra K G', MonoidAlgebra.domCongr K K φ b * v ≠ 0 ∧
      (1 - MonoidAlgebra.of K G' (φ x)) * u = MonoidAlgebra.domCongr K K φ b * v) :
    ∃ u v : MonoidAlgebra K G, b * v ≠ 0 ∧ (1 - MonoidAlgebra.of K G x) * u = b * v := by
  obtain ⟨u, v, hbv, heq⟩ := h
  refine ⟨(MonoidAlgebra.domCongr K K φ).symm u, (MonoidAlgebra.domCongr K K φ).symm v,
    fun h0 => hbv ?_, ?_⟩
  · rw [← AlgEquiv.apply_symm_apply (MonoidAlgebra.domCongr K K φ) v,
      ← map_mul (MonoidAlgebra.domCongr K K φ), h0, map_zero]
  · apply (MonoidAlgebra.domCongr K K φ).injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      domCongr_one_sub_of, heq]

/-! ## The two theorems from three facts about `F` taken as hypotheses -/

/-- **Question 3.20 from three facts about `F`**: if `K[F]` has no zero divisors, Theorem 3.18
holds for `x₀`, and `x₁` lies in a subgroup `H` with `e : H ≃* F`, `e x₁ = x₀`, whose conjugates
are nested, then for every `b ∈ K[F]` the equation `(1 - x₁) u = b v` has a solution
`(u, v) ≠ (0, 0)`. -/
theorem question_3_20_of (K : Type*) [Field K] [NoZeroDivisors (MonoidAlgebra K ThompsonF)]
    (h318 : ∀ b : MonoidAlgebra K ThompsonF, b ≠ 0 →
      ∃ v, b * v ≠ 0 ∧ ∃ u, b * v = (1 - MonoidAlgebra.of K ThompsonF x0) * u)
    (H : Subgroup ThompsonF) (hx1 : x1 ∈ H) (e : H ≃* ThompsonF) (he : e ⟨x1, hx1⟩ = x0)
    (hchain : ∀ c : ThompsonF, (∀ f ∈ H, c * f * c⁻¹ ∈ H) ∨ (∀ f ∈ H, c⁻¹ * f * c ∈ H))
    (b : MonoidAlgebra K ThompsonF) :
    ∃ u v : MonoidAlgebra K ThompsonF,
      (u ≠ 0 ∨ v ≠ 0) ∧ (1 - MonoidAlgebra.of K ThompsonF x1) * u = b * v :=
  (GroupApproximation.ThompsonOre.one_sub_solution_of_nested x0 x1 H hx1 e he h318 hchain b).1

/-- **The Ore form from three facts about `F`**: under the hypotheses of `question_3_20_of`, for
every non-zero `b ∈ K[F]` the right ideals `(1 - x₁) K[F]` and `b K[F]` meet in a non-zero
element. -/
theorem question_3_20_common_multiple_of (K : Type*) [Field K]
    [NoZeroDivisors (MonoidAlgebra K ThompsonF)]
    (h318 : ∀ b : MonoidAlgebra K ThompsonF, b ≠ 0 →
      ∃ v, b * v ≠ 0 ∧ ∃ u, b * v = (1 - MonoidAlgebra.of K ThompsonF x0) * u)
    (H : Subgroup ThompsonF) (hx1 : x1 ∈ H) (e : H ≃* ThompsonF) (he : e ⟨x1, hx1⟩ = x0)
    (hchain : ∀ c : ThompsonF, (∀ f ∈ H, c * f * c⁻¹ ∈ H) ∨ (∀ f ∈ H, c⁻¹ * f * c ∈ H))
    (b : MonoidAlgebra K ThompsonF) (hb : b ≠ 0) :
    ∃ u v : MonoidAlgebra K ThompsonF,
      b * v ≠ 0 ∧ (1 - MonoidAlgebra.of K ThompsonF x1) * u = b * v :=
  (GroupApproximation.ThompsonOre.one_sub_solution_of_nested x0 x1 H hx1 e he h318 hchain b).2 hb

/-! ## The two theorems -/

/-- The challenge's `F` is `GroupApproximation.ThompsonOre.ThompsonF`: both are presentation (1.2)
with the same generators and relators, so the identity is an isomorphism between them. -/
def toOre : ThompsonF ≃* GroupApproximation.ThompsonOre.ThompsonF :=
  MulEquiv.refl _

theorem toOre_x1 : toOre x1 = GroupApproximation.ThompsonOre.x1 :=
  rfl

/-- **Question 3.20 has a positive answer**: for every field `K` and every `b ∈ K[F]`, the
equation `(1 - x₁) u = b v` has a solution `(u, v) ≠ (0, 0)`. -/
theorem question_3_20 (K : Type*) [Field K] (b : MonoidAlgebra K ThompsonF) :
    ∃ u v : MonoidAlgebra K ThompsonF,
      (u ≠ 0 ∨ v ≠ 0) ∧ (1 - MonoidAlgebra.of K ThompsonF x1) * u = b * v := by
  refine exists_solution_of_mulEquiv toOre x1 b ?_
  rw [toOre_x1]
  exact (GroupApproximation.ThompsonOre.one_sub_x1_solution
    (MonoidAlgebra.domCongr K K toOre b)).1

/-- **The Ore form**: for every non-zero `b ∈ K[F]` the right ideals `(1 - x₁) K[F]` and
`b K[F]` meet in a non-zero element. -/
theorem question_3_20_common_multiple (K : Type*) [Field K]
    (b : MonoidAlgebra K ThompsonF) (hb : b ≠ 0) :
    ∃ u v : MonoidAlgebra K ThompsonF,
      b * v ≠ 0 ∧ (1 - MonoidAlgebra.of K ThompsonF x1) * u = b * v := by
  refine exists_common_multiple_of_mulEquiv toOre x1 b ?_
  rw [toOre_x1]
  have hb' : MonoidAlgebra.domCongr K K toOre b ≠ 0 := fun h0 =>
    hb ((MonoidAlgebra.domCongr K K toOre).injective
      (h0.trans (map_zero (MonoidAlgebra.domCongr K K toOre)).symm))
  exact (GroupApproximation.ThompsonOre.one_sub_x1_solution
    (MonoidAlgebra.domCongr K K toOre b)).2 hb'

end

end GubaThompson
