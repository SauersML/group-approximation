/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BelegradekQuestion82.Solution
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is
known, one where it holds and one where it fails. Nothing here is part of the
compared statement.

One test is not in this file: a group that *is* acylindrically hyperbolic. For the free group of
rank two this is proved, for the same definitions, on the main branch of the repository, as
`isAcylindricallyHyperbolic_freeGroup` in `GroupApproximation/MonodShalom/Comparison.lean`. It needs
the Cayley graph as a geodesic space, which is too long for this package.
-/

set_option autoImplicit false

namespace BelegradekQuestion82

open Filter

/-! ## Cochains -/

/-- The function `g ↦ δ_g` is a bounded cochain. -/
example (𝕜 G : Type*) [RCLike 𝕜] [Group G] [DecidableEq G] :
    IsBoundedCochain 𝕜 fun g : Fin 1 → G => (lp.single 2 (g 0) 1 : lp (fun _ : G => 𝕜) 2) := by
  refine ⟨fun k g y => ?_, 1, fun g => ?_⟩
  · change (lp.single 2 (k * g 0) 1 : lp (fun _ : G => 𝕜) 2) (k * y) = _
    rw [← leftReg_single, leftReg_apply, inv_mul_cancel_left]
  · rw [lp.norm_single (by norm_num), norm_one]

/-- The constant function `g ↦ δ_1` is not equivariant. -/
example (𝕜 G : Type*) [RCLike 𝕜] [Group G] [DecidableEq G] [Nontrivial G] :
    ¬ IsBoundedCochain 𝕜 fun _ : Fin 1 → G => (lp.single 2 1 1 : lp (fun _ : G => 𝕜) 2) := by
  intro h
  obtain ⟨k, hk⟩ := exists_ne (1 : G)
  have h1 : (lp.single 2 1 1 : lp (fun _ : G => 𝕜) 2) (k * 1) =
      (lp.single 2 1 1 : lp (fun _ : G => 𝕜) 2) 1 := h.equivariant k (fun _ => 1) 1
  rw [mul_one] at h1
  exact zero_ne_one (((lp.single_apply_ne (E := fun _ : G => 𝕜) 2 1 1 hk).symm.trans h1).trans
    (lp.single_apply_self (E := fun _ : G => 𝕜) 2 1 1))

/-- The coboundary of a function of one variable is a difference. -/
example (G V : Type*) [Group G] [AddCommGroup V] (f : (Fin 1 → G) → V) (x y : G) :
    coboundary f ![x, y] = f ![y] - f ![x] := by
  have e₀ : (fun j => (![x, y] : Fin 2 → G) ((0 : Fin 2).succAbove j)) = ![y] := by
    funext i
    fin_cases i
    rfl
  have e₁ : (fun j => (![x, y] : Fin 2 → G) ((1 : Fin 2).succAbove j)) = ![x] := by
    funext i
    fin_cases i
    rfl
  rw [coboundary, Fin.sum_univ_two, e₀, e₁]
  simp [sub_eq_add_neg]

/-- The coboundary of a constant function of two variables is this constant, so not zero in general. -/
example (G V : Type*) [Group G] [AddCommGroup V] (v : V) :
    coboundary (fun _ : Fin 2 → G => v) = fun _ => v := by
  funext g
  rw [coboundary, Fin.sum_univ_three]
  simp

/-- Some group is in the class `C_reg`. -/
example : ∃ (G : Type) (_ : Group G), InCreg ℝ G := by
  obtain ⟨G, i, h, -⟩ := main_result
  exact ⟨G, i, h⟩

/-- The trivial group is not in the class `C_reg`. -/
example (𝕜 G : Type*) [RCLike 𝕜] [Group G] [Subsingleton G] : ¬ InCreg 𝕜 G := by
  rintro ⟨-, f, hf, -, hne⟩
  obtain ⟨C, hC⟩ := hf.bounded
  refine hne (fun _ => f 1) ⟨fun k g y => by rw [Subsingleton.elim (k * y) y], C, fun _ => hC _⟩ ?_
  funext g
  rw [coboundary, Fin.sum_univ_three, Subsingleton.elim g 1]
  simp

/-! ## Hyperbolic spaces -/

/-- On the real line the Gromov product of `3` and `5`, seen from `0`, is `3`. -/
example : gromovProduct (0 : ℝ) 3 5 = 3 := by
  norm_num [gromovProduct, Real.dist_eq]

/-- The Gromov product of `3` and `-5`, seen from `0`, is `0`. -/
example : gromovProduct (0 : ℝ) 3 (-5) = 0 := by
  norm_num [gromovProduct, Real.dist_eq]

/-- The real line is a Gromov hyperbolic space. -/
theorem isGromovHyperbolic_real : IsGromovHyperbolic ℝ where
  geodesic x y := by
    rcases le_total x y with h | h
    · refine ⟨fun t => x + t, add_zero x, ?_, fun s _ t _ => ?_⟩
      · change x + dist x y = y
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
        ring
      · change dist (x + s) (x + t) = |s - t|
        rw [Real.dist_eq, add_sub_add_left_eq_sub]
    · refine ⟨fun t => x - t, sub_zero x, ?_, fun s _ t _ => ?_⟩
      · change x - dist x y = y
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
        ring
      · change dist (x - s) (x - t) = |s - t|
        rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
  hyperbolic := by
    refine ⟨0, fun w x y z => ?_⟩
    have h1 := min_le_left (gromovProduct w x y) (gromovProduct w y z)
    have h2 := min_le_right (gromovProduct w x y) (gromovProduct w y z)
    generalize min (gromovProduct w x y) (gromovProduct w y z) = m at h1 h2 ⊢
    simp only [gromovProduct, Real.dist_eq] at h1 h2 ⊢
    rcases abs_cases (x - w) with ⟨e₁, _⟩ | ⟨e₁, _⟩ <;>
    rcases abs_cases (y - w) with ⟨e₂, _⟩ | ⟨e₂, _⟩ <;>
    rcases abs_cases (z - w) with ⟨e₃, _⟩ | ⟨e₃, _⟩ <;>
    rcases abs_cases (x - y) with ⟨e₄, _⟩ | ⟨e₄, _⟩ <;>
    rcases abs_cases (y - z) with ⟨e₅, _⟩ | ⟨e₅, _⟩ <;>
    rcases abs_cases (x - z) with ⟨e₆, _⟩ | ⟨e₆, _⟩ <;>
    linarith

/-- The integers are not: there is no segment from `0` to `1`. -/
example : ¬ IsGromovHyperbolic ℤ := by
  intro h
  obtain ⟨γ, -, -, hγ⟩ := h.geodesic 0 1
  have h1 := hγ 0 ⟨le_rfl, dist_nonneg⟩ (1 / 2) ⟨by norm_num, by rw [Int.dist_eq]; norm_num⟩
  rw [Int.dist_eq, abs_sub_comm (0 : ℝ), sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  have h2 : ((2 * |γ 0 - γ (1 / 2)| : ℤ) : ℝ) = 1 := by
    push_cast
    rw [h1]
    norm_num
  have h3 : 2 * |γ 0 - γ (1 / 2)| = 1 := by exact_mod_cast h2
  generalize |γ 0 - γ (1 / 2)| = m at h3
  omega

/-! ## The boundary and limit sets -/

/-- The sequence `0, 1, 2, …` converges to infinity in the real line. -/
theorem convergesToInfinity_nat : ConvergesToInfinity fun n : ℕ => (n : ℝ) := by
  intro w
  refine tendsto_atTop_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (M + |w|)
  refine ⟨(N, N), fun p hp => ?_⟩
  have h1 : (N : ℝ) ≤ p.1 := Nat.cast_le.2 hp.1
  have h2 : (N : ℝ) ≤ p.2 := Nat.cast_le.2 hp.2
  have h3 := le_abs_self w
  have h4 := le_abs_self ((p.1 : ℝ) - w)
  have h5 := le_abs_self ((p.2 : ℝ) - w)
  simp only [gromovProduct, Real.dist_eq]
  rcases abs_cases ((p.1 : ℝ) - p.2) with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith

/-- A constant sequence does not. -/
example : ¬ ConvergesToInfinity fun _ : ℕ => (0 : ℝ) := by
  intro h
  obtain ⟨p, hp⟩ := ((h 0).eventually_ge_atTop 1).exists
  norm_num [gromovProduct] at hp

/-- The boundary of the real line is not empty. -/
example : Nonempty (GromovBoundary ℝ) :=
  ⟨Quot.mk _ ⟨_, convergesToInfinity_nat⟩⟩

/-- The boundary of a point is empty. -/
example : IsEmpty (GromovBoundary PUnit) := by
  refine ⟨fun ξ => ?_⟩
  obtain ⟨⟨s, hs⟩, -⟩ := Quot.exists_rep ξ
  obtain ⟨p, hp⟩ := ((hs PUnit.unit).eventually_ge_atTop 1).exists
  norm_num [gromovProduct] at hp

/-- The translations of the real line have a limit point. -/
example : (limitSet (Multiplicative ℝ) ℝ).Nonempty := by
  have e : (fun n : ℕ => Multiplicative.ofAdd (n : ℝ) • (0 : ℝ)) = fun n : ℕ => (n : ℝ) :=
    funext fun n => add_zero (n : ℝ)
  have h : ConvergesToInfinity fun n : ℕ => Multiplicative.ofAdd (n : ℝ) • (0 : ℝ) := by
    rw [e]
    exact convergesToInfinity_nat
  exact ⟨Quot.mk _ ⟨_, h⟩, 0, fun n => Multiplicative.ofAdd (n : ℝ), h, rfl⟩

/-- An action of the trivial group is not non-elementary. -/
example (G X : Type*) [Group G] [Subsingleton G] [MetricSpace X] [MulAction G X] :
    ¬ IsNonElementary G X :=
  not_isNonElementary fun x => ⟨0, fun g => by rw [Subsingleton.elim g 1, one_smul, dist_self]⟩

/-! ## Acylindrical actions -/

/-- All actions of finite groups are acylindrical. -/
example (G X : Type*) [Group G] [Finite G] [MetricSpace X] [MulAction G X] :
    IsAcylindrical G X := by
  intro ε _
  refine ⟨0, Nat.card G, fun x y _ => ?_⟩
  refine (Set.encard_le_encard (Set.subset_univ _)).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_natCard]

/-- The trivial action of an infinite group on the real line is not acylindrical. -/
example (G : Type*) [Group G] [Infinite G] [MulAction G ℝ] (h : ∀ (g : G) (x : ℝ), g • x = x) :
    ¬ IsAcylindrical G ℝ := by
  intro hA
  obtain ⟨R, N, hN⟩ := hA 1 one_pos
  have h1 := hN 0 |R| (by rw [Real.dist_eq, zero_sub, abs_neg, abs_abs]; exact le_abs_self R)
  have h2 : {g : G | dist (0 : ℝ) (g • (0 : ℝ)) ≤ 1 ∧ dist |R| (g • |R|) ≤ 1} = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    change dist (0 : ℝ) (g • (0 : ℝ)) ≤ 1 ∧ dist |R| (g • |R|) ≤ 1
    rw [h, h, dist_self, dist_self]
    exact ⟨zero_le_one, zero_le_one⟩
  rw [h2, Set.encard_univ, ENat.card_eq_top_of_infinite] at h1
  exact absurd h1 (by simp)

/-- A group in which every element has finite order is not acylindrically hyperbolic. -/
example (G : Type*) [Group G] (h : ∀ g : G, ∃ m : ℕ, 0 < m ∧ g ^ m = 1) :
    ¬ IsAcylindricallyHyperbolic G :=
  not_isAcylindricallyHyperbolic fun g => Or.inl (h g)

end BelegradekQuestion82
