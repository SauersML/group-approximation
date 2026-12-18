/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BergelsonQuestion118.Solution
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known. Actions and means
are tested on a case where the definition holds and on one where it fails. The last section draws
conclusions from the theorem. Nothing here is part of the compared statement.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace BergelsonQuestion118

/-! ### Commuting actions -/

/-- Actions that move no point commute and preserve every measure. -/
example {G X : Type*} [Group G] [MeasurableSpace X] (μ : Measure X) (k : ℕ) :
    CommutingActionsAE (G := G) μ k (fun _ _ x => x) where
  one _ _ := ae_of_all _ fun _ => rfl
  mul _ _ _ _ := ae_of_all _ fun _ => rfl
  preserves _ _ _ := MeasurePreserving.id μ
  comm _ _ _ _ _ _ _ := ae_of_all _ fun _ => rfl

/-- One action alone is enough, also if its own maps do not commute: a group that acts on itself by
multiplication from the left. -/
example {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (hμ : ∀ g : G, MeasurePreserving (fun x => g * x) μ μ) :
    CommutingActionsAE μ 1 (fun _ g x => g * x) where
  one _ _ := ae_of_all _ fun x => one_mul x
  mul _ _ g h := ae_of_all _ fun x => mul_assoc g h x
  preserves _ _ g := hμ g
  comm _ hi _ hj hij := (hij (by omega)).elim

/-- Two copies of this action do not commute if the group is not commutative and the measure is not
zero. -/
example [MeasurableSpace (Equiv.Perm (Fin 3))] (μ : Measure (Equiv.Perm (Fin 3))) [NeZero μ] :
    ¬ CommutingActionsAE μ 2 (fun _ (g x : Equiv.Perm (Fin 3)) => g * x) := by
  intro h
  obtain ⟨x, hx⟩ := (h.comm 0 (by norm_num) 1 (by norm_num) (by norm_num)
    (Equiv.swap 0 1) (Equiv.swap 1 2)).exists
  have h1 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 * x
      = Equiv.swap 1 2 * Equiv.swap 0 1 * x := by
    rw [mul_assoc, mul_assoc]
    exact hx
  have h2 := congrArg (fun e : Equiv.Perm (Fin 3) => e 0) (mul_right_cancel h1)
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h2

/-- Actions whose laws hold at every point are a special case. -/
example {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X} {k : ℕ} {T : ℕ → G → X → X}
    (hT : CommutingActions μ k T) : CommutingActionsAE μ k T := hT.ae

/-- The laws may fail on a null set. The measure here is concentrated at the point `true`, and all
maps send `false` to `true`, so the map of `1` moves the point `false`. -/
example {G : Type*} [Group G] :
    CommutingActionsAE (Measure.dirac true) 1 (fun _ (_ : G) _ => true) ∧
      ¬ CommutingActions (Measure.dirac true) 1 (fun _ (_ : G) _ => true) := by
  have h1 : MeasurableSet {x : Bool | true = x} := MeasurableSet.of_discrete
  refine ⟨⟨fun _ _ => (ae_dirac_iff h1).2 rfl, fun _ _ _ _ => ae_of_all _ fun _ => rfl,
    fun _ _ _ => ⟨measurable_const, Measure.map_dirac true⟩,
    fun _ _ _ _ _ _ _ => ae_of_all _ fun _ => rfl⟩, fun h => ?_⟩
  have h2 : true = false := h.one 0 (by norm_num) false
  exact absurd h2 (by decide)

/-! ### Correlations and their algebras -/

/-- The first action is applied first. -/
example {G X : Type*} [Group G] [MeasurableSpace X] (T : ℕ → G → X → X) (g : G) (x : X) :
    composite T g 2 x = T 1 g (T 0 g x) := rfl

/-- For one action the correlation is the usual one. -/
example {G X : Type*} [Group G] [MeasurableSpace X] (μ : Measure X) (T : ℕ → G → X → X)
    (f : ℕ → X → ℝ) (g : G) : correlation μ 1 T f g = ∫ x, f 0 x * f 1 (T 0 g x) ∂μ := by
  simp [correlation, composite, Finset.prod_range_succ]

/-- If no point moves, all functions in the algebra of the question are constant. So this algebra is
not always the algebra of all functions. -/
example {G X : Type*} [Group G] [MeasurableSpace X] (μ : Measure X) (k : ℕ) {φ : G → ℝ}
    (h : φ ∈ correlationAlgebra ℝ μ k (fun _ (_ : G) (x : X) => x)) (g g' : G) : φ g = φ g' := by
  have hc : ∀ (g : G) (j : ℕ) (x : X), composite (fun _ (_ : G) (x : X) => x) g j x = x := by
    intro g j x
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  unfold correlationAlgebra at h
  induction h using Algebra.adjoin_induction with
  | mem φ h =>
    obtain ⟨f, _, rfl⟩ := h
    simp only [correlation, hc]
  | algebraMap r => rfl
  | add φ ψ _ _ h1 h2 => rw [Pi.add_apply, Pi.add_apply, h1, h2]
  | mul φ ψ _ _ h1 h2 => rw [Pi.mul_apply, Pi.mul_apply, h1, h2]

/-- The two-sided algebra, which only the proof uses, contains the translates of a correlation from
both sides. -/
example {G X : Type*} [Group G] [MeasurableSpace X] (μ : Measure X) (k : ℕ) (T : ℕ → G → X → X)
    (f : ℕ → X → ℝ) (hf : ∀ j, MemLp (f j) ∞ μ) (a b : G) :
    (fun g => correlation μ k T f (a * g * b)) ∈ twoSidedAlgebra ℝ μ k T :=
  Algebra.subset_adjoin ⟨f, a, b, hf, rfl⟩

/-- The condition "whenever both functions are in the algebra" in the definition of a left invariant
mean leaves nothing out: the algebra of the question contains all translates of its functions. -/
example {𝕜 G X : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    {T : ℕ → G → X → X} (hT : CommutingActionsAE μ k T) (a : G) (φ : correlationAlgebra 𝕜 μ k T) :
    ∃ ψ : correlationAlgebra 𝕜 μ k T, ∀ g, (ψ : G → 𝕜) g = (φ : G → 𝕜) (a * g) :=
  ⟨⟨fun g => φ.1 (a * g), hT.translate_mem a φ.1 φ.2⟩, fun _ => rfl⟩

/-- The same for right invariant means. -/
example {𝕜 G X : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    {T : ℕ → G → X → X} (hT : CommutingActionsAE μ k T) (a : G) (φ : correlationAlgebra 𝕜 μ k T) :
    ∃ ψ : correlationAlgebra 𝕜 μ k T, ∀ g, (ψ : G → 𝕜) g = (φ : G → 𝕜) (g * a) :=
  ⟨⟨fun g => φ.1 (g * a), hT.right_translate_mem a φ.1 φ.2⟩, fun _ => rfl⟩

/-! ### Means -/

/-- The value at a point is a mean. -/
example {G : Type*} [Group G] {𝒜 : Subalgebra ℝ (G → ℝ)} (g : G) (m : 𝒜 →ₗ[ℝ] ℝ)
    (hm : ∀ φ : 𝒜, m φ = (φ : G → ℝ) g) : IsMean m where
  map_one := by
    rw [hm]
    rfl
  nonneg φ h := by
    rw [hm]
    exact h g

/-- The functional that is zero everywhere is not a mean. -/
example {G : Type*} [Group G] {𝒜 : Subalgebra ℝ (G → ℝ)} : ¬ IsMean (0 : 𝒜 →ₗ[ℝ] ℝ) := by
  intro h
  have h1 := h.map_one
  rw [LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- On a finite group the average of all values is a left invariant mean. -/
theorem average_isLeftInvariantMean {G : Type*} [Group G] [Fintype G] {𝒜 : Subalgebra ℝ (G → ℝ)}
    (m : 𝒜 →ₗ[ℝ] ℝ) (hm : ∀ φ : 𝒜, m φ = (Fintype.card G : ℝ)⁻¹ * ∑ g, (φ : G → ℝ) g) :
    IsLeftInvariantMean m where
  map_one := by
    rw [hm]
    simp
  nonneg φ h := by
    have h1 : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g, (φ : G → ℝ) g :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun g _ => h g)
    rw [hm]
    exact h1
  invariant a φ ψ h := by
    rw [hm, hm, Finset.sum_congr rfl fun g _ => h g]
    exact congrArg (fun s => (Fintype.card G : ℝ)⁻¹ * s)
      (Equiv.sum_comp (Equiv.mulLeft a) (φ : G → ℝ))

/-- The value at `1` is not left invariant on the algebra of all functions, if `G` has another
element. -/
example {G : Type*} [Group G] [DecidableEq G] {a : G} (ha : a ≠ 1)
    (m : (⊤ : Subalgebra ℝ (G → ℝ)) →ₗ[ℝ] ℝ)
    (hm : ∀ φ : (⊤ : Subalgebra ℝ (G → ℝ)), m φ = (φ : G → ℝ) 1) : ¬ IsLeftInvariantMean m := by
  intro h
  have h1 := h.invariant a ⟨fun g => if g = a then 1 else 0, Algebra.mem_top⟩
    ⟨fun g => if a * g = a then 1 else 0, Algebra.mem_top⟩ fun _ => rfl
  rw [hm, hm] at h1
  simp [ha.symm] at h1

/-- It is not right invariant either. -/
example {G : Type*} [Group G] [DecidableEq G] {a : G} (ha : a ≠ 1)
    (m : (⊤ : Subalgebra ℝ (G → ℝ)) →ₗ[ℝ] ℝ)
    (hm : ∀ φ : (⊤ : Subalgebra ℝ (G → ℝ)), m φ = (φ : G → ℝ) 1) : ¬ IsRightInvariantMean m := by
  intro h
  have h1 := h.invariant a ⟨fun g => if g = a then 1 else 0, Algebra.mem_top⟩
    ⟨fun g => if g * a = a then 1 else 0, Algebra.mem_top⟩ fun _ => rfl
  rw [hm, hm] at h1
  simp [ha.symm] at h1

/-! ### The theorem -/

/-- The theorem for actions whose laws hold at every point: exactly one mean is left invariant. -/
example {𝕜 G X : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} {T : ℕ → G → X → X} (hT : CommutingActions μ k T) :
    ∃! m : correlationAlgebra 𝕜 μ k T →ₗ[𝕜] 𝕜, IsLeftInvariantMean m := by
  obtain ⟨m, hl, _⟩ := exists_invariant_mean_both_sides (𝕜 := 𝕜) hT.ae
  exact ⟨m, (hl m).2 rfl, fun m' h => (hl m').1 h⟩

/-- Exactly one mean is right invariant. -/
example {𝕜 G X : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} {T : ℕ → G → X → X} (hT : CommutingActionsAE μ k T) :
    ∃! m : correlationAlgebra 𝕜 μ k T →ₗ[𝕜] 𝕜, IsRightInvariantMean m := by
  obtain ⟨m, _, hr⟩ := exists_invariant_mean_both_sides (𝕜 := 𝕜) hT
  exact ⟨m, (hr m).2 rfl, fun m' h => (hr m').1 h⟩

/-- A linear functional on the algebra is a left invariant mean exactly if it is a right invariant
one. -/
example {𝕜 G X : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} {T : ℕ → G → X → X} (hT : CommutingActionsAE μ k T)
    (m : correlationAlgebra 𝕜 μ k T →ₗ[𝕜] 𝕜) :
    IsLeftInvariantMean m ↔ IsRightInvariantMean m := by
  obtain ⟨_, hl, hr⟩ := exists_invariant_mean_both_sides (𝕜 := 𝕜) hT
  exact (hl m).trans (hr m).symm

/-- On a finite group every right invariant mean on the algebra is the average of all values. -/
example {G X : Type*} [Group G] [Fintype G] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} {T : ℕ → G → X → X} (hT : CommutingActionsAE μ k T)
    (m m' : correlationAlgebra ℝ μ k T →ₗ[ℝ] ℝ) (hm : IsRightInvariantMean m)
    (hm' : ∀ φ, m' φ = (Fintype.card G : ℝ)⁻¹ * ∑ g, (φ : G → ℝ) g) : m = m' := by
  obtain ⟨_, hl, hr⟩ := exists_invariant_mean_both_sides (𝕜 := ℝ) hT
  exact ((hr m).1 hm).trans ((hl m').1 (average_isLeftInvariantMean m' hm')).symm

end BergelsonQuestion118
