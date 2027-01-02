/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Law.Statement

/-!
# From the squeeze for corners to weights in the start: statements

The squeeze compares two rules for corner starts, with an increasing function of the start.  Here
the increasing function is replaced by a Lipschitz function with compact support, for instance by a
product of narrow tents.  This is what is needed to enclose a given start by corners.

All functions are fixed functions of rescaled heights: heights are divided by `ρ` after the mean
height `t / 2` at the time `t` has been subtracted, times are measured in units of `ρ ^ 3`, and
places in units of `ρ ^ 2`.

* `ExclusionsAgree`: for exclusion processes with two different fixed asymmetries the values of `J`
  differ by less than any multiple of `ρ`.
* `WeightsAgree`: the rule with window moves and the exclusion process have nearly the same mean, if
  the start has a weight that is a Lipschitz function with compact support.  It is proved
  **relative to** the convergence of the exclusion process to a common limit (`ExclusionLimit`), a
  theorem of the literature that is not proved in this library.
-/

@[expose] public section


set_option autoImplicit false

open Set
open scoped NNReal

namespace FiniteRangeExclusion.Growth.Law

/-- The sites with the rescaled places `y x`. -/
noncomputable def place {S : Type} (y : S → ℝ) (ρ : ℝ) (x : S) : ℤ :=
  ⌊y x * ρ ^ 2⌋

/-- A function `Ψ` of finitely many real numbers as a function of a front at the time `s * ρ ^ 3`:
it reads the heights at the places `site x`, minus the mean height, divided by `ρ`. -/
noncomputable def onFront {S : Type} (site : S → ℤ) (ρ s : ℝ) (Ψ : (S → ℝ) → ℝ) (h : Front) : ℝ :=
  Ψ fun x ↦ ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ

/-- The list `[(Ψ₁, τ₁), (Ψ₂, τ₂), ...]` of functions and of the times that follow them, in the
units of `ρ`, from the time `s` on. -/
noncomputable def onFronts {S : Type} (site : S → ℤ) (ρ : ℝ) :
    ℝ → List (((S → ℝ) → ℝ) × ℝ) → List ((Front → ℝ) × ℝ)
  | _, [] => []
  | s, (Ψ, τ) :: l => (onFront site ρ s Ψ, τ * ρ ^ 3) :: onFronts site ρ (s + τ) l

/-- The function `Ψ` at the end of all these times. -/
noncomputable def atEnd {S : Type} (site : S → ℤ) (ρ : ℝ) :
    ℝ → List (((S → ℝ) → ℝ) × ℝ) → ((S → ℝ) → ℝ) → Front → ℝ
  | s, [], Ψ => onFront site ρ s Ψ
  | s, (_, τ) :: l, Ψ => atEnd site ρ (s + τ) l Ψ

/-- `d ρ N` is less than any multiple of `ρ`, for large `ρ` and then for large boxes. -/
def Small (d : ℝ → ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, |d ρ N| ≤ ε * ρ

/-- Exclusion processes with two different fixed asymmetries, from the same corner, with increasing
test functions at finitely many times. -/
def ExclusionsAgree : Prop :=
  ∀ (m : ℕ) (a b c c' : ℝ) ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ), a ≠ b → 0 ≤ c → 0 ≤ c' →
    (∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) → IsTest Ψ →
    Small fun ρ N ↦
      boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c 0) (onFronts (place y ρ) ρ 0 l)
          (atEnd (place y ρ) ρ 0 l Ψ) -
        boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c' 0) (onFronts (place y ρ) ρ 0 l)
          (atEnd (place y ρ) ρ 0 l Ψ)

/-- **A weight in the start.**  The start is a corner with the slopes `a / ρ` and `b / ρ`, summed
over all heights, with the weight `f`, a Lipschitz function with compact support of finitely many
rescaled heights.  After the time `τ` the increasing test functions of the list `l` follow, and `Ψ`
at the end.  With and without window moves the mean is nearly the same. -/
def WeightsAgree : Prop :=
  ∀ (m : ℕ) (a b c k τ : ℝ) ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ)
    (f : (S → ℝ) → ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ),
    a ≠ b → 0 ≤ c → 0 ≤ k → (∃ L : ℝ≥0, LipschitzWith L f) → HasCompactSupport f → 0 < τ →
    (∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) → IsTest Ψ →
    Small fun ρ N ↦ ∑' h, boxWeight N (a / ρ) (b / ρ) h * (onFront (place y ρ) ρ 0 f h *
      ((grow N m (a / ρ) (b / ρ) c k).semi (τ * ρ ^ 3)
          (chain (grow N m (a / ρ) (b / ρ) c k) (onFronts (place y ρ) ρ τ l)
            (atEnd (place y ρ) ρ τ l Ψ)) h -
        (grow N m (a / ρ) (b / ρ) c 0).semi (τ * ρ ^ 3)
          (chain (grow N m (a / ρ) (b / ρ) c 0) (onFronts (place y ρ) ρ τ l)
            (atEnd (place y ρ) ρ τ l Ψ)) h))

end FiniteRangeExclusion.Growth.Law
