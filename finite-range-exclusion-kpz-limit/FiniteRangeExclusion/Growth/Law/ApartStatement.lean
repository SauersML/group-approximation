/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Fronts

/-!
# Two exclusion processes from most corner starts: statements

`SeveralTimes` compares the rule with window moves with the exclusion process, start by start, up to
the distance `apart` of two exclusion processes with different asymmetries.  This distance is small
on the scale `ρ`.

* `ApartVanishes`: the distance of two exclusion processes with fixed asymmetries is less than any
  multiple of `ρ`.  It is proved **relative to** `ExclusionLimit`, a theorem of the literature that
  is not proved in this library.
-/

@[expose] public section


set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Law

/-- **Two exclusion processes are close to each other from most corner starts.** -/
def ApartVanishes : Prop :=
  ∀ (m : ℕ) (a b c c' : ℝ) ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ), a ≠ b → 0 ≤ c → 0 ≤ c' →
    (∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) → IsTest Ψ →
    Small fun ρ N ↦
      apart N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c 0) (grow N m (a / ρ) (b / ρ) c' 0)
        (atEnd (place y ρ) ρ 0 (cutList a b l) (cutAt a b Ψ)) 0
        (onFronts (place y ρ) ρ 0 (cutList a b l))

end FiniteRangeExclusion.Growth.Law
