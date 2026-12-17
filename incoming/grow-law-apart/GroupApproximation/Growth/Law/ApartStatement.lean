import GroupApproximation.Growth.Frame.Several
import GroupApproximation.Growth.Law.CornerStatement

/-!
# Two exclusion processes from most corner starts: statements

`SeveralTimes` compares the rule with window moves with the exclusion process, start by start, up to
the distance `apart` of two exclusion processes with different asymmetries.  This distance is small
on the scale `ρ`.

* `ApartVanishes`: the distance of two exclusion processes with fixed asymmetries is less than any
  multiple of `ρ`.  It is proved **relative to** `ExclusionLimit`, a theorem of the literature that
  is not proved in this library.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Law

/-- The function of the test function `Ψ` that goes to `0` on the side where the weight of a corner
with the slopes `a` and `b` grows: `Ψ` itself for `b < a`, and `1 - Ψ` otherwise. -/
noncomputable def cutAt {S : Type} (a b : ℝ) (Ψ : (S → ℝ) → ℝ) (z : S → ℝ) : ℝ :=
  if b < a then Ψ z else 1 - Ψ z

/-- The same for all functions of a list. -/
noncomputable def cutList {S : Type} (a b : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) :
    List (((S → ℝ) → ℝ) × ℝ) :=
  l.map fun p ↦ (cutAt a b p.1, p.2)

/-- **Two exclusion processes are close to each other from most corner starts.** -/
def ApartVanishes : Prop :=
  ∀ (m : ℕ) (a b c c' : ℝ) ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ), a ≠ b → 0 ≤ c → 0 ≤ c' →
    (∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) → IsTest Ψ →
    Small fun ρ N ↦
      apart N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c 0) (grow N m (a / ρ) (b / ρ) c' 0)
        (atEnd (place y ρ) ρ 0 (cutList a b l) (cutAt a b Ψ)) 0
        (onFronts (place y ρ) ρ 0 (cutList a b l))

end GroupApproximation.Growth.Law
