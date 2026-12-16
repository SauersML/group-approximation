import Mathlib.Order.WellFounded

/-!
# Recursion along a rank
-/

namespace GroupApproximation.Plotkin

/-- Recursion along a rank: if the value of `Φ y` at `s` depends only on the values of `y` at
places of smaller rank, then `y = Φ y` has a solution. -/
theorem exists_eq_of_local {S O : Type*} [Preorder O] [WellFoundedLT O] (ρ : S → O)
    {T : S → Type*} (one : ∀ s, T s) (Φ : (∀ s, T s) → ∀ s, T s)
    (hloc : ∀ y y' s, (∀ t, ρ t < ρ s → y t = y' t) → Φ y s = Φ y' s) :
    ∃ y : ∀ s, T s, ∀ s, y s = Φ y s := by
  classical
  have wf : WellFounded (fun s t : S => ρ s < ρ t) := InvImage.wf ρ wellFounded_lt
  let step : ∀ s, (∀ t, ρ t < ρ s → T t) → T s := fun s ih =>
    Φ (fun t => if h : ρ t < ρ s then ih t h else one t) s
  refine ⟨WellFounded.fix (C := T) wf step, fun s => ?_⟩
  refine (WellFounded.fix_eq (C := T) wf step s).trans ?_
  exact hloc _ _ s fun t ht => dif_pos ht

end GroupApproximation.Plotkin
