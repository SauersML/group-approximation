import GroupApproximation.Growth.Rings.Semigroup

/-!
# Several states that see the same rings

`R.together κ` moves a family of states, one for each `a : κ`, by the same clocks.  This compares
different starts ring by ring.  Each member of the family alone moves as under `R`: so the mean of a
function of one member is its mean under `R` (`semi_together`), and it is tame if it is tame for `R`
(`Tame.together`).
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Rings

variable {Ω I : Type*}

/-- A family of states, all moved by the same rings. -/
def together (R : Rings Ω I) (κ : Type*) : Rings (κ → Ω) I where
  rate := R.rate
  move i x a := R.move i (x a)

theorem run_together (R : Rings Ω I) {κ : Type*} (l : List I) (a : κ) :
    ∀ x : κ → Ω, (R.together κ).run x l a = R.run (x a) l := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih => exact fun x ↦ ih fun a ↦ R.move i (x a)

theorem Tame.together {R : Rings Ω I} {f : Ω → ℝ} (hf : R.Tame f) {κ : Type*} (a : κ) :
    (R.together κ).Tame fun x ↦ f (x a) := by
  intro x
  obtain ⟨C, B, hC, hB, h⟩ := hf (x a)
  refine ⟨C, B, hC, hB, fun l ↦ ?_⟩
  change |f ((R.together κ).run x l a)| ≤ _
  rw [run_together]
  exact h l

/-- **Each member of the family alone moves as before.** -/
theorem semi_together [Fintype I] (R : Rings Ω I) {κ : Type*} (t : ℝ) (f : Ω → ℝ) (a : κ)
    (x : κ → Ω) : (R.together κ).semi t (fun y ↦ f (y a)) x = R.semi t f (x a) :=
  tsum_congr fun l ↦ congrArg (fun y ↦ R.weight t l * f y) (R.run_together l a x)

end GroupApproximation.Growth.Rings
