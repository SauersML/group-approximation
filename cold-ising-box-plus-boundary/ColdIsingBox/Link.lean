/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ColdIsingBox.Defs
public import ColdIsingBox.Ising.Spins

/-!
# The definitions of the package and those of the library agree
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsingBox

section Spins

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem gibbs_eq (w : (V → Bool) → ℝ) : gibbs w = FiniteMarkov.normalized w :=
  rfl

theorem glauber_eq (w : (V → Bool) → ℝ) :
    glauber w = FiniteMarkov.heatBath (FiniteMarkov.rule w) :=
  rfl

theorem lawAt_eq (w : (V → Bool) → ℝ) (σ : V → Bool) (t : ℝ) :
    lawAt w σ t = fun τ ↦
      FiniteMarkov.semigroup (FiniteMarkov.heatBath (FiniteMarkov.rule w)) t σ τ :=
  rfl

end Spins

theorem tvDist_eq {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) : tvDist μ ν = FiniteMarkov.tv μ ν :=
  rfl

theorem spin_eq {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    spin η Λ σ = ColdIsing.Spins.glue η Λ σ :=
  rfl

/-- The number of the pairs of neighbours with unequal spins, as a sum over the pairs that touch
`Λ`. -/
theorem unequalPairs_eq {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    (unequalPairs η Λ σ : ℝ) =
      ColdIsing.Spins.unequal Λ (ColdIsing.Spins.glue η Λ σ) := by
  obtain ⟨s, hs⟩ : ∃ s, s = ColdIsing.Spins.glue η Λ σ := ⟨_, rfl⟩
  have h1 : {p : Site d × Fin d | (p.1 ∈ Λ ∨ p.1 + (Pi.single p.2 1 : Site d) ∈ Λ) ∧
      s p.1 ≠ s (p.1 + (Pi.single p.2 1 : Site d))} =
        (((Contours.touching Λ).filter fun e ↦ s e.1 ≠ s (ColdIsing.Spins.tip e) :
          Finset (Contours.Bond d)) : Set (Contours.Bond d)) := by
    refine Set.ext fun p ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter, Contours.mem_touching]
    exact Iff.rfl
  have h2 : ∀ e : Contours.Bond d, ColdIsing.Spins.bad s e =
      if s e.1 ≠ s (ColdIsing.Spins.tip e) then 1 else 0 := by
    intro e
    unfold ColdIsing.Spins.bad
    by_cases h : s e.1 = s (ColdIsing.Spins.tip e)
    · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]
    · rw [ite_eq_right h, ite_eq_left h]
  unfold unequalPairs ColdIsing.Spins.unequal
  rw [spin_eq, ← hs, h1, Set.ncard_coe_finset, Finset.sum_congr rfl fun e _ ↦ h2 e]
  exact (Finset.sum_boole _ _).symm

theorem weight_eq {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    weight b η Λ = ColdIsing.Spins.coldWeight b η Λ := by
  funext σ
  unfold weight ColdIsing.Spins.coldWeight
  rw [unequalPairs_eq, neg_mul]

theorem boxGibbs_eq {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    ColdIsing.Frame.gibbs b η Λ = gibbs (weight b η Λ) := by
  rw [ColdIsing.Spins.gibbs_eq, ← weight_eq, gibbs_eq]

theorem boxGlauber_eq {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    ColdIsing.Frame.glauber b η Λ = glauber (weight b η Λ) := by
  rw [ColdIsing.Spins.glauber_eq, ← weight_eq, glauber_eq]

theorem cube_eq (d L : ℕ) : ColdIsing.Frame.cube d L = cube d L :=
  rfl

end ColdIsingBox
