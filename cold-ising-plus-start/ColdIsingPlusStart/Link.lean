/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ColdIsingPlusStart.Defs
public import ColdIsingPlusStart.Ising.Spins
public import ColdIsingPlusStart.Ising.Torus.Defs

/-!
# The definitions of the package and those of the library agree

The theorems of the package are stated with the definitions in `Defs.lean`, and proved in the other
files with definitions of their own. Here both are compared.

For the box, the other files work with a weight that counts pairs of equal spins and has a field at
the boundary. By `ColdIsing.Spins.gibbs_eq` and `ColdIsing.Spins.glauber_eq` it has the same
equilibrium and the same dynamics as the weight that counts pairs of unequal spins.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsingPlusStart

/-! ### The definitions here and in the other files

Most of them are the same by definition. -/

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

/-! ### The torus -/

theorem torusWeight_eq {d n : ℕ} [NeZero n] (b : ℝ) :
    (torusWeight b : (TorusSite d n → Bool) → ℝ) = ColdIsing.Torus.weight b :=
  rfl

theorem torusGibbs_eq {d n : ℕ} [NeZero n] (b : ℝ) :
    gibbs (torusWeight b : (TorusSite d n → Bool) → ℝ) = ColdIsing.Torus.gibbs b := by
  rw [gibbs_eq, torusWeight_eq]
  rfl

theorem torusLaw_eq {d n : ℕ} [NeZero n] (b t : ℝ) :
    (fun τ : TorusSite d n → Bool ↦
      (lawAt (torusWeight b) plus t τ + lawAt (torusWeight b) minus t τ) / 2) =
        ColdIsing.Torus.lawFromBoth b t := by
  rw [torusWeight_eq, lawAt_eq, lawAt_eq]
  rfl

/-! ### The box -/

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

/-! ### The flat interface -/

theorem tower_eq (L p q : ℕ) : ColdIsing.Frame.tower 3 L p q = tower L p q := by
  unfold ColdIsing.Frame.tower tower
  refine congrArg Fintype.piFinset (funext fun i ↦ ?_)
  exact if_congr (Fin.ext_iff (a := i) (b := 0)).symm rfl rfl

theorem flat_eq : (ColdIsing.Frame.flatSpins : Site 3 → Bool) = flat := by
  funext x
  unfold ColdIsing.Frame.flatSpins flat
  by_cases h : 0 ≤ x 0
  · rw [ite_eq_left h]
    refine decide_eq_true fun i hi ↦ ?_
    rw [show i = 0 from Fin.ext hi]
    exact h
  · rw [ite_eq_right h]
    exact decide_eq_false fun h' ↦ h (h' 0 rfl)

end ColdIsingPlusStart
