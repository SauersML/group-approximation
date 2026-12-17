/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.Spheres

/-! # A punctured normed space is homotopy equivalent to its unit sphere -/

@[expose] public section

noncomputable section

namespace K1Injectivity.AlgTop

/-! ## 2. `ℂ^n` is `ℝ^{2n}` -/

theorem finrank_pi_complex (n : ℕ) : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [Module.finrank_pi_fintype ℝ]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

theorem finrank_eq_euclidean (n : ℕ) :
    Module.finrank ℝ (Fin n → ℂ)
      = Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) := by
  rw [finrank_pi_complex n, finrank_euclideanSpace_fin]

/-- A real-linear homeomorphism `ℂ^n ≃ ℝ^{2n}`, by a dimension count. -/
def complexToEuclidean (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  ContinuousLinearEquiv.ofFinrankEq (finrank_eq_euclidean n)

theorem complexToEuclidean_eq_zero_iff (n : ℕ) (w : Fin n → ℂ) :
    complexToEuclidean n w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have h1 := congrArg (complexToEuclidean n).symm h
    simpa using h1
  · rintro rfl
    simp

/-- The punctured `ℂ^n` is homeomorphic to the punctured `ℝ^{2n}`. -/
def complexPuncturedHomeo (n : ℕ) :
    {w : Fin n → ℂ // w ≠ 0} ≃ₜ ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin (2 * n)))) :=
  (complexToEuclidean n).toHomeomorph.subtype
    (p := fun w : Fin n → ℂ => w ≠ 0)
    (q := fun v : EuclideanSpace ℝ (Fin (2 * n)) => v ∈ ({0}ᶜ : Set _))
    (fun w => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact not_congr (complexToEuclidean_eq_zero_iff n w).symm)

/-- **`ℂ^{d+1} ∖ {0}` is homotopy equivalent to `S^{2d+1}`.** -/
def complexPuncturedHomotopyEquivSphere (d : ℕ) :
    ContinuousMap.HomotopyEquiv {w : Fin (d + 1) → ℂ // w ≠ 0}
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (d + 1)))) 1) :=
  ((complexPuncturedHomeo (d + 1)).toHomotopyEquiv).trans
    (puncturedHomotopyEquivSphere (EuclideanSpace ℝ (Fin (2 * (d + 1)))))

end K1Injectivity.AlgTop
