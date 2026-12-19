import GroupApproximation.Kazhdan.KazhdanFiniteGeneration
import GroupApproximation.Taut.Cusp.BallNet
import GroupApproximation.Taut.Cusp.Fixed
import GroupApproximation.Taut.Kazhdan.Main
import GroupApproximation.Taut.Lr.Instances

set_option autoImplicit false

/-!
# Fixed points on `L ^ r` for all lattices in `Sp(n,1)`

`quaternionicStatement`: every lattice in `Sp(n,1)`, `2 ≤ n`, has fixed points for the affine
actions on `L ^ r` that come from an action that preserves a σ-finite measure, for `2 < r < rStar
n`. The lattice may have torsion, and its quotient need not be compact.

For the lattices with compact quotient this is `Lr.exists_fixed_point_of_cocompact`. There is such a
lattice by a theorem of A. Borel (1963), and the step to the other lattices is
`fixedPointsLr_of_frame`. It needs `rStar n ≤ 4 n + 2`, and that the lattices are finitely
generated, which follows from property (T).
-/

open MeasureTheory
open scoped Quaternion

namespace GroupApproximation.Taut.Cusp

open Lr (rStar)

theorem rStar_le {n : ℕ} (hn : 2 ≤ n) : rStar n ≤ 4 * n + 2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = n := ⟨_, rfl⟩
  have hx2 : 2 ≤ x := by
    rw [hx]
    exact_mod_cast hn
  obtain ⟨t, ht⟩ : ∃ t, t = √((x + 1) * (5 * x + 1)) := ⟨_, rfl⟩
  have ht1 : t ≤ 5 / 2 * x + 1 := by
    rw [ht]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have h1 : 0 ≤ x * (x - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ x * x := mul_self_nonneg x
    linarith [show (5 / 2 * x + 1) ^ 2 - (x + 1) * (5 * x + 1) = x * (x - 1) + 1 / 4 * (x * x) by
      ring]
  have h1 : (2 * x + 1) * t ≤ (2 * x + 1) * (5 / 2 * x + 1) :=
    mul_le_mul_of_nonneg_left ht1 (by linarith)
  have h2 : 2 * ((4 * x - 1) * (x + 1) + (2 * x + 1) * t) / (x + 2) ^ 2 ≤ 4 * x := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 0 ≤ x * x * (x - 1) := mul_nonneg (mul_self_nonneg x) (by linarith)
    have h4 : 0 ≤ x * x * x := mul_nonneg (mul_self_nonneg x) (by linarith)
    linarith [show 4 * x * (x + 2) ^ 2 - 2 * ((4 * x - 1) * (x + 1) +
      (2 * x + 1) * (5 / 2 * x + 1)) = 2 * (x * x * (x - 1)) + 2 * (x * x * x) + x by ring]
  rw [rStar, ← hx, ← ht]
  linarith

/-- **All lattices in `Sp(n,1)`, `2 ≤ n`, have fixed points on `L ^ r`** for `2 < r < rStar n`, for
the affine actions that come from an action that preserves a σ-finite measure. -/
theorem quaternionicStatement : Lr.QuaternionicStatement := by
  intro n hn _ _ μ _
  obtain ⟨Δ, hΔ⟩ := existsUniformLattice_quaternion n
  haveI := Kazhdan.isMulRightInvariant_of_isUniformLattice μ hΔ
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  obtain ⟨L, hL, hcov⟩ := (Kazhdan.isUniformAction_group hΔ).cocompact
  refine fixedPointsLr_of_frame (Ball.hasDecay_ball k μ) ?_ (fun Γ hΓ => ?_) Ball.rep
    Ball.injective_rep (Kazhdan.isLattice_of_isUniformLattice μ hΔ) fun H _ _ _ r _ hr hrr =>
      Lr.hasFixedLp_quaternion hn hΔ.discrete ⟨L, hL, fun g => ?_⟩ H hr hrr
  · refine (rStar_le hn).trans (le_of_eq ?_)
    push_cast
    ring
  · exact KazhdanFiniteGeneration.fg_of_hasKazhdanPropertyT Γ
      (Kazhdan.hasKazhdanPropertyT_lattice hn μ hΓ)
  · obtain ⟨γ, hγ⟩ := hcov g
    exact ⟨γ, γ.2, hγ⟩

end GroupApproximation.Taut.Cusp
