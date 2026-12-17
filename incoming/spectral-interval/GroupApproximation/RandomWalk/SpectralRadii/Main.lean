import GroupApproximation.RandomWalk.SpectralRadii.Interval
import GroupApproximation.RandomWalk.SpectralRadii.Spread
import Mathlib

/-!
# Every number above 0 and up to 1 is the spectral radius of a group

The first two theorems of the statement. The other two, on an interval for a fixed number of generators
and on large growth rates, are at the end of `Interval.lean`.
-/

open Filter

namespace SpectralRadii

/-- **Every number in `(0,1]` is the spectral radius of a group.** The generating set `S` is a
finite set (no repetition), symmetric, and does not contain `1`. -/
theorem exists_spectralRadius_eq {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        spectralRadius (fun x : S => (x : G)) = r := by
  obtain ⟨H, _, K, hK, hq, hr⟩ := exists_law' h0 h1
  obtain ⟨N, hN, m, hm⟩ := exists_denominator hq
  obtain ⟨G, hG, S, h2, h3, h4, -, h5⟩ := exists_finset_card hK hN hm hr
  exact ⟨G, hG, S, h2, h3, h4, h5⟩

/-- **Open Problem 7.1 of Kassabov and Pak**: `X_ρ = (0,1]`. -/
theorem openProblem71 : XRho = Set.Ioc 0 1 := by
  apply Set.Subset.antisymm
  · rintro r ⟨k, hk, G, _, s, hs, rfl⟩
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact spectralRadius_mem hs.symm
  · rintro r ⟨h0, h1⟩
    obtain ⟨G, _, S, -, hinv, hgen, hr⟩ := exists_spectralRadius_eq h0 h1
    have hne : Nonempty S := by
      by_contra h2
      rw [not_nonempty_iff] at h2
      have h3 : spectralRadius (fun x : S => (x : G)) = 0 := by
        unfold spectralRadius
        simp only [Fintype.card_eq_zero, Nat.cast_zero, div_zero, zero_mul]
        exact limsup_const 0
      rw [h3] at hr
      exact h0.ne hr
    have h2 := mem_XRhoK (isSymmGen_coe hinv hgen)
    rw [hr] at h2
    exact ⟨_, Fintype.card_pos, h2⟩

end SpectralRadii
