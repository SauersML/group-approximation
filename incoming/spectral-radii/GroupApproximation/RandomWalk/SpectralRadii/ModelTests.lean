import GroupApproximation.RandomWalk.SpectralRadii.Main
import Mathlib

/-!
# Tests of the definitions

* The group of order two with its one generator: `c(n)` is `1` for even `n` and `0` for odd `n`, and
  the spectral radius is `1`. So the upper limit in the definition cannot be replaced by a limit.
* The number `1 / 2` is a spectral radius: the values are not all equal to `1`.
* The number `0` and numbers above `1` are not spectral radii.
-/

open Finset RatioLimit

namespace SpectralRadii.ModelTests

/-- The generator of the group of order two, as a list of length one. -/
def two (_ : Fin 1) : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

theorem cogrowth_two (n : ℕ) : cogrowth two n = if Even n then 1 else 0 := by
  classical
  have h : ∀ w : Fin n → Fin 1,
      (List.ofFn fun j => two (w j)).prod = Multiplicative.ofAdd (n : ZMod 2) := by
    intro w
    have h1 : (fun j => two (w j)) = fun _ : Fin n => (Multiplicative.ofAdd 1 : _) := rfl
    rw [h1, List.ofFn_const, List.prod_replicate, ← ofAdd_nsmul, nsmul_one]
  have h2 : Multiplicative.ofAdd (n : ZMod 2) = 1 ↔ Even n := by
    rw [ofAdd_eq_one, ZMod.natCast_eq_zero_iff_even]
  unfold cogrowth
  by_cases hn : Even n
  · rw [if_pos hn, filter_true_of_mem fun w _ => (h w).trans (h2.2 hn), card_univ]
    simp
  · rw [if_neg hn, filter_false_of_mem fun w _ h3 => hn (h2.1 ((h w).symm.trans h3)), card_empty]

theorem spectralRadius_two : spectralRadius two = 1 := by
  have hs : ∃ τ : Equiv.Perm (Fin 1), ∀ i, two (τ i) = (two i)⁻¹ := ⟨Equiv.refl _, by decide⟩
  refine spectralRadius_eq (uni_symm hs) (fun _ => rfl)
    ⟨zero_le_one, bdd_one _, fun q hq hb => ?_⟩
  have h1 := cogrowth_eq two 2
  rw [cogrowth_two, if_pos even_two, Fintype.card_fin, Nat.cast_one, one_pow, one_mul] at h1
  have h2 := hb 2
  rw [← h1] at h2
  exact (one_le_sq_iff₀ hq).1 h2

theorem half_mem : (1 / 2 : ℝ) ∈ XRho := by
  rw [openProblem71]; constructor <;> norm_num

theorem zero_notMem : (0 : ℝ) ∉ XRho := by
  rw [openProblem71]; exact fun h => lt_irrefl _ h.1

theorem two_notMem : (2 : ℝ) ∉ XRho := by
  rw [openProblem71]; exact fun h => absurd h.2 (by norm_num)

end SpectralRadii.ModelTests
