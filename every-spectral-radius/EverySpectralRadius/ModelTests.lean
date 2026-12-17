/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import EverySpectralRadius.Solution
import Mathlib

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known. Nothing here is part of
the compared statements.

* `IsSymmGen` holds for the generator of the group of order two. It fails for the list `1`, which does not
  generate this group, and for the list `1` in the integers, which is not symmetric.
* `cogrowth`, `spectralRadius`: for the group of order two with its one generator, `c(n)` is `1` for even `n`
  and `0` for odd `n`, and the spectral radius is `1`. So the upper limit in the definition cannot be
  replaced by a limit.
* `XRho`: the number `1 / 2` is a spectral radius, so the values are not all equal to `1`. The number `0` and
  the number `2` are not spectral radii.
-/

set_option autoImplicit false

open Finset

namespace EverySpectralRadius.ModelTests

/-- The generator of the group of order two, as a list of length one. -/
def two (_ : Fin 1) : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The list with this one element is symmetric and generates the group. -/
theorem isSymmGen_two : IsSymmGen two where
  symm := ⟨Equiv.refl _, by decide⟩
  gen := by
    have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = two 0 := by decide
    refine (Subgroup.eq_top_iff' _).2 fun x => ?_
    rcases h x with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨0, rfl⟩

/-- The list that consists of `1` does not generate the group of order two. -/
theorem not_isSymmGen_one : ¬ IsSymmGen fun _ : Fin 1 => (1 : Multiplicative (ZMod 2)) := by
  intro h
  have h1 : two 0 ∈ Subgroup.closure (Set.range fun _ : Fin 1 => (1 : Multiplicative (ZMod 2))) := by
    rw [h.gen]
    exact Subgroup.mem_top _
  rw [Set.range_const, Subgroup.closure_singleton_one, Subgroup.mem_bot] at h1
  exact absurd h1 (by decide)

/-- The generator `1` of the integers alone is not a symmetric list. -/
theorem not_isSymmGen_int : ¬ IsSymmGen fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ) := by
  rintro ⟨⟨τ, h⟩, -⟩
  exact absurd (h 0) (by decide)

theorem cogrowth_two (n : ℕ) : cogrowth two n = if Even n then 1 else 0 := by
  have h : ∀ w : Fin n → Fin 1,
      (List.ofFn fun j => two (w j)).prod = Multiplicative.ofAdd (n : ZMod 2) := by
    intro w
    have h1 : (fun j => two (w j)) = fun _ : Fin n => (Multiplicative.ofAdd 1 : _) := rfl
    rw [h1, List.ofFn_const, List.prod_replicate, ← ofAdd_nsmul, nsmul_one]
  have h2 : Multiplicative.ofAdd (n : ZMod 2) = 1 ↔ Even n := by
    rw [ofAdd_eq_one, ZMod.natCast_eq_zero_iff_even]
  unfold cogrowth
  simp only [h, h2]
  by_cases hn : Even n
  · simp [hn]
  · simp [hn]

theorem spectralRadius_two : spectralRadius two = 1 := by
  have hs : ∃ τ : Equiv.Perm (Fin 1), ∀ i, two (τ i) = (two i)⁻¹ := ⟨Equiv.refl _, by decide⟩
  refine spectralRadius_eq (uni_symm hs) (fun _ => rfl)
    ⟨zero_le_one, bdd_one _, fun q hq hb => ?_⟩
  have h1 := cogrowth_eq two 2
  rw [cogrowth_two, ite_eq_left even_two, Fintype.card_fin, Nat.cast_one, one_pow, one_mul] at h1
  have h2 := hb 2
  rw [← h1] at h2
  exact (one_le_sq_iff₀ hq).1 h2

theorem half_mem : (1 / 2 : ℝ) ∈ XRho := by
  rw [openProblem71]; constructor <;> norm_num

theorem zero_notMem : (0 : ℝ) ∉ XRho := by
  rw [openProblem71]; exact fun h => lt_irrefl _ h.1

theorem two_notMem : (2 : ℝ) ∉ XRho := by
  rw [openProblem71]; exact fun h => absurd h.2 (by norm_num)

end EverySpectralRadius.ModelTests
