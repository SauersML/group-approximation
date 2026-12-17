/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.LiminfLimsup

/-!
# The definitions of the statement

The shared block repeats the definitions of `EverySpectralRadius/Challenge.lean` byte for byte: the registry compares the two
versions constant by constant, and the Challenge may import nothing but Mathlib.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `EverySpectralRadius/Challenge.lean` and `EverySpectralRadius/Defs.lean`)

set_option autoImplicit false

open Filter

namespace EverySpectralRadius

variable {G ι : Type*} [Group G]

/-- The finite list `s` of elements of `G` is symmetric, `S = S⁻¹` (inverses are counted with
the same multiplicity), and generates `G`. -/
structure IsSymmGen (s : ι → G) : Prop where
  /-- The list of the inverses is the same list in another order. -/
  symm : ∃ τ : Equiv.Perm ι, ∀ i, s (τ i) = (s i)⁻¹
  /-- The elements of the list generate `G`. -/
  gen : Subgroup.closure (Set.range s) = ⊤

open scoped Classical in
/-- The cogrowth sequence `c(n)`: the number of words `w` of length `n` in the alphabet `S` whose
product `s_{w 1} s_{w 2} ⋯ s_{w n}` is `1`. -/
noncomputable def cogrowth [Fintype ι] (s : ι → G) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → ι => (List.ofFn fun j => s (w j)).prod = 1).card

/-- The spectral radius `ρ(G,S) = limsup (1/|S|) c(n)^{1/n}`. -/
noncomputable def spectralRadius [Fintype ι] (s : ι → G) : ℝ :=
  limsup (fun n : ℕ => 1 / (Fintype.card ι : ℝ) * (cogrowth s n : ℝ) ^ (1 / (n : ℝ))) atTop

/-- `X_{ρ,k}`: the set of spectral radii of groups with a symmetric list of `k` generators. -/
def XRhoK (k : ℕ) : Set ℝ :=
  {r | ∃ (G : Type) (_ : Group G) (s : Fin k → G), IsSymmGen s ∧ spectralRadius s = r}

/-- `X_ρ`: the union of the sets `X_{ρ,k}` for `k ≥ 1`. -/
def XRho : Set ℝ := {r | ∃ k : ℕ, 1 ≤ k ∧ r ∈ XRhoK k}

-- END SHARED BLOCK

end EverySpectralRadius
