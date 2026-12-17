/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.A2System
public import SoficSectionConjecture.Library.Steinberg.Basic

/-!
# The Steinberg root system of type A₂

After M. Ershov and A. Jaikin-Zapirain, *Property (T) for noncommutative universal lattices*.
-/

@[expose] public section

namespace GroupApproximation
namespace SteinbergGroup

open scoped commutatorElement

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

/-- The additive Steinberg root subgroup `Xᵢⱼ`. -/
def rootSubgroup (i j : I) (hij : i ≠ j) :
    Subgroup (SteinbergGroup I R) where
  carrier := Set.range (x i j hij)
  one_mem' := ⟨0, x_zero i j hij⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (x_mul i j hij a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, x_neg i j hij a⟩

/-- The union of all Steinberg root subgroups. -/
def rootSet : Set (SteinbergGroup I R) :=
  {g | ∃ (i j : I) (hij : i ≠ j), g ∈ rootSubgroup i j hij}

end SteinbergGroup
end GroupApproximation
