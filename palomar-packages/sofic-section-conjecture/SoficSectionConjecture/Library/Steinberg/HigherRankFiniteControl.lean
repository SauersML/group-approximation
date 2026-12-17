/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.A2MagicHilbert
public import SoficSectionConjecture.Library.PropertyT.FreeAlgebraDegree
public import SoficSectionConjecture.Library.Steinberg.A2System

/-!
# Finite root control in every finite Steinberg rank

After M. Ershov and A. Jaikin-Zapirain, *Property (T) for noncommutative universal lattices*.
-/

@[expose] public section

namespace GroupApproximation
namespace SteinbergHigherRankFiniteControl

open SteinbergGroup

noncomputable section

variable (X : Type*) [Fintype X]

/-- Ordered distinct pairs in an arbitrary index type. -/
abbrev IndexedRoot (I : Type*) := {p : I × I // p.1 ≠ p.2}

/-- The embedding of a chosen ordered triple into `Fin n`. -/
def tripleEmbedding {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n where
  toFun := ![i, j, k]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

@[simp] theorem tripleEmbedding_zero {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tripleEmbedding i j k hij hik hjk 0 = i := rfl

@[simp] theorem tripleEmbedding_one {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tripleEmbedding i j k hij hik hjk 1 = j := rfl

@[simp] theorem tripleEmbedding_two {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tripleEmbedding i j k hij hik hjk 2 = k := rfl

end
end SteinbergHigherRankFiniteControl
end GroupApproximation
