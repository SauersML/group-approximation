/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXProjectiveSpaceModel

/-! # Entry calculus on the projection model of `ℂP^d` -/

@[expose] public section

noncomputable section

namespace K1Injectivity.AlgTop

open Matrix
open K1Injectivity.STW59

namespace CPn

variable {d : ℕ}

/-! ## 1. Entrywise identities for rank-one projections -/

section Entrywise

variable {n : Type*} [Fintype n] {q : Matrix n n ℂ}

/-- The idempotent law, read off entrywise. -/
theorem sum_mul (hq : IsStarProjection q) (x y : n) : (∑ c, q x c * q c y) = q x y := by
  have h := Matrix.mul_apply (M := q) (N := q) (i := x) (k := y)
  rw [hq.isIdempotentElem.eq] at h
  exact h.symm

end Entrywise

/-! ## 2. Points of `CP d` as matrices -/

/-- The `(a, b)` entry of the projection naming a point of `ℂP^d`. -/
abbrev entry (x : CP d) (a b : Fin (d + 1)) : ℂ :=
  (x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) a b

theorem isStarProjection_coe (x : CP d) :
    IsStarProjection (x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :=
  isStarProjection_of_mem_cpSet x.2

theorem trace_coe (x : CP d) : (x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ).trace = 1 :=
  trace_of_mem_cpSet x.2

theorem entry_symm (x : CP d) (a b : Fin (d + 1)) : entry x a b = star (entry x b a) :=
  proj_entry_symm (isStarProjection_coe x) a b

theorem entry_sum_mul (x : CP d) (a b : Fin (d + 1)) :
    (∑ c, entry x a c * entry x c b) = entry x a b :=
  sum_mul (isStarProjection_coe x) a b

theorem ext {x y : CP d} (h : ∀ a b, entry x a b = entry y a b) : x = y :=
  Subtype.ext (Matrix.ext h)

/-! ## 3. Continuity -/

theorem continuous_coe :
    Continuous fun x : CP d => (x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :=
  continuous_subtypeVal

theorem continuous_entry (a b : Fin (d + 1)) : Continuous fun x : CP d => entry x a b :=
  continuous_coe.matrix_elem a b

/-! ## 4. The base point -/

/-- The first standard basis vector of `ℂ^{d+1}`, spanning the line of the base point.
Given an explicit function type: `Pi.single` is dependently typed, and left to itself the
elaborator will not solve for the motive. -/
def baseVec (d : ℕ) : Fin (d + 1) → ℂ := Pi.single 0 1

@[simp] theorem baseVec_zero (d : ℕ) : baseVec d 0 = 1 := by
  simp [baseVec]

theorem baseVec_apply_of_ne {d : ℕ} {b : Fin (d + 1)} (hb : b ≠ 0) : baseVec d b = 0 := by
  simp [baseVec, hb]

theorem basePoint_unit (d : ℕ) : baseVec d ∈ unitVectors (Fin (d + 1)) := by
  rw [mem_unitVectors_iff]
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro b _ hb
    rw [baseVec_apply_of_ne hb]
    simp
  · intro h
    exact absurd (Finset.mem_univ (0 : Fin (d + 1))) h

/-- The base point `[1 : 0 : ⋯ : 0]` of `ℂP^d`, i.e. the projection onto the first
coordinate axis. -/
def basePoint (d : ℕ) : CP d :=
  ⟨rankOneProj (baseVec d), rankOneProj_mem_cpSet (basePoint_unit d)⟩

theorem basePoint_entry (d : ℕ) (a b : Fin (d + 1)) :
    entry (basePoint d) a b = baseVec d a * star (baseVec d b) := rfl

@[simp] theorem basePoint_entry_zero_zero (d : ℕ) : entry (basePoint d) 0 0 = 1 := by
  rw [basePoint_entry, baseVec_zero]
  simp

end CPn

end K1Injectivity.AlgTop
