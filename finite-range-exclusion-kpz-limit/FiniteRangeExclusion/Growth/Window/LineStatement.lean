/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Line.Powers
public import FiniteRangeExclusion.Growth.Window.RuleStatement

/-!
# The exclusion process on large rings: statement

A closed path on the ring `ZMod N` is read as a periodic front on the line (`unroll`).  So a function of
the heights at finitely many sites of the line can be used on every ring.  `shapes N` is the number of
closed paths with the height `0` at the site `0`.

`Statement.ringsConverge`: let the first function vanish if the height at `0` is large, up or down.
Then the correlation of finitely many such functions, each at its own time, for the exclusion process on
the ring converges as the ring grows.  It is the sum over all closed paths, divided by `shapes N`: the
shape has the uniform law and the height at `0` is counted.  Only rings of even length have closed paths.

That the generator on functions of finitely many heights determines an infinite particle system is
classical; see T. M. Liggett, *Interacting particle systems*, Springer 1985, chapter I.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Window

variable {N : ℕ}

/-- The periodic front that belongs to a closed path. -/
def unroll (h : RingHeight N) : Front :=
  ⟨fun x ↦ h.1 (x : ZMod N), by
    constructor
    · change Even (h.1 ((0 : ℤ) : ZMod N))
      rw [Int.cast_zero]
      exact h.2.1
    · intro x
      change h.1 ((x + 1 : ℤ) : ZMod N) = h.1 (x : ZMod N) + 1 ∨
        h.1 ((x + 1 : ℤ) : ZMod N) = h.1 (x : ZMod N) - 1
      rw [Int.cast_add, Int.cast_one]
      exact h.2.2 x⟩

theorem unroll_apply (h : RingHeight N) (x : ℤ) : unroll h x = h.1 (x : ZMod N) :=
  rfl

/-- The number of closed paths with the height `0` at the site `0`. -/
noncomputable def shapes (N : ℕ) : ℝ :=
  (Nat.card {h : RingHeight N // h.1 0 = 0} : ℝ)

/-- Functions of fronts with their times, read as functions of closed paths. -/
def pull (N : ℕ) (l : List ((Front → ℝ) × ℝ)) : List ((RingHeight N → ℝ) × ℝ) :=
  l.map fun g ↦ (fun h ↦ g.1 (unroll h), g.2)

namespace Statement

/-- **The correlations on the rings converge.** -/
def ringsConverge : Prop :=
  ∀ q : ℤ →₀ ℝ, (∀ v, 0 ≤ q v) → ∀ (S : Finset ℤ) (D B : ℝ) (F G : Front → ℝ) (t : ℝ)
    (l : List ((Front → ℝ) × ℝ)),
    (∀ E ∈ F :: G :: l.map Prod.fst, (∀ h, |E h| ≤ B) ∧ Line.Sees S E) →
    (∀ h : Front, D < |(h 0 : ℝ)| → F h = 0) → 0 ≤ t → (∀ g ∈ l, 0 ≤ g.2) →
    ∃ y : ℝ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |(shapes N)⁻¹ * ∑' h : RingHeight N, Sign.chain (exclusionRings N q).gen (pull N ((F, t) :: l))
        (fun h ↦ G (unroll h)) h - y| ≤ ε

end Statement

end FiniteRangeExclusion.Growth.Window
