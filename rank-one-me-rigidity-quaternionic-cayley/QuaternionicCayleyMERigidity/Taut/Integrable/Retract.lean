/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Algebra.HyperbolicGroup
public import QuaternionicCayleyMERigidity.Algebra.HyperbolicSlimTriangles

/-!
# Moving points towards a centre in a hyperbolic group

On a tree, let `m` be the point at distance `i` from `o` on the way from `o` to `y`. If one moves
every `y` towards `o` in such a way that `i` depends on the distance `d(o, y)` through a function
that is nondecreasing and does not increase distances, then distances between points do not grow. In
a hyperbolic group the same holds up to a multiple of `δ`, also if the centres differ a little
(`wordDist_retract_le`).
-/

set_option autoImplicit false

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

open QuaternionicCayleyMERigidity.Lib.WordMetric QuaternionicCayleyMERigidity.Lib.Hyperbolic

variable {H : Type*} [Group H] {T : Set H}

/-- `m` lies between `o` and `y` at distance `i` from `o`, and `m'` between `o'` and `y'` at
distance `i'` from `o'`. If `i` and `i'` differ by at most `d(y, y') + d(o, o')`, then
`d(m, m') ≤ d(y, y') + 2 d(o, o') + 4 δ`. -/
theorem wordDist_retract_le {δ : ℕ} (hT : IsSymmetricGeneratingSet T)
    (hδ : IsFourPointHyperbolic T δ) {o o' y y' m m' : H} {i i' : ℕ}
    (hm : wordDist T o m = i) (hmy : wordDist T o m + wordDist T m y = wordDist T o y)
    (hm' : wordDist T o' m' = i')
    (hmy' : wordDist T o' m' + wordDist T m' y' = wordDist T o' y')
    (h1 : i ≤ i' + wordDist T y y' + wordDist T o o')
    (h2 : i' ≤ i + wordDist T y y' + wordDist T o o') :
    wordDist T m m' ≤ wordDist T y y' + 2 * wordDist T o o' + 4 * δ := by
  have a1 := hδ m m' y' o
  have a2 := hδ m y' y o
  have c1 := wordDist_comm hT m o
  have c2 := wordDist_comm hT m' o
  have c3 := wordDist_comm hT y' o
  have c4 := wordDist_comm hT y o
  have c5 := wordDist_comm hT y' y
  have c6 := wordDist_comm hT o' o
  have t1 := wordDist_triangle hT o o' m'
  have t2 := wordDist_triangle hT o' o y'
  have t3 := wordDist_triangle hT o o' y'
  omega

/-- For every `i` there is a function that gives points at distance `i` from `o` on the way to
`y`. -/
theorem exists_pointAt (hT : IsSymmetricGeneratingSet T) :
    ∃ P : H → H → ℕ → H, ∀ o y i, i ≤ wordDist T o y →
      wordDist T o (P o y i) = i ∧
        wordDist T o (P o y i) + wordDist T (P o y i) y = wordDist T o y := by
  classical
  have h : ∀ (o y : H) (i : ℕ), ∃ p : H, i ≤ wordDist T o y →
      wordDist T o p = i ∧ wordDist T o p + wordDist T p y = wordDist T o y := by
    intro o y i
    by_cases hi : i ≤ wordDist T o y
    · obtain ⟨p, hp, hpi⟩ := exists_isBetween hT o y hi
      exact ⟨p, fun _ => ⟨hpi, hp⟩⟩
    · exact ⟨o, fun h => absurd h hi⟩
  choose P hP using h
  exact ⟨P, hP⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
