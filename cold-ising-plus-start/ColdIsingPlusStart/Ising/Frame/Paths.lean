/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.ConditionalMeans
public import ColdIsingPlusStart.Ising.Frame.Surface

/-!
# The frame: typical interfaces, and the paths that remove a group

A group of walls is removed from an interface by flipping one site at a time.  This is possible
without a large loss for *typical* interfaces: their groups are small, and not much of them can be
seen from one place.  The statement `TypicalPaths` says what a class of typical interfaces has to
satisfy.  How the class is chosen is not part of it.

* `LabelledPaths`: paths from the interfaces of a class to the same interfaces without one of their
  groups.  The conditions are those of `sum_paths_le_of_labels` in `Ising/ConditionalMeans`.
* `LabelledPaths.sum_le`: what this theorem gives for them.
* `TypicalPaths`: a class of interfaces that is closed under the removal of a group, stays close to
  the level, has nearly full probability, and has such paths.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours Bubbles

variable {k : ℕ}

/-- An interface together with one of its groups of walls. -/
abbrev Pairs (k : ℕ) : Type :=
  (_ : Finset (Site (k + 1))) × Finset (Walls.Cell k → Walls.Col)

open scoped Classical in
/-- **Paths with labels.**  For each interface `U` in `T` and each of its groups `G` there is a path
`W (U, G) 0, W (U, G) 1, …` from `U` to `remove U G`.  In each step the set stays the same or
changes at one site `v`.  The number `K` bounds the lengths, the loss of probability, and the
numbers of steps, labels and sets that are counted in the last three conditions. -/
structure LabelledPaths (β : ℝ) (D : Finset (Site (k + 1))) (T : Finset (Finset (Site (k + 1))))
    (K : ℕ) {Lab : Type} (len : Pairs k → ℕ) (W : Pairs k → ℕ → Finset (Site (k + 1)))
    (v : Pairs k → ℕ → Site (k + 1)) (label : Pairs k → ℕ → Lab) : Prop where
  first : ∀ i ∈ T.sigma groupsOf, W i 0 = i.1
  last : ∀ i ∈ T.sigma groupsOf, W i (len i) = remove i.1 i.2
  short : ∀ i ∈ T.sigma groupsOf, len i ≤ K
  inside : ∀ i ∈ T.sigma groupsOf, ∀ j ≤ len i, W i j ⊆ D
  step : ∀ i ∈ T.sigma groupsOf, ∀ j < len i, W i (j + 1) = W i j ∨
    v i j ∈ D ∧ W i (j + 1) = symmDiff (W i j) {v i j}
  mass : ∀ i ∈ T.sigma groupsOf, ∀ j ≤ len i,
    massOf β (ground k) D (W i 0) ≤ K * massOf β (ground k) D (W i j)
  /-- At most `K` steps have a given label and begin at a given set; the same for the ends. -/
  starts : ∀ r : ℕ, r ≤ 1 → ∀ (l : Lab) (V : Finset (Site (k + 1))),
    (((T.sigma groupsOf).sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      label q.1 q.2 = l ∧ W q.1 (q.2 + r) = V).card ≤ K
  /-- At most `K` labels belong to steps that change a given site. -/
  labels : ∀ x ∈ D, ((((T.sigma groupsOf).sigma fun i ↦ Finset.range (len i)).filter fun q ↦
    W q.1 (q.2 + 1) ≠ W q.1 q.2 ∧ v q.1 q.2 = x).image fun q ↦ label q.1 q.2).card ≤ K
  /-- A configuration contains at most `K` of the sets at which the steps with a given label begin;
  the same for the ends. -/
  sets : ∀ r : ℕ, r ≤ 1 → ∀ V ⊆ D, ∀ l : Lab,
    ((((T.sigma groupsOf).sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      label q.1 q.2 = l ∧ Carries (ground k) V (W q.1 (q.2 + r))).image
        fun q ↦ W q.1 (q.2 + r)).card ≤ K

/-- **What the paths give.**  The squares of the changes of the conditional mean when a group is
removed, summed over the interfaces in `T` and their groups, are bounded by the energy. -/
theorem LabelledPaths.sum_le (hk : 1 ≤ k) {β : ℝ} (hβ : coldFrom (k + 1) ≤ β)
    {D : Finset (Site (k + 1))} (hD : Escapes (ground k) D) {T : Finset (Finset (Site (k + 1)))}
    {K : ℕ} {Lab : Type} {len : Pairs k → ℕ} {W : Pairs k → ℕ → Finset (Site (k + 1))}
    {v : Pairs k → ℕ → Site (k + 1)} {label : Pairs k → ℕ → Lab}
    (h : LabelledPaths β D T K len W v label) {f : Finset (Site (k + 1)) → ℝ} {a b : ℝ}
    (hf : Within f a b) {n : ℕ} (hn : 2 * (k + 1) ≤ n) :
    ∑ i ∈ T.sigma groupsOf, massOf β (ground k) D i.1 *
        (meanOf β (ground k) D f i.1 - meanOf β (ground k) D f (remove i.1 i.2)) ^ 2 ≤
      6 * (K : ℝ) ^ 5 *
        (6 * (D.card : ℝ) ^ 3 * Real.exp (3 * β * n) * flipEnergy β (ground k) D f +
          2 * (D.card : ℝ) ^ 2 * Real.exp (-(β - coldFrom (k + 1)) * n) * (b - a) ^ 2) := by
  have h₁ := sum_paths_le_of_labels (by omega) hβ hD (fun V _ ↦ hf V) hn (T.sigma groupsOf) label
    h.short h.inside h.step h.mass h.starts h.labels h.sets
  refine le_trans (le_of_eq ?_) h₁
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h.first i hi, h.last i hi]

/-- **Typical interfaces.**  There is a class `T` of interfaces with the following properties.
(i) If a group is removed from an interface in `T`, the result is in `T`.
(ii) The interfaces in `T` stay within `C * log L / 4` of the level.
(iii) An interface is seldom not in `T`.
(iv) For the groups of the interfaces in `T` there are paths with labels, and the number `K` for
them is at most `L ^ (c * β)`.
The constant `c` is chosen before `C`.  So the loss from the paths is small in comparison with the
gain from contours with `C * log L` plaquettes. -/
def TypicalPaths (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ AtScales fun C β L ↦ ∀ (Q : Finset (Site k)) (H : ℕ) (D : Finset (Site (k + 1))),
    Sizes k L H L Q → IsRegion Q H (C * Real.log L / 2) D → D.card ≤ L ^ (k + 2) →
      ∃ T ⊆ capped L (cylinder Q H H),
        (∀ U ∈ T, ∀ G ∈ groupsOf U, remove U G ∈ T) ∧
        (∀ U ∈ T, InSlab (C * Real.log L / 4) U) ∧
        chance (capped L (cylinder Q H H)) (surfaceWeight β Q H) (fun U ↦ U ∉ T) ≤
          (L : ℝ) ^ (c - β / c) ∧
        ∃ (K : ℕ) (Lab : Type) (len : Pairs k → ℕ) (W : Pairs k → ℕ → Finset (Site (k + 1)))
          (v : Pairs k → ℕ → Site (k + 1)) (label : Pairs k → ℕ → Lab),
          (K : ℝ) ≤ (L : ℝ) ^ (c * β) ∧ LabelledPaths β D T K len W v label

end ColdIsing.Frame
