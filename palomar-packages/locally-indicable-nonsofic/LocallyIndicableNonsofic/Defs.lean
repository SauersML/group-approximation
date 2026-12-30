/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The definitions of the statements

The shared block repeats the definitions of `LocallyIndicableNonsofic/Challenge.lean` byte for byte. The proof files use this
copy, because the Challenge, whose theorems are not proved there, is imported by no file.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `LocallyIndicableNonsofic/Challenge.lean` and `LocallyIndicableNonsofic/Defs.lean`)

set_option autoImplicit false

namespace LocallyIndicableNonsofic

/-! ### The two properties of the group -/

/-- A group is locally indicable if every nontrivial finitely generated subgroup admits an
epimorphism onto `ℤ`. -/
def IsLocallyIndicable (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ

/-- A group is left-orderable if it has a linear order that is invariant under multiplication from
the left. -/
def IsLeftOrderable (G : Type) [Group G] : Prop :=
  ∃ _ : LinearOrder G, ∀ a b c : G, b ≤ c → a * b ≤ a * c

/-! ### Sofic and hyperlinear groups -/

/-- The normalized Hamming distance: the proportion of points where two permutations differ. -/
noncomputable def permDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) / n

/-- The normalized Hilbert–Schmidt distance of two unitary matrices. -/
noncomputable def hsDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  √((∑ i, ∑ j, ‖u.1 i j - v.1 i j‖ ^ 2) / n)

/-- A group is sofic if every finite subset has arbitrarily good approximations by permutations of
finite sets that keep distinct elements at distance at least `1/4` (Pestov, Theorem 3.5). -/
def IsSofic (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Equiv.Perm (Fin n)),
    (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → permDist (θ g * θ h) (θ (g * h)) < ε) ∧
      (1 ∈ F → permDist (θ 1) 1 < ε) ∧
        ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 / 4 ≤ permDist (θ x) (θ y)

/-- A group is hyperlinear if every finite subset has arbitrarily good approximations by unitary
matrices that keep distinct elements at distance at least `1/4` (Pestov, Theorem 3.6). -/
def IsHyperlinear (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Matrix.unitaryGroup (Fin n) ℂ),
    (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hsDist (θ g * θ h) (θ (g * h)) < ε) ∧
      (1 ∈ F → hsDist (θ 1) 1 < ε) ∧
        ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 / 4 ≤ hsDist (θ x) (θ y)

/-! ### The data of the test -/

/-- **The data of the test for groups that are not hyperlinear.** Think of a hotel with infinitely
many rooms and of one more place outside it. A finitely generated group `A` works in the hotel, and
a second copy of `A` works outside.

* `incl` maps `A` into the commutator subgroup of a group `P`. There are homomorphisms
  `copy k : P →* A`, one for each room `k`, and `everywhere : P →* A`, the map for all rooms. They
  need not be injective: only the equations below tie them to the rooms.
* Images of different rooms commute (H4), and `everywhere b * (copy k b)⁻¹` commutes with the image
  of `copy k` (H4).
* The copy outside, `swap⁻¹ * A * swap`, commutes with `A`, and `swap ^ 2` commutes with `A` (H1, H2).
  Conjugation by `carry k` takes the copy outside of `a` to `copy k (incl a)`, and `carry k`
  commutes with the images of `A` under `copy j` for the other rooms `j` (H3).
* `switch` commutes with `A`. One element of the copy outside multiplies it by `central`, which
  commutes with the whole group (H1, H2).

The copies are free in the sense that they need no new elements: they lie in `A`. No free group is
meant. -/
structure FreeCopies (G : Type) [Group G] where
  /-- the group that works in the hotel -/
  A : Subgroup G
  finGen : A.FG
  /-- the group that is copied into the rooms -/
  P : Type
  [groupP : Group P]
  /-- the map from `A` to `P`; it is injective, by `carry_copy` -/
  incl : A →* P
  /-- (H0) `A` goes into the commutator subgroup of `P` -/
  incl_mem : ∀ a, incl a ∈ ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆
  /-- the rooms -/
  Room : Type
  [infinite : Infinite Room]
  /-- the homomorphism of the room `k`; it need not be injective -/
  copy : Room → P →* A
  /-- the homomorphism for all rooms; it need not be injective -/
  everywhere : P →* A
  /-- `swap⁻¹ * a * swap` is the copy of `a` outside -/
  swap : G
  /-- `carry k` takes the copy outside to the room `k` -/
  carry : Room → G
  /-- the switch -/
  switch : G
  /-- the element whose copy outside multiplies the switch by `central` -/
  check : A
  /-- the element that goes to `1` in all good approximations -/
  central : G
  /-- (H1) `central` commutes with everything -/
  central_comm : ∀ g, Commute central g
  /-- (H1) the square of the swap commutes with `A` -/
  swap_sq_comm : ∀ a : A, Commute (swap ^ 2) (a : G)
  /-- (H2) `A` commutes with its copy outside -/
  outside_comm : ∀ a b : A, Commute (a : G) (swap⁻¹ * (b : G) * swap)
  /-- (H2) `A` commutes with the switch -/
  switch_comm : ∀ a : A, Commute (a : G) switch
  /-- (H2) the copy of `check` outside multiplies the switch by `central` -/
  check_switch : swap⁻¹ * (check : G) * swap * switch =
    central * switch * (swap⁻¹ * (check : G) * swap)
  /-- (H3) `carry k` takes the copy outside to the room `k` -/
  carry_copy : ∀ (k : Room) (a : A),
    carry k * (swap⁻¹ * (a : G) * swap) * (carry k)⁻¹ = copy k (incl a)
  /-- (H3) `carry j` commutes with the copies of `A` in all other rooms -/
  carry_comm : ∀ j k, j ≠ k → ∀ a : A, Commute (carry j) (copy k (incl a) : G)
  /-- (H4) copies in different rooms commute -/
  copy_comm : ∀ j k, j ≠ k → ∀ b b' : P, Commute (copy j b : G) (copy k b' : G)
  /-- (H4) what `everywhere b` does outside the room `k` is not felt in the room `k` -/
  everywhere_comm : ∀ (b : P) (k : Room) (b' : P),
    Commute ((everywhere b : G) * (copy k b : G)⁻¹) (copy k b' : G)

-- END SHARED BLOCK

-- for the proof files: the group `P` and the infinite set of rooms of given data are found by instance search
attribute [instance] FreeCopies.groupP FreeCopies.infinite

end LocallyIndicableNonsofic
