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
# A left-orderable, locally indicable group that is not hyperlinear, so not sofic

I. Goldbring, S. Kunnawalkam Elayavalli, Y. Lodha, *Generic algebraic properties in spaces of
enumerated groups*, arXiv:2006.14048 (2020), Trans. Amer. Math. Soc. 376 (2023), 6245–6282,
Corollary 1.3.7, verbatim from version 4 (`𝒫` is a list of properties, among them left orderability
and local indicability; `𝒢_P` is the space of the enumerated groups with the property `P`):

> For any P ∈ 𝒫, either all groups in 𝒢_P are sofic or else the generic group in 𝒢_P is nonsofic.

D. Kielak, B. Sun, *Agrarian and ℓ²-Betti numbers of locally indicable groups, with a twist*,
Math. Ann. 390 (2024), 3567–3619, Introduction, after Corollary 1.3, verbatim:

> We remark that it is unclear whether the main result of [4] generalises our Theorem 4.4 as it is
> currently unknown if locally indicable groups are sofic.

`main_result` answers the second and decides the first for both properties: there is a finitely
generated group that is left-orderable and locally indicable, but not sofic. It is not even
hyperlinear, which says more, because sofic groups are hyperlinear.

`not_isHyperlinear_of_freeCopies` is the general test behind it. It can be used for other groups.

## Vocabulary

* `Group.FG` and `Subgroup.FG` are Mathlib's; `Multiplicative ℤ` is the group `ℤ`, written
  multiplicatively. `⁅⊤, ⊤⁆` is the commutator subgroup, and `Commute a b` means `a * b = b * a`.
* `IsLocallyIndicable` is the definition of Kielak and Sun (Introduction), and `IsLeftOrderable`
  that of Goldbring, Kunnawalkam Elayavalli and Lodha (Definition 3.3.1). By a theorem of Burns and
  Hale every locally indicable group is left-orderable. The theorem states both, and the proof does
  not use this.
* `IsSofic` and `IsHyperlinear` are the conditions of Theorems 3.5 and 3.6 in V. G. Pestov,
  *Hyperlinear and sofic groups: a brief guide*, arXiv:0804.3968v8, with the metrics of his
  Examples 2.3 and 2.7. He states that they are equivalent to his definitions by metric
  ultraproducts, and that the constant `1/4` is arbitrary (Remark 3.7). Kielak and Sun do not
  define "sofic"; we take the usual meaning.
* `FreeCopies` is new here. It is a list of data and equations in one group.

## Scope, mismatches and limitations

* Pestov's maps are defined on `F` only. Here they are defined on `G`, and nothing is asked outside
  `F`; this is the same.
* The step from `main_result` to the generic group is Corollary 1.3.7 itself. It is not in Lean.
* The proof may use only Lean's three standard axioms `propext`, `Classical.choice` and
  `Quot.sound`. No human expert has reviewed this work.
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

/-- There is a finitely generated group that is left-orderable and locally indicable, but not
hyperlinear, and so not sofic. -/
theorem main_result :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsLeftOrderable G ∧ IsLocallyIndicable G ∧
      ¬ IsHyperlinear G ∧ ¬ IsSofic G := by
  sorry

/-- **A test for groups that are not hyperlinear.** A group with the data `FreeCopies` is not
hyperlinear, and so not sofic, unless its central element is `1`. -/
theorem not_isHyperlinear_of_freeCopies (G : Type) [Group G] (H : FreeCopies G)
    (hc : H.central ≠ 1) : ¬ IsHyperlinear G ∧ ¬ IsSofic G := by
  sorry

end LocallyIndicableNonsofic
