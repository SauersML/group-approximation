import GroupApproximation.Sofic.AmenableActionSofic
import Mathlib

/-!
# Almost invariant finite sets, and towers of them

The definitions for the construction of a free ergodic action with the orbits of the odometer, for
every countably infinite amenable group.  `Invariant K δ F` says that the finite set `F` is almost
invariant under left multiplication by `K`.  A `FolnerTower` is a sequence of finite sets of
`2 ^ k n` points, each of them a disjoint union of pieces of the group, such that most copies of one
set lie inside single pieces of the next.
-/

open Finset

namespace NoQuantitativeDye

variable {G : Type} [Group G]

open Classical in
/-- The finite set `F` is not empty, and each `k ∈ K` moves at most the share `δ` of `F` out
of `F`. -/
def Invariant (K : Finset G) (δ : ℝ) (F : Finset G) : Prop :=
  F.Nonempty ∧ ∀ k ∈ K, (#{f ∈ F | k * f ∉ F} : ℝ) ≤ δ * #F

/-- The family `𝓕` contains sets that are as invariant as we like. -/
def Cofinal (𝓕 : Set (Finset G)) : Prop :=
  ∀ (K : Finset G) (δ : ℝ), 0 < δ → ∃ F ∈ 𝓕, Invariant K δ F

open Classical in
/-- The right translate `S c`. -/
noncomputable def tile (S : Finset G) (c : G) : Finset G :=
  S.image (· * c)

theorem mem_tile {S : Finset G} {c g : G} : g ∈ tile S c ↔ g * c⁻¹ ∈ S := by
  classical
  unfold tile
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rwa [mul_inv_cancel_right]
  · intro h
    exact ⟨g * c⁻¹, h, inv_mul_cancel_right g c⟩

theorem card_tile (S : Finset G) (c : G) : #(tile S c) = #S := by
  classical
  exact card_image_of_injective S (mul_left_injective c)

/-- In an amenable group there are finite sets that are as invariant as we like. -/
theorem cofinal_univ (h : GroupApproximation.Amenability.IsAmenable G) :
    Cofinal (Set.univ : Set (Finset G)) := by
  classical
  intro K δ hδ
  obtain ⟨F, hF, hK⟩ := GroupApproximation.AmenableActionSofic.exists_folner h K hδ
  refine ⟨F, Set.mem_univ F, hF, fun k hk ↦ le_trans (Nat.cast_le.2 (card_le_card ?_)) (hK k hk).le⟩
  intro f hf
  exact GroupApproximation.AmenableActionSofic.mem_boundary.2 (mem_filter.1 hf)

open Classical in
/-- A tower of finite sets of `2 ^ k n` points.  The point `v` of level `n` lies in the piece
`piece n v`, at the place `place n v` of the group.  The point `v + 2 ^ k n * j` of level `n + 1` is
the point `v` in the copy `j` of level `n`. -/
structure FolnerTower (G : Type) [Group G] where
  /-- the number of digits of a level -/
  k : ℕ → ℕ
  /-- the piece of a point -/
  piece : ℕ → ℕ → ℕ
  /-- the place of a point in its piece -/
  place : ℕ → ℕ → G
  /-- the points of level `n + 1` at which the step from level `n` is not a translation -/
  bad : ℕ → Finset ℕ
  strictMono_k : StrictMono k
  inj : ∀ n, ∀ v < 2 ^ k n, ∀ w < 2 ^ k n, piece n v = piece n w → place n v = place n w → v = w
  bad_lt : ∀ n, ∀ z ∈ bad n, z < 2 ^ k (n + 1)
  card_bad : ∀ n, (#(bad n) : ℝ) ≤ 4 * (1 / 2) ^ n * 2 ^ k (n + 1)
  /-- a good copy of level `n` lies in one piece -/
  same_piece : ∀ n, ∀ z < 2 ^ k (n + 1), ∀ w < 2 ^ k (n + 1), z ∉ bad n → w ∉ bad n →
    z / 2 ^ k n = w / 2 ^ k n → piece (n + 1) z = piece (n + 1) w
  /-- its pieces are moved by right translations -/
  ratio : ∀ n, ∀ z < 2 ^ k (n + 1), ∀ w < 2 ^ k (n + 1), z ∉ bad n → w ∉ bad n →
    z / 2 ^ k n = w / 2 ^ k n → piece n (z % 2 ^ k n) = piece n (w % 2 ^ k n) →
    place (n + 1) z * (place (n + 1) w)⁻¹ = place n (z % 2 ^ k n) * (place n (w % 2 ^ k n))⁻¹
  /-- most points can be moved by `g` inside their piece -/
  move : ∀ g : G, ∀ᶠ n in Filter.atTop, (#{v ∈ range (2 ^ k n) |
    ¬ ∃ w < 2 ^ k n, piece n w = piece n v ∧ place n w = g * place n v} : ℝ) ≤
      2 * (1 / 2) ^ n * 2 ^ k n

end NoQuantitativeDye
