import GroupApproximation.KunThom.CompressorNormalizationAssembly
import GroupApproximation.Sofic.SoficTransfer
import GroupApproximation.Kazhdan.Kazhdan
import Mathlib.GroupTheory.Finiteness

/-!
# Interfaces for the theorem on ergodic centralizers

Three notions that pass from one step of the proof to the next.

* `UniformlyErgodic A S ρ`: in the sofic approximation `A`, every set of middle proportion is
  moved by a definite proportion by a permutation that commutes with the generators `S` up to
  the error `ρ`. This is what an ergodic centralizer gives (`Sequence.lean`).
* `CentralizerModel A S ρ`: after a negligible enlargement of the finite sets there are finite
  permutation groups that almost commute with the whole approximation and contain, up to small
  changes, all permutations that commute with `S` up to `ρ`. This is the theorem of Alekseev and
  Thom on centralizers of Kazhdan groups, in a form with sequences (`KazhdanCentralizer.lean`).
* `FreeModel φ`: exact finite models of a group with an endomorphism `φ`, in which every element
  acts freely and `φ` is almost implemented by permutations (`FreeModels.lean`).
-/

open Filter GroupApproximation

namespace KerrLi

/-- A finitely generated group is countable. -/
theorem countable_of_fg {G : Type*} [Group G] (h : Group.FG G) : Countable G := by
  obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 h
  have hmk : Function.Surjective (FreeGroup.mk : List (α × Bool) → FreeGroup α) := by
    intro x
    exact Quot.exists_rep x
  exact (hφ.comp hmk).countable

/-- Every set of proportion between `δ` and `1 - δ` is moved by a proportion of at least `η` by a
permutation that commutes with `S` up to `ρ n`. -/
def UniformlyErgodic {G : Type} [Group G] (A : SoficApproximation G) (S : Finset G)
    (ρ : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ Y : Finset (A.model n),
    δ * Fintype.card (A.model n) ≤ Y.card →
    (Y.card : ℝ) ≤ (1 - δ) * Fintype.card (A.model n) →
      ∃ v : Equiv.Perm (A.model n),
        (∀ s ∈ S, hammingDistance (A.model n) (v * A.map n s) (A.map n s * v) ≤ ρ n) ∧
        η * Fintype.card (A.model n) ≤ ((Y.filter fun x ↦ v x ∉ Y).card : ℝ)

/-- Finite permutation groups `𝒜 n` on slightly larger sets that describe all permutations
commuting with `S` up to the error `ρ`. -/
structure CentralizerModel {B : Type} [Group B] (A : SoficApproximation B) (S : Finset B)
    (ρ : ℕ → ℝ) where
  /-- The approximation on the larger sets. -/
  A' : SoficApproximation B
  /-- The inclusion of the old sets in the larger ones. -/
  e : ∀ n, A.model n ↪ A'.model n
  /-- The finite permutation groups. -/
  𝒜 : ∀ n, Subgroup (Equiv.Perm (A'.model n))
  /-- The enlargement is negligible. -/
  card_close : Vanishing fun n ↦
    ((Fintype.card (A'.model n) : ℝ) - Fintype.card (A.model n)) / Fintype.card (A.model n)
  /-- The new permutations extend the old ones. -/
  map_e : ∀ n b x, A'.map n b (e n x) = e n (A.map n b x)
  /-- The groups almost commute with the approximation, uniformly. -/
  commutes : ∀ (b : B) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ a ∈ 𝒜 n,
    hammingDistance (A'.model n) (a * A'.map n b) (A'.map n b * a) ≤ ε
  /-- Every sequence that commutes with `S` up to `ρ` is close to a sequence from the groups. -/
  exhausts : ∀ v : ∀ n, Equiv.Perm (A.model n),
    (∀ n, ∀ s ∈ S, hammingDistance (A.model n) (v n * A.map n s) (A.map n s * v n) ≤ ρ n) →
    ∃ a : ∀ n, Equiv.Perm (A'.model n), (∀ n, a n ∈ 𝒜 n) ∧
      Vanishing fun n ↦
        ((Finset.univ.filter fun x : A.model n ↦ a n (e n x) ≠ e n (v n x)).card : ℝ) /
          Fintype.card (A.model n)

/-- Exact free finite models of `B`, with permutations that almost implement `φ`. -/
structure FreeModel {B : Type} [Group B] (φ : B →* B) where
  /-- The finite sets. -/
  W : ℕ → FiniteModel
  card_pos : ∀ n, 0 < Fintype.card (W n)
  /-- Groups that act freely. -/
  H : ∀ n, Subgroup (Equiv.Perm (W n))
  free : ∀ n, ∀ h ∈ H n, ∀ x, h x = x → h = 1
  /-- The representatives of the elements of `B`. -/
  r : ∀ n, B → Equiv.Perm (W n)
  r_mem : ∀ n b, r n b ∈ H n
  r_mul : ∀ b c : B, ∀ᶠ n in atTop, r n (b * c) = r n b * r n c
  r_ne : ∀ b : B, b ≠ 1 → ∀ᶠ n in atTop, r n b ≠ 1
  /-- The permutations that almost implement `φ`. -/
  τ : ∀ n, Equiv.Perm (W n)
  τ_r : ∀ b : B, Vanishing fun n ↦
    hammingDistance (W n) (τ n * r n b) (r n (φ b) * τ n)

end KerrLi
