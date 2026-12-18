import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# A full deck of cards on a product of networks: the definitions

Cards sit on the places of a finite network, one card on each place. For every pair of places `x, y` the two cards there
change places at rate `w x y`, independently of the other pairs. This is the interchange process. The state is the order
of the whole deck, and `deckDistance` is its total variation distance from a uniformly random order.

Remark 1 of J. Hermon and J. Salez, *The interchange process on high-dimensional products* (arXiv:1905.02146), calls it
an open problem to show a true cutoff for the Hamming graphs, the hypercube included. The method of the lower bound, and
the lower bound for the hypercube with the constant that is sharp by `cutoff_hypercube`, are due to D. B. Wilson
(arXiv:math/0102193).

The theorems are in `GroupApproximation.FullDeck.Main`: `cutoff_products`, `cutoff_hamming` and `cutoff_hypercube`.
Tests of the definitions are in `GroupApproximation.FullDeck.Checks`; one of them says that the distance does not depend
on the order in which the deck starts.
-/

set_option autoImplicit false

open Filter Topology
open Equiv (Perm)

namespace GroupApproximation.FullDeck

noncomputable section

section Network

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The rates of a connected finite network: symmetric, not negative, and any two places are joined
by a path of pairs with positive rate. Values on the diagonal play no role. -/
structure IsNetwork (w : V → V → ℝ) : Prop where
  symm : ∀ x y, w x y = w y x
  nonneg : ∀ x y, 0 ≤ w x y
  connected : (SimpleGraph.fromRel fun x y => 0 < w x y).Connected

/-- The Laplacian of the network, the generator (with a minus sign) of the walk of one card:
`(Δ f) x = ∑ y, w x y * (f x - f y)`. -/
def laplacian (w : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := ∑ y, w x y * (f x - f y)
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- The spectral gap of one card: the smallest eigenvalue of the Laplacian that is not zero. -/
def spectralGap (w : V → V → ℝ) : ℝ :=
  sInf {μ : ℝ | μ ≠ 0 ∧ Module.End.HasEigenvalue (laplacian w) μ}

/-- The relaxation time of one card. -/
def relaxationTime (w : V → V → ℝ) : ℝ := (spectralGap w)⁻¹

/-- The generator of the interchange process. A deck is a permutation `σ` of the places: at the place `x`
lies the card `σ x`. Each unordered pair `x, y` rings at rate `w x y`, and then the two cards there change
places, so that `σ` becomes `σ * Equiv.swap x y`. The sum runs over ordered pairs, hence the factor
`1/2`; pairs `x, x` contribute nothing. -/
def deckGenerator (w : V → V → ℝ) : Matrix (Perm V) (Perm V) ℝ :=
  Matrix.of fun σ τ => (1 / 2) * ∑ x, ∑ y,
    w x y * ((if τ = σ * Equiv.swap x y then 1 else 0) - (if τ = σ then 1 else 0))

/-- The probability that the deck which starts as `σ` is `τ` at time `t`. -/
def deckLaw (w : V → V → ℝ) (t : ℝ) (σ τ : Perm V) : ℝ :=
  NormedSpace.exp (t • deckGenerator w) σ τ

/-- The total variation distance between the deck at time `t`, started in the order `σ`, and a deck in
uniformly random order. -/
def deckDistance (w : V → V → ℝ) (t : ℝ) (σ : Perm V) : ℝ :=
  (1 / 2) * ∑ τ, |deckLaw w t σ τ - 1 / (Fintype.card V).factorial|

end Network

/-- The product of networks. Two places that differ in the coordinate `i` only are joined at the rate
of the factor `i`; places that differ in more than one coordinate are not joined. For `x = y` the sum has only values
on the diagonals of the factors, which play no role. -/
def productRates {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, DecidableEq (V i)]
    (w : ∀ i, V i → V i → ℝ) (x y : ∀ i, V i) : ℝ :=
  ∑ i, if ∀ j, j ≠ i → x j = y j then w i (x i) (y i) else 0

/-- Cutoff at the times `t n`: for every fixed `0 < δ < 1` the distance `d n` tends to `1` at the time
`(1 - δ) * t n` and to `0` at the time `(1 + δ) * t n`. The distance from uniform does not increase with the time, so this
also covers all larger factors `1 + δ` with `δ ≥ 1`. -/
def HasCutoffAt (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    Tendsto (fun n => d n ((1 - δ) * t n)) atTop (𝓝 1) ∧
    Tendsto (fun n => d n ((1 + δ) * t n)) atTop (𝓝 0)

/-- The Hamming graph with rate `1` on each edge: words of length `n` over the alphabet `A`, neighbours differ in one
letter. For `A = Bool` this is the hypercube. -/
def hammingRates (A : Type) [DecidableEq A] (n : ℕ) (x y : Fin n → A) : ℝ :=
  if hammingDist x y = 1 then 1 else 0

end

end GroupApproximation.FullDeck
