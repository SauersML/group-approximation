/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# A full deck of cards on a product of networks mixes abruptly

Put a different card on every place of a finite network. For every pair of places `x, y` the two cards
there change places at rate `w x y`, independently (the interchange process). On a product of `n`
connected networks with at most `ℓ` places each, the order of the whole deck has **cutoff** in total
variation as `n` grows.

J. Hermon and J. Salez, *The interchange process on high-dimensional products* (arXiv:1905.02146; Ann.
Appl. Probab., 2021), proved that for products of graphs with `ℓ` places the mixing time is of order
`n`. Remark 1 is about the Hamming graphs, the hypercube included, where this gives pre-cutoff:

> Improving this to a true cutoff (i.e. `C_ℓ = c_ℓ`) remains a fascinating open problem.

The theorems here are `cutoff_hamming` (the question), `cutoff_hypercube` (two letters, at the time
`n log 2 / 4`), `cutoff_products` (all products, with any symmetric rates), and
`spectralGap_productRates` (the relaxation time in `cutoff_products` is that of the slowest factor).

## How the statements are read

* **Deck.** A permutation `σ` of the places: the card `σ x` lies at the place `x`. `deckLaw w t σ τ` is
  the entry of the exponential of `t` times the generator `deckGenerator w`.
* **Rate.** In `hammingRates` every edge of the Hamming graph rings at rate `1`.
* **Cutoff** (`HasCutoffAt`): for every `0 < δ < 1` the total variation distance from the uniform order
  tends to `1` at the time `(1 - δ) t n` and to `0` at the time `(1 + δ) t n`. That the distance does
  not increase with time, which covers `δ ≥ 1`, is not stated as a theorem.
* **Uniformity.** The networks and the starting order in `cutoff_products` are arbitrary for every `n`.

## Limits

* Only total variation. The bound for the chi-squared distance in the written proof is not stated.
* The number of places of a factor is bounded by the fixed number `ℓ`.
* Networks that are not products are not covered.
* No human expert has reviewed this work.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Challenge` and `Defs`)

set_option autoImplicit false

open Filter Topology
open Equiv (Perm)

namespace FullDeckCutoff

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
  map_add' f g := funext fun x =>
    (Finset.sum_congr rfl fun y _ =>
      show w x y * ((f x + g x) - (f y + g y)) =
          w x y * (f x - f y) + w x y * (g x - g y) from
        (congrArg (w x y * ·) (add_sub_add_comm (f x) (g x) (f y) (g y))).trans
          (mul_add _ _ _)).trans Finset.sum_add_distrib
  map_smul' c f := funext fun x =>
    (Finset.sum_congr rfl fun y _ =>
      show w x y * (c * f x - c * f y) = c * (w x y * (f x - f y)) from
        (congrArg (w x y * ·) (mul_sub c (f x) (f y)).symm).trans
          (mul_left_comm _ _ _)).trans (Finset.mul_sum _ _ _).symm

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

end FullDeckCutoff

-- END SHARED BLOCK

namespace FullDeckCutoff

open Equiv (Perm)

/-- **Cutoff for the whole deck on products.** For each `n` take `n` connected networks with between `2`
and `ℓ` places each and arbitrary symmetric rates; they may change with `n` in any way. Then the deck on
their product has cutoff in total variation, from every start, at half the relaxation time of one card
times the logarithm of the number of cards. -/
theorem cutoff_products
    (ℓ : ℕ) (V : ∀ n, Fin n → Type) [∀ n i, Fintype (V n i)] [∀ n i, DecidableEq (V n i)]
    (w : ∀ n i, V n i → V n i → ℝ) (hw : ∀ n i, IsNetwork (w n i))
    (h2 : ∀ n i, 2 ≤ Fintype.card (V n i)) (hℓ : ∀ n i, Fintype.card (V n i) ≤ ℓ)
    (σ : ∀ n, Perm (∀ i, V n i)) :
    HasCutoffAt (fun n t => deckDistance (productRates (w n)) t (σ n))
      (fun n => relaxationTime (productRates (w n)) * Real.log (Fintype.card (∀ i, V n i)) / 2) := by
  sorry

/-- **Hamming graphs.** For a fixed alphabet with `q ≥ 2` letters the deck of `q ^ n` cards on the words
of length `n` has cutoff at the time `n log q / (2 q)`. -/
theorem cutoff_hamming {A : Type} [Fintype A] [DecidableEq A]
    (hA : 2 ≤ Fintype.card A) (σ : ∀ n, Perm (Fin n → A)) :
    HasCutoffAt (fun n t => deckDistance (hammingRates A n) t (σ n))
      (fun n => n * Real.log (Fintype.card A) / (2 * Fintype.card A)) := by
  sorry

/-- **The hypercube.** The deck of `2 ^ n` cards on the hypercube has cutoff at the time `n log 2 / 4`. -/
theorem cutoff_hypercube
    (σ : ∀ n, Perm (Fin n → Bool)) :
    HasCutoffAt (fun n t => deckDistance (hammingRates Bool n) t (σ n))
      (fun n => n * Real.log 2 / 4) := by
  sorry

/-- **The gap of a product is the smallest gap of its factors.** So the relaxation time of one card on the
product is the largest relaxation time of a factor. -/
theorem spectralGap_productRates {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {w : ∀ i, W i → W i → ℝ}
    (hw : ∀ i, IsNetwork (w i)) (h2 : ∀ i, 2 ≤ Fintype.card (W i)) :
    IsLeast (Set.range fun i => spectralGap (w i)) (spectralGap (productRates w)) := by
  sorry

end FullDeckCutoff
