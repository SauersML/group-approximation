/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.Defs
import FullDeckCutoff.Main
import FullDeckCutoff.ModelTests

/-!
# A full deck of cards on a product of networks mixes abruptly

The four theorems of `Challenge.lean`, with the same definitions (`Defs.lean`) and the same
statements. The proofs are in `Main` and `ModelTests`; the upper bound is in `Upper`, the lower bound
in `Lower`, and the octopus inequality in `Octopus`.
-/

@[expose] public section

set_option autoImplicit false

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
      (fun n => relaxationTime (productRates (w n)) * Real.log (Fintype.card (∀ i, V n i)) / 2) :=
  products_cutoff ℓ V w hw h2 hℓ σ

/-- **Hamming graphs.** For a fixed alphabet with `q ≥ 2` letters the deck of `q ^ n` cards on the words
of length `n` has cutoff at the time `n log q / (2 q)`. -/
theorem cutoff_hamming {A : Type} [Fintype A] [DecidableEq A]
    (hA : 2 ≤ Fintype.card A) (σ : ∀ n, Perm (Fin n → A)) :
    HasCutoffAt (fun n t => deckDistance (hammingRates A n) t (σ n))
      (fun n => n * Real.log (Fintype.card A) / (2 * Fintype.card A)) :=
  hamming_cutoff hA σ

/-- **The hypercube.** The deck of `2 ^ n` cards on the hypercube has cutoff at the time `n log 2 / 4`. -/
theorem cutoff_hypercube
    (σ : ∀ n, Perm (Fin n → Bool)) :
    HasCutoffAt (fun n t => deckDistance (hammingRates Bool n) t (σ n))
      (fun n => n * Real.log 2 / 4) :=
  hypercube_cutoff σ

/-- **The gap of a product is the smallest gap of its factors.** So the relaxation time of one card on the
product is the largest relaxation time of a factor. -/
theorem spectralGap_productRates {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {w : ∀ i, W i → W i → ℝ}
    (hw : ∀ i, IsNetwork (w i)) (h2 : ∀ i, 2 ≤ Fintype.card (W i)) :
    IsLeast (Set.range fun i => spectralGap (w i)) (spectralGap (productRates w)) :=
  gap_productRates hw h2

end FullDeckCutoff
