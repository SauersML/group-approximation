/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanMidFour
public import K1Injectivity.CharClass.SteenrodFourfoldA

/-! # The second composite, `B` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-! ## 1. `Φ` at an explicit index and total degree -/

/-- `Φ(e_i ⊗ σ)` read in total degree `m`, with `m` a free parameter.  The cut
combinatorics make it zero unless `m` is the degree it ought to be, so no
side-condition is carried. -/
def phiAtDeg (X : TopCat.{0}) (m i : ℕ) {N : ℕ} (σ : singularSimplices X N) :
    PairIdx X m →₀ ZMod 2 :=
  ∑ a ∈ Finset.range (m + 1), phiCell X m i a (m - a) σ

/-! ## 2. The totalised decomposable of the fourfold -/

/-- `u ⊗ v` in the fourfold, and `0` unless the two degrees sum to the total
one. -/
def padFour (X : TopCat.{0}) (k a b : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2 :=
  if h : a + b = k then
    tenElt (pairFreeCx X) (pairFreeCx X) (⟨(a, b), h⟩ : PairDeg k) u v
  else 0

theorem padFour_of_eq {X : TopCat.{0}} {k a b : ℕ} (h : a + b = k)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFour X k a b u v
      = tenElt (pairFreeCx X) (pairFreeCx X) (⟨(a, b), h⟩ : PairDeg k) u v :=
  dite_eq_left h

theorem padFour_of_ne {X : TopCat.{0}} {k a b : ℕ} (h : ¬ a + b = k)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFour X k a b u v = 0 :=
  dite_eq_right h

theorem padFour_zero_left {X : TopCat.{0}} (k a b : ℕ) (v : PairIdx X b →₀ ZMod 2) :
    padFour X k a b 0 v = 0 := by
  by_cases h : a + b = k
  · rw [padFour_of_eq h]
    exact tenElt_zero_left (pairFreeCx X) (pairFreeCx X) (⟨(a, b), h⟩ : PairDeg k) v
  · exact padFour_of_ne h 0 v

theorem padFour_add_left {X : TopCat.{0}} (k a b : ℕ)
    (u u' : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFour X k a b (u + u') v = padFour X k a b u v + padFour X k a b u' v := by
  by_cases h : a + b = k
  · rw [padFour_of_eq h, padFour_of_eq h, padFour_of_eq h]
    exact tenElt_add_left (pairFreeCx X) (pairFreeCx X) (⟨(a, b), h⟩ : PairDeg k) u u' v
  · rw [padFour_of_ne h, padFour_of_ne h, padFour_of_ne h, add_zero]

theorem padFour_zero_right {X : TopCat.{0}} (k a b : ℕ) (u : PairIdx X a →₀ ZMod 2) :
    padFour X k a b u 0 = 0 := by
  by_cases h : a + b = k
  · rw [padFour_of_eq h]
    exact tenElt_zero_right (pairFreeCx X) (pairFreeCx X) (⟨(a, b), h⟩ : PairDeg k) u
  · exact padFour_of_ne h u 0

theorem padFour_add_right {X : TopCat.{0}} (k a b : ℕ) (u : PairIdx X a →₀ ZMod 2)
    (v v' : PairIdx X b →₀ ZMod 2) :
    padFour X k a b u (v + v') = padFour X k a b u v + padFour X k a b u v' := by
  by_cases h : a + b = k
  · rw [padFour_of_eq h, padFour_of_eq h, padFour_of_eq h]
    exact tenElt_add_right (pairFreeCx X) (pairFreeCx X) (⟨(a, b), h⟩ : PairDeg k) u v v'
  · rw [padFour_of_ne h, padFour_of_ne h, padFour_of_ne h, add_zero]

/-! ## 3. The second composite -/

/-- One term of `B` **before the middle interchange**: the `p`-th summand, on one
basis element `σ' ⊗ σ''` of `Φ₀(σ)`.  The power of the generator on the second
factor is what the resolution's diagonal collapses to. -/
def compBPre (X : TopCat.{0}) (k i p N : ℕ) (r : PairIdx X N) :
    TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2 :=
  padFour X k (r.1.val.1 + p) (r.1.val.2 + (i - p))
    (phiAtDeg X (r.1.val.1 + p) p r.2.1)
    ((groupRingGen ^ p) • phiAtDeg X (r.1.val.2 + (i - p)) (i - p) r.2.2)

/-- One term of `B`.

**The middle interchange is not optional.** Without it the four slots are
grouped as the two factors of `Φ(e_p ⊗ σ')` against the two of
`t^p Φ(e_q ⊗ σ'')`, and the resulting map intertwines the generator with the
permutation that swaps *inside* each block rather than with the block swap the
fourfold carries. -/
def compBTerm (X : TopCat.{0}) (k i p N : ℕ) (r : PairIdx X N) :
    TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2 :=
  midSwap (singFreeCx X) (singFreeCx X) (singFreeCx X) (singFreeCx X) k
    (compBPre X k i p N r)

/-- **`B` on a basis element** `e_i ⊗ σ`, read in total degree `k`. -/
noncomputable def compBGen (X : TopCat.{0}) (k i : ℕ) {N : ℕ}
    (σ : singularSimplices X N) : TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2 :=
  ∑ p ∈ Finset.range (i + 1),
    Finsupp.linearCombination (ZMod 2) (compBTerm X k i p N) (phiZero X N σ)

/-- **The second composite of the Cartan comparison.**  `Λ`-linearity is by
construction: the source is free over `Λ`, so the extension from its basis is the
whole of linearity, and the block-swap action needs no separate argument. -/
noncomputable def compB (X : TopCat.{0}) (k : ℕ) :
    WTensorSMod X k →ₗ[GroupRingZ2]
      (TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2) :=
  Finsupp.linearCombination GroupRingZ2
    (fun b : Σ n : Fin (k + 1), stdSimplexTop n.val ⟶ X =>
      compBGen X k (k - b.1.val) ((simplexEquiv X b.1.val).symm b.2))

theorem compB_single (X : TopCat.{0}) (k : ℕ)
    (b : Σ n : Fin (k + 1), stdSimplexTop n.val ⟶ X) (c : GroupRingZ2) :
    compB X k (Finsupp.single b c)
      = c • compBGen X k (k - b.1.val) ((simplexEquiv X b.1.val).symm b.2) := by
  unfold compB
  simp

/-! ## 4. The degree-zero value -/

/-- `Φ₀` on a `0`-simplex, written as a decomposable of the pair complex. -/
theorem phiZero_degree_zero_tenElt (X : TopCat.{0}) (σ : singularSimplices X 0) :
    phiZero X 0 σ
      = tenElt (singFreeCx X) (singFreeCx X) (⟨(0, 0), rfl⟩ : PairDeg 0)
          (Finsupp.single σ 1) (Finsupp.single σ 1) := by
  rw [phiZero_degree_zero]
  exact (tenElt_single_single (singFreeCx X) (singFreeCx X)
    (⟨(0, 0), rfl⟩ : PairDeg 0) σ σ).symm

theorem compBGen_degree_zero (X : TopCat.{0}) (σ : singularSimplices X 0) :
    compBGen X 0 0 σ = fourDiagZero X σ := by
  unfold compBGen
  rw [Finset.sum_range_one, phiZero_degree_zero]
  have hlc : Finsupp.linearCombination (ZMod 2) (compBTerm X 0 0 0 0)
      (Finsupp.single (⟨⟨(0, 0), rfl⟩, (σ, σ)⟩ : PairIdx X 0) 1)
      = compBTerm X 0 0 0 0 (⟨⟨(0, 0), rfl⟩, (σ, σ)⟩ : PairIdx X 0) := by
    simp
  have hpre : compBPre X 0 0 0 0 (⟨⟨(0, 0), rfl⟩, (σ, σ)⟩ : PairIdx X 0)
      = tenElt (pairFreeCx X) (pairFreeCx X) (⟨(0, 0), rfl⟩ : PairDeg 0)
          (tenElt (singFreeCx X) (singFreeCx X) (⟨(0, 0), rfl⟩ : PairDeg 0)
            (Finsupp.single σ 1) (Finsupp.single σ 1))
          (tenElt (singFreeCx X) (singFreeCx X) (⟨(0, 0), rfl⟩ : PairDeg 0)
            (Finsupp.single σ 1) (Finsupp.single σ 1)) := by
    show padFour X 0 (0 + 0) (0 + (0 - 0)) (phiAtDeg X (0 + 0) 0 σ)
        ((groupRingGen ^ 0) • phiAtDeg X (0 + (0 - 0)) (0 - 0) σ) = _
    rw [pow_zero, one_smul, padFour_of_eq (show 0 + 0 = 0 from rfl)]
    show tenElt (pairFreeCx X) (pairFreeCx X) (⟨(0, 0), show 0 + 0 = 0 from rfl⟩ : PairDeg 0)
        (phiZero X 0 σ) (phiZero X 0 σ) = _
    rw [phiZero_degree_zero_tenElt]
  rw [hlc]
  show midSwap (singFreeCx X) (singFreeCx X) (singFreeCx X) (singFreeCx X) 0
      (compBPre X 0 0 0 0 (⟨⟨(0, 0), rfl⟩, (σ, σ)⟩ : PairIdx X 0)) = _
  rw [hpre, midSwap_tenElt4_single (singFreeCx X) (singFreeCx X) (singFreeCx X)
      (singFreeCx X) 0 0 0 0 0 0 0 rfl rfl rfl rfl σ σ σ σ]
  show tenElt (pairFreeCx X) (pairFreeCx X) (⟨(0, 0), show 0 + 0 = 0 from rfl⟩ : PairDeg 0)
      (tenElt (singFreeCx X) (singFreeCx X) (⟨(0, 0), rfl⟩ : PairDeg 0)
        (Finsupp.single σ 1) (Finsupp.single σ 1))
      (tenElt (singFreeCx X) (singFreeCx X) (⟨(0, 0), rfl⟩ : PairDeg 0)
        (Finsupp.single σ 1) (Finsupp.single σ 1)) = _
  rw [← phiZero_degree_zero_tenElt]
  rfl

/-- **The degree-zero normalisation.**  `B(e₀ ⊗ x) = x ⊗ x ⊗ x ⊗ x`, the same
element `compA_zero` produces. -/
theorem compB_zero (X : TopCat.{0})
    (φ : stdSimplexTop (0 : Fin (0 + 1)).val ⟶ X) :
    compB X 0 (Finsupp.single (⟨0, φ⟩ : Σ n : Fin (0 + 1), stdSimplexTop n.val ⟶ X) 1)
      = fourDiagZero X ((simplexEquiv X 0).symm φ) := by
  rw [compB_single, one_smul]
  exact compBGen_degree_zero X _

end

end Steenrod
end CharClass
end K1Injectivity
