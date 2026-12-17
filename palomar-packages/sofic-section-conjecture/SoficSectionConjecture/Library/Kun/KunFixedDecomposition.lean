/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kazhdan.KazhdanGenerators
public import SoficSectionConjecture.Library.Kun.KunDecomposition

/-!
# Kun decomposition on a prescribed generating set

After G. Kun, *On sofic approximations of Property (T) groups* (arXiv:1606.04471).
-/

@[expose] public section

namespace GroupApproximation
namespace KunFixedDecomposition

variable {G : Type} [Group G] [Infinite G]

/-- A finite symmetric generating set containing the identity supports Kun's
expander decomposition for every sofic approximation of a property-`(T)`
group. -/
theorem expanderDecomposition
    (hT : HasKazhdanPropertyT.{0, 0} G)
    (S : Finset G) (hone : 1 ∈ S)
    (hsymm : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (A : SoficApproximation G) :
    Nonempty (ExpanderDecomposition A S) := by
  obtain ⟨δ, hδ⟩ := KazhdanGenerators.exists_pair_on_generators hT S hsymm hgen
  let ε : ℝ := min δ 1
  have hεpos : 0 < ε := lt_min hδ.1 zero_lt_one
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεone : ε ≤ 1 := min_le_right _ _
  have hpair : IsKazhdanPair.{0, 0} G S ε := hδ.shrink hεpos hεδ
  exact KunDecomposition.exists_expanderDecomposition
    hpair S Finset.Subset.rfl hone hεone hsymm hgen A

end KunFixedDecomposition
end GroupApproximation
