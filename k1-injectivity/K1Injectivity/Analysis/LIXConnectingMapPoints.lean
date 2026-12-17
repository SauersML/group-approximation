/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXBlockProjections

/-! # The dense point sequence of the STW LIX tower -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace STW59

open scoped Matrix

noncomputable section

/-! ### Separability of the base spaces -/

instance instSecondCountableMatrix (m n : Type*) [Countable m] [Countable n] :
    SecondCountableTopology (Matrix m n ℂ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℂ))

instance CP.instSecondCountableTopology (d : ℕ) : SecondCountableTopology (CP d) :=
  inferInstanceAs (SecondCountableTopology ↥(cpSet d))

instance sphereFour.instSecondCountableTopology :
    SecondCountableTopology ↥sphereFour :=
  inferInstanceAs (SecondCountableTopology ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))

/-! ### `X_∞` and the truncations -/

abbrev baseXinf : Type := ↥sphereFour × (∀ j : ℕ, CP (stageRank j))

instance baseXinf.instNonempty : Nonempty baseXinf := inferInstance

instance baseXinf.instSeparableSpace : TopologicalSpace.SeparableSpace baseXinf :=
  inferInstance

/-- The truncation `X_∞ → X_i`. -/
def truncate (i : ℕ) : C(baseXinf, baseX i) :=
  ⟨fun w => (w.1, fun j => w.2 (j : ℕ)), by
    refine Continuous.prodMk continuous_fst (continuous_pi fun j => ?_)
    exact (continuous_apply ((j : ℕ))).comp continuous_snd⟩

@[simp]
theorem truncate_apply (i : ℕ) (w : baseXinf) :
    truncate i w = (w.1, fun j : Fin i => w.2 (j : ℕ)) := rfl

/-- Truncation is compatible with the coordinate projections of the tower. -/
theorem basePr_truncate {k i : ℕ} (h : k ≤ i) (w : baseXinf) :
    basePr h (truncate i w) = truncate k w := rfl

theorem truncate_surjective (i : ℕ) : Function.Surjective (truncate i) := by
  classical
  rintro ⟨y1, y2⟩
  refine ⟨⟨y1, fun j : ℕ => if hj : j < i then y2 ⟨j, hj⟩ else Classical.arbitrary _⟩, ?_⟩
  exact Prod.ext rfl (funext fun j => dite_eq_left j.2)

/-! ### The points `x_i` -/

/-- A dense sequence in `X_∞`. -/
def infDenseSeq : ℕ → baseXinf := TopologicalSpace.denseSeq baseXinf

theorem denseRange_infDenseSeq : DenseRange infDenseSeq :=
  TopologicalSpace.denseRange_denseSeq baseXinf

def stagePoint (i : ℕ) : baseX i := truncate i (infDenseSeq (Nat.unpair i).2)

theorem stagePoint_def (i : ℕ) :
    stagePoint i = truncate i (infDenseSeq (Nat.unpair i).2) := rfl

/-- **Every tail of `{π_{k,i}(x_i)}` meets every nonempty open set of `X_k`.** -/
theorem exists_stagePoint_mem_of_isOpen {k : ℕ} {U : Set (baseX k)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ (i : ℕ) (h : k ≤ i), basePr h (stagePoint i) ∈ U := by
  have hopen : IsOpen ((truncate k) ⁻¹' U) := hU.preimage (truncate k).continuous
  obtain ⟨y, hy⟩ := hne
  obtain ⟨w, hw⟩ := truncate_surjective k y
  have hne' : ((truncate k) ⁻¹' U).Nonempty := ⟨w, by
    rw [Set.mem_preimage, hw]
    exact hy⟩
  obtain ⟨n, hn⟩ := denseRange_infDenseSeq.exists_mem_open hopen hne'
  refine ⟨Nat.pair k n, Nat.left_le_pair k n, ?_⟩
  rw [stagePoint_def, Nat.unpair_pair, basePr_truncate]
  exact hn

end

end STW59
end K1Injectivity
