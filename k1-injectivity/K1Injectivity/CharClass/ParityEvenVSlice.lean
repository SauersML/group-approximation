/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ParityEvenStepDClosed
public import K1Injectivity.CharClass.SliceVGenerator

/-! # The even side's last input, stated about `V` and nothing else -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory
open scoped Matrix
open K1Injectivity.STW59

noncomputable section

set_option linter.unusedSectionVars false

variable {ℓ : ℕ}

/-! ## 1. The statement about `V` -/

/-- **The value of the Chern classes of `V` on the projective base.**  Mentions no
mapping torus and no clutching map: `V = 𝟏³ ⊕ H` over `∏_j ℂP^{d_j}` and its
generators, and nothing else. -/
def VSliceValue (dd : Fin ℓ → ℕ)
    (gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd))) : Prop :=
  KnTwo.ChernSliceValue (baseY dd)
    (LH.chernOf (vBundleY dd) (lixRank dd) (LH.rank_vBundleY_lixRank dd)
      (LH.one_le_lixRank dd)) gen dd

/-! ## 2. The bridge -/

/-- **The value for `V` gives the value for the restricted mapping torus.** -/
theorem lixSliceValue_of_vSliceValue (dd : Fin ℓ → ℕ)
    (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ) (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd)))
    (hval : VSliceValue dd gen) :
    LixSliceValue dd G hGc hGu gen := by
  intro q
  refine Eq.trans ?_ (hval q)
  exact congrArg
    (fun a : Hmod2 (KnTwo.YTop (baseY dd)) (2 * q) =>
      TotalH.of (KnTwo.YTop (baseY dd)) (2 * q) a)
    (LH.chernOf_lixSlice_eq_vBundleY dd G hGc hGu q)

/-! ## 3. The staged shape, and Lemma 2 -/

/-- **Step D's data at every stage**, over the value statement for `V`.  The
generators are existential and no longer depend on the mapping torus, since
`VSliceValue` does not mention it. -/
def data_of_vSliceValue
    (hval : ∀ j : ℕ, ∃ gen : Fin j → TotalH (KnTwo.YTop (baseY (LIX.lixDD j))),
      VSliceValue (LIX.lixDD j) gen) :
    ∀ j : ℕ,
      ∀ G : baseM (LIX.lixDD j) →
        Matrix (VIdx (LIX.lixDD j)) (VIdx (LIX.lixDD j)) ℂ,
        Continuous G → (∀ m, IsCornerUnitary (Vmat m) (G m)) →
        WuStepDLix (LIX.lixDD j)
          (lixChernOf (lixChern (LIX.lixDD j))
            (mappingTorus Vmat G circHoriz circHeight)) :=
  fun j G hGc hGu =>
    wuStepDLix_of_chernSliceValue (LIX.lixDD j) G hGc hGu (hval j).choose
      (lixSliceValue_of_vSliceValue (LIX.lixDD j) G hGc hGu (hval j).choose
        (hval j).choose_spec)

end

end CharClass
end K1Injectivity
