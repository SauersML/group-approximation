/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXBundlePair
public import K1Injectivity.CharClass.ThomStepCOdd

/-! # The Thom-class datum at the mapping-torus bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59

namespace K1Injectivity.CharClass

noncomputable section

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-- **The Thom class of the mapping-torus bundle pair**, as the class whose top
Leray–Hirsch coefficient is `x`.  Built from the degreewise identification, which
is the `ThomDeg` data; no topology enters here. -/
def lixThomClass (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (n r : ℕ) {M : Fin (r + 1) → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module (ZMod 2) (M i)]
    (g : ∀ i : Fin r, M (Fin.last r) →ₗ[ZMod 2] M i.castSucc)
    (jm : ↥(relCohomology (ZMod 2) (lixTotalPair hGc hGu) (lixPuncturedInTotal hGc hGu) n)
      →ₗ[ZMod 2] (∀ i, M i))
    (hinj : Function.Injective jm)
    (hrange : LinearMap.range jm = LinearMap.ker (ThomDeg.restrictMap g))
    (x : M (Fin.last r)) :
    ↥(relCohomology (ZMod 2) (lixTotalPair hGc hGu) (lixPuncturedInTotal hGc hGu) n) :=
  (ThomDeg.thomEquiv g jm hinj hrange).symm x

/-- **The Thom class is nonzero.** It uses only
the degreewise identification, so it is free once that exists. -/
theorem lixThomClass_ne_zero (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) (n r : ℕ) {M : Fin (r + 1) → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module (ZMod 2) (M i)]
    (g : ∀ i : Fin r, M (Fin.last r) →ₗ[ZMod 2] M i.castSucc)
    (jm : ↥(relCohomology (ZMod 2) (lixTotalPair hGc hGu) (lixPuncturedInTotal hGc hGu) n)
      →ₗ[ZMod 2] (∀ i, M i))
    (hinj : Function.Injective jm)
    (hrange : LinearMap.range jm = LinearMap.ker (ThomDeg.restrictMap g))
    {x : M (Fin.last r)} (hx : x ≠ 0) :
    lixThomClass hGc hGu n r g jm hinj hrange x ≠ 0 :=
  thomClass_ne_zero g jm hinj hrange hx

end

end K1Injectivity.CharClass
