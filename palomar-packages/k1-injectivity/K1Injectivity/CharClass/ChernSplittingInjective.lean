/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernWhitneyFlag

/-! # The splitting data from injectivity alone -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory Polynomial

noncomputable section

/-- The Leray–Hirsch
structure was never used for anything else. -/
def splittingDataOfInjective {N F : TopCat.{0}} {r : ℕ} {γ : ℕ → TotalH N}
    (proj : F ⟶ N) (hinj : Function.Injective (TotalH.map proj))
    (root : ℕ → Hmod2 F 2)
    (hroot : ∀ l : ℕ, ∃ (d : ℕ) (g : F ⟶ CPtop d) (h : Hmod2 (CPtop d) 2),
      root l = pull g 2 h)
    (hsplit : ∀ k : ℕ, TotalH.map proj (γ k)
      = esymmOn (Finset.range r) (fun l => TotalH.of F 2 (root l)) k) :
    Wu.SplittingData N F r γ where
  proj := proj
  root := root
  pull_injective := hinj
  sq_one_root := fun l => by
    obtain ⟨d, g, h, hg⟩ := hroot l
    rw [hg]
    exact CPn.sq_one_pull_eq_zero g h
  chern_split := hsplit

/-- The same with the flag space and the rank hidden. -/
theorem hasSplitting_of_injective {N F : TopCat.{0}} {r : ℕ} {γ : ℕ → TotalH N}
    (proj : F ⟶ N) (hinj : Function.Injective (TotalH.map proj))
    (root : ℕ → Hmod2 F 2)
    (hroot : ∀ l : ℕ, ∃ (d : ℕ) (g : F ⟶ CPtop d) (h : Hmod2 (CPtop d) 2),
      root l = pull g 2 h)
    (hsplit : ∀ k : ℕ, TotalH.map proj (γ k)
      = esymmOn (Finset.range r) (fun l => TotalH.of F 2 (root l)) k) :
    Wu.HasSplitting N γ :=
  ⟨F, r, ⟨splittingDataOfInjective proj hinj root hroot hsplit⟩⟩

/-- **The splitting principle from injectivity and the split relation.**  Whitney is
`chern_split_of_splitPoly`; this is the form the flag bundle can actually supply,
since it never mentions a Leray–Hirsch structure for the tower. -/
theorem hasSplitting_of_splitPoly_injective {N F P : TopCat.{0}}
    (D : LerayHirschData N P) (proj : F ⟶ N)
    (hinj : Function.Injective (TotalH.map proj))
    (r : ℕ) (hr : D.rank = r) (root : ℕ → Hmod2 F 2)
    (hroot : ∀ l : ℕ, ∃ (d : ℕ) (g : F ⟶ CPtop d) (h : Hmod2 (CPtop d) 2),
      root l = pull g 2 h)
    (hsplit : D.chernPolynomial.map (TotalH.map proj)
      = ∏ l ∈ Finset.range r, (X + C (TotalH.of F 2 (root l)))) :
    Wu.HasSplitting N D.chern :=
  hasSplitting_of_injective proj hinj root hroot
    (chern_split_of_splitPoly D proj r hr root hsplit)

end

end LH
end CharClass
end K1Injectivity
