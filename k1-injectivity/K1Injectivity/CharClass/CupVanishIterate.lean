/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernTotalRing
public import K1Injectivity.CharClass.CupVanishSub

/-! # A product over a finite cover vanishes -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity.CharClass

open CategoryTheory TopologicalSpace
open K1Injectivity.CharClass.LH

noncomputable section

variable {X : TopCat.{0}}

/-! ## 1. The top open -/

/-- The inclusion of the top open is an isomorphism. -/
def opTopIso (X : TopCat.{0}) : opSpace (⊤ : Opens X) ≅ X where
  hom := opIncl ⊤
  inv := TopCat.ofHom ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A class vanishing on the whole space vanishes. -/
theorem eq_zero_of_pull_opIncl_top {n : ℕ} {a : Hmod2 X n}
    (h : pull (opIncl (⊤ : Opens X)) n a = 0) : a = 0 := by
  have h' : pull (opTopIso X).hom n a = 0 := h
  calc a = pull (𝟙 X) n a := (pull_id n a).symm
    _ = pull ((opTopIso X).inv ≫ (opTopIso X).hom) n a := by rw [(opTopIso X).inv_hom_id]
    _ = pull (opTopIso X).inv n (pull (opTopIso X).hom n a) := pull_comp _ _ n a
    _ = pull (opTopIso X).inv n 0 := by rw [h']
    _ = 0 := pull_zero _ n

/-! ## 2. The ambient union as an equation -/

/-- The two-set theorem with the union supplied as an equation, so that the call
site never rewrites inside `opSpace`. -/
theorem pull_cup_eq_zero_of_eq_sup (A B W : Opens X) (hW : A ⊔ B = W) {p q : ℕ}
    (hpq : 0 < p + q) (a : Hmod2 X p) (b : Hmod2 X q)
    (ha : pull (opIncl A) p a = 0) (hb : pull (opIncl B) q b = 0) :
    pull (opIncl W) (p + q) (cup a b) = 0 := by
  subst hW
  exact pull_cup_eq_zero_of_sup A B hpq a b ha hb

/-! ## 3. The union of the first `k` members -/

/-- The union of the first `k` members of a family of opens. -/
def coverSup (U : ℕ → Opens X) (k : ℕ) : Opens X := (Finset.range k).sup U

theorem coverSup_one (U : ℕ → Opens X) : coverSup U 1 = U 0 := by
  rw [coverSup, Finset.range_one, Finset.sup_singleton]

theorem coverSup_succ (U : ℕ → Opens X) (k : ℕ) :
    coverSup U k ⊔ U k = coverSup U (k + 1) := by
  refine le_antisymm (sup_le (Finset.sup_le fun l hl => ?_) ?_) (Finset.sup_le fun l hl => ?_)
  · exact Finset.le_sup (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hl)))
  · exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self k))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hl) with h | rfl
    · exact le_sup_of_le_left (Finset.le_sup (Finset.mem_range.mpr h))
    · exact le_sup_right

end

end K1Injectivity.CharClass
