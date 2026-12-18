/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Attach
public import HenryConjecture641.Steiner.Part

/-!
# Functors on `νK` lift through trivial fibrations

Let `L` be a closed part of the good complex `K`. A functor on `νL` with values in `E` extends to
`νK` over a given functor to `C`, if `p : E ⟶ C` is a trivial fibration (`exists_lift`). For `νK` is
`νL` with free cells added one after the other (`steiner_attach`), and a free cell can be lifted.

The freeness is R. Steiner's, arXiv:math/0403237, Theorem 5.6; trivial fibrations are taken as in
S. Henry, arXiv:1807.02627, 6.1.8.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

open DirCx

/-- The induction, on the number `n` of basis elements that are missing in `L`. -/
theorem exists_lift_of_card {K : DirCx} (hK : K.Good) {E C : NUCat.{0}} {p : E ⟶ C}
    (hp : NUCat.TrivFib p) (g : K.nu hK ⟶ C) (n : ℕ) :
    ∀ (L : DirCx) (hL : L.Good) (i : Incl L K) (f : L.nu hL ⟶ E),
      Fintype.card K.B = Fintype.card L.B + n → f ≫ p = i.functor hL hK ≫ g →
      ∃ l : K.nu hK ⟶ E, i.functor hL hK ≫ l = f ∧ l ≫ p = g := by
  induction n with
  | zero =>
    intro L hL i f hn h
    obtain ⟨j, hij, hji⟩ := i.exists_inverse
      ((Fintype.bijective_iff_injective_and_card i.toFun).2 ⟨i.inj, hn.symm⟩).2
    have e₁ : i.functor hL hK ≫ j.functor hK hL = 𝟙 (L.nu hL) := by
      rw [← Incl.functor_trans, hij, Incl.functor_refl]
    have e₂ : j.functor hK hL ≫ i.functor hL hK = 𝟙 (K.nu hK) := by
      rw [← Incl.functor_trans, hji, Incl.functor_refl]
    refine ⟨j.functor hK hL ≫ f, ?_, ?_⟩
    · rw [← Category.assoc, e₁, Category.id_comp]
    · rw [Category.assoc, h, ← Category.assoc, e₂, Category.id_comp]
  | succ n ih =>
    intro L hL i f hn h
    have hns : ¬Function.Surjective i.toFun := fun hs => by
      have := Fintype.card_le_of_surjective i.toFun hs
      omega
    obtain ⟨M, hM, i', j, b, hb, hij, hc⟩ := i.exists_step hK hns
    have e : i.functor hL hK = i'.functor hL hM ≫ j.functor hM hK :=
      (congrArg (fun q : Incl L K => q.functor hL hK) hij).symm.trans
        (Incl.functor_trans i' j hL hM hK)
    obtain ⟨σ, hσ⟩ := steiner_attach L M hL hM i' b hb
    have h' : i'.functor hL hM ≫ (j.functor hM hK ≫ g) = f ≫ p := by
      rw [← Category.assoc, ← e, h]
    obtain ⟨k, hk, hkp⟩ := hσ.lift hp f (j.functor hM hK ≫ g) h'
    obtain ⟨l, hl, hlp⟩ := ih M hM j k (by omega) hkp
    refine ⟨l, ?_, hlp⟩
    rw [e, Category.assoc, hl]
    exact hk

/-- **Lifting through a trivial fibration.** For a closed part `L` of a good complex `K`, every
commutative square from `νL ⟶ νK` to a trivial fibration has a diagonal. -/
theorem exists_lift {L K : DirCx} (i : Incl L K) (hL : L.Good) (hK : K.Good) {E C : NUCat.{0}}
    {p : E ⟶ C} (hp : NUCat.TrivFib p) (f : L.nu hL ⟶ E) (g : K.nu hK ⟶ C)
    (h : f ≫ p = i.functor hL hK ≫ g) :
    ∃ l : K.nu hK ⟶ E, i.functor hL hK ≫ l = f ∧ l ≫ p = g := by
  have hn := Fintype.card_le_of_injective i.toFun i.inj
  exact exists_lift_of_card hK hp g (Fintype.card K.B - Fintype.card L.B) L hL i f (by omega) h

end HenryConjecture641.Lib
