/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeftOrderableLaw.Defs
public import LeftOrderableLaw.NearTop
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# A law gives short relations between any two elements

A free group of finite rank lies in the free group of rank two (`exists_free_embedding`).  So a law
in any number of letters gives a law in two letters, and then any two elements of the group satisfy
a nontrivial relation whose length is the length of this law (`SatisfiesLaw.hasShortRelations`).

The converse holds too and is not proved here: only finitely many words of bounded length are
involved, and their normal closures in the free group of rank two have a nontrivial element in
common, which is a law.
-/

@[expose] public section

set_option autoImplicit false

namespace LeftOrderableLaw

/-- The shift of the letters of a free group with one letter for each integer. -/
def shift : MulAut (FreeGroup ℤ) := FreeGroup.freeGroupCongr (Equiv.addRight 1)

theorem shift_pow (n : ℕ) : (shift ^ n) (FreeGroup.of 0) = FreeGroup.of (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    simp [shift]

/-- **A free group of finite rank lies in the free group of rank two.**  The letters go to
`bⁱ a b⁻ⁱ`.  In the group of all shifts of a free group on the integers, `a` and `b` can be taken
as the letter `0` and the shift, and then `bⁱ a b⁻ⁱ` is the letter `i`. -/
theorem exists_free_embedding (m : ℕ) :
    ∃ j : FreeGroup (Fin m) →* FreeGroup (Fin 2), Function.Injective j := by
  obtain ⟨ψ, h1, h2⟩ : ∃ ψ : FreeGroup (Fin 2) →*
      FreeGroup ℤ ⋊[zpowersHom (MulAut (FreeGroup ℤ)) shift] Multiplicative ℤ,
      ψ (FreeGroup.of 0) = SemidirectProduct.inl (FreeGroup.of 0) ∧
        ψ (FreeGroup.of 1) = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
    ⟨FreeGroup.lift ![SemidirectProduct.inl (FreeGroup.of 0),
      SemidirectProduct.inr (Multiplicative.ofAdd 1)], FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of⟩
  obtain ⟨j, hj⟩ : ∃ j : FreeGroup (Fin m) →* FreeGroup (Fin 2), ∀ i : Fin m,
      j (FreeGroup.of i) =
        FreeGroup.of 1 ^ (i : ℕ) * FreeGroup.of 0 * (FreeGroup.of 1 ^ (i : ℕ))⁻¹ :=
    ⟨FreeGroup.lift fun i : Fin m ↦
      FreeGroup.of 1 ^ (i : ℕ) * FreeGroup.of 0 * (FreeGroup.of 1 ^ (i : ℕ))⁻¹,
      fun _ ↦ FreeGroup.lift_apply_of⟩
  have h : ψ.comp j = SemidirectProduct.inl.comp
      (FreeGroup.map fun i : Fin m ↦ ((i : ℕ) : ℤ)) := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    have h3 : zpowersHom (MulAut (FreeGroup ℤ)) shift (Multiplicative.ofAdd 1 ^ (i : ℕ)) =
        shift ^ (i : ℕ) := by
      rw [map_pow]
      simp
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of, ← shift_pow, ← h3,
      SemidirectProduct.inl_aut, hj]
    simp only [map_mul, map_pow, map_inv, h1, h2]
  refine ⟨j, fun x y hxy ↦ ?_⟩
  have h' : (ψ.comp j) x = (ψ.comp j) y := congrArg ψ hxy
  rw [h] at h'
  refine FreeGroup.map_injective (fun a b hab ↦ ?_) (SemidirectProduct.inl_injective h')
  exact Fin.ext (Int.ofNat_inj.mp hab)

theorem SatisfiesLaw.hasShortRelations {G : Type*} [Group G] (h : SatisfiesLaw G) :
    HasShortRelations G := by
  obtain ⟨n, w, hw, hG⟩ := h
  obtain ⟨j, hj⟩ := exists_free_embedding n
  have hne : j w ≠ 1 := fun h1 ↦ hw (hj (h1.trans (map_one j).symm))
  refine ⟨(j w).toWord.length, fun y ↦ ⟨j w, hne, le_rfl, ?_⟩⟩
  have h1 : (FreeGroup.lift y).comp j =
      FreeGroup.lift fun i ↦ FreeGroup.lift y (j (FreeGroup.of i)) :=
    FreeGroup.ext_hom _ _ fun i ↦ by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  exact (DFunLike.congr_fun h1 w).trans (hG _)

theorem SatisfiesLaw.subgroup {G : Type*} [Group G] (h : SatisfiesLaw G) (H : Subgroup G) :
    SatisfiesLaw H := by
  obtain ⟨n, w, hw, hG⟩ := h
  refine ⟨n, w, hw, fun f ↦ Subtype.val_injective ?_⟩
  have h1 : H.subtype.comp (FreeGroup.lift f) = FreeGroup.lift fun i ↦ (f i : G) :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
  exact (DFunLike.congr_fun h1 w).trans (hG _)

end LeftOrderableLaw
