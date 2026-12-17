/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kazhdan.KazhdanFixedSpace

/-!
# Property `(T)` for semidirect products
-/

@[expose] public noncomputable section

namespace GroupApproximation

universe u v

open KazhdanFixedSpace

namespace SemidirectProductKazhdan

/-- The normal copy of `N` inside `SemidirectProduct N Q φ`, as the kernel of
the projection to `Q`. -/
abbrev normalCopy {N Q : Type u} [Group N] [Group Q] (φ : Q →* MulAut N) :
    Subgroup (SemidirectProduct N Q φ) :=
  (SemidirectProduct.rightHom : SemidirectProduct N Q φ →* Q).ker

theorem inl_mem_normalCopy {N Q : Type u} [Group N] [Group Q]
    {φ : Q →* MulAut N} (n : N) :
    (SemidirectProduct.inl n : SemidirectProduct N Q φ) ∈ normalCopy φ := by
  rw [MonoidHom.mem_ker]
  exact SemidirectProduct.rightHom_inl n

theorem inl_left_eq_of_mem_normalCopy {N Q : Type u} [Group N] [Group Q]
    {φ : Q →* MulAut N} {g : SemidirectProduct N Q φ}
    (hg : g ∈ normalCopy φ) :
    (SemidirectProduct.inl g.left : SemidirectProduct N Q φ) = g := by
  have hr : g.right = 1 := by
    have h := MonoidHom.mem_ker.mp hg
    simpa using h
  calc (SemidirectProduct.inl g.left : SemidirectProduct N Q φ)
      = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
        rw [hr, map_one, mul_one]
    _ = g := SemidirectProduct.inl_left_mul_inr_right g

end SemidirectProductKazhdan

end GroupApproximation
