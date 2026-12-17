/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.A2System
public import SoficSectionConjecture.Library.PropertyT.ClassTwoOrthogonality

/-!
# Class-two angles at A₂ vertices

After M. Ershov and A. Jaikin-Zapirain, *Property (T) for noncommutative universal lattices*.
-/

@[expose] public section

namespace GroupApproximation

open scoped commutatorElement

universe u v

namespace A2System

variable {G : Type u} [Group G]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- Subtype form of the root-space angle theorem for a representation of one
A₂ vertex group. -/
theorem rootFixedSubspaces_epsilonOrthogonal_restricted_of_root_boundedExponent
    (A : A2System G)
    (n : ℕ) (hn : 0 < n)
    (hexp : ∀ (i j : Fin 3) (hij : i ≠ j),
      ∀ g ∈ A.root i j hij, g ^ n = 1)
    (r : A2Root)
    (rho : A.vertexGroup r →* (E ≃ₗᵢ[ℝ] E))
    (hno : IsKazhdanPair.HasNoInvariantVectors (A.vertexGroup r) rho) :
    HilbertEpsilonOrthogonality.EpsilonOrthogonal
      (KazhdanFixedSpace.fixedSubspace rho
        ((A.leftRootGroup r).subgroupOf (A.vertexGroup r)))
      (KazhdanFixedSpace.fixedSubspace rho
        ((A.rightRootGroup r).subgroupOf (A.vertexGroup r)))
      (Real.sqrt 2)⁻¹ := by
  let i := r.1.1
  let j := r.1.2
  let k := a2ThirdIndex i j
  have hik : i ≠ k := (a2ThirdIndex_ne_left i j r.2).symm
  have hkj : k ≠ j := a2ThirdIndex_ne_right i j r.2
  let X := A.leftRootGroup r
  let Y := A.rightRootGroup r
  let L := A.vertexGroup r
  let XL := X.subgroupOf L
  let YL := Y.subgroupOf L
  let ZL := (A.rootAt r).subgroupOf L
  have hgen : XL ⊔ YL = ⊤ :=
    ClassTwoNormalForm.subgroupOf_sup_eq_top X Y L
      (A.leftRoot_le_vertexGroup r) (A.rightRoot_le_vertexGroup r) rfl
  have hXcomm : ∀ x ∈ XL, ∀ x' ∈ XL, Commute x x' := by
    intro x hx x' hx'
    apply Subtype.ext
    exact (A.root_commute i k hik x.1
      (Subgroup.mem_subgroupOf.mp hx) x'.1
      (Subgroup.mem_subgroupOf.mp hx')).eq
  have hYcomm : ∀ y ∈ YL, ∀ y' ∈ YL, Commute y y' := by
    intro y hy y' hy'
    apply Subtype.ext
    exact (A.root_commute k j hkj y.1
      (Subgroup.mem_subgroupOf.mp hy) y'.1
      (Subgroup.mem_subgroupOf.mp hy')).eq
  have hXexp : ∀ x ∈ XL, x ^ n = 1 := by
    intro x hx
    apply Subtype.ext
    exact hexp i k hik x.1 (Subgroup.mem_subgroupOf.mp hx)
  have hYexp : ∀ y ∈ YL, y ^ n = 1 := by
    intro y hy
    apply Subtype.ext
    exact hexp k j hkj y.1 (Subgroup.mem_subgroupOf.mp hy)
  have hcomm : ⁅YL, XL⁆ ≤ ZL := by
    apply Subgroup.commutator_le.mpr
    intro y hy x hx
    apply Subgroup.mem_subgroupOf.mpr
    have hxy : ⁅x.1, y.1⁆ ∈ A.rootAt r :=
      A.commutator_mem i k j hik hkj r.2 x.1
        (Subgroup.mem_subgroupOf.mp hx) y.1
        (Subgroup.mem_subgroupOf.mp hy)
    change ⁅y.1, x.1⁆ ∈ A.rootAt r
    rw [← commutatorElement_inv x.1 y.1]
    exact (A.rootAt r).inv_mem hxy
  have hcentral : ⁅YL, XL⁆ ≤ Subgroup.center L :=
    hcomm.trans (A.rootAt_subgroupOf_le_center r)
  have hCexp : ∀ c ∈ ⁅YL, XL⁆, c ^ n = 1 := by
    intro c hc
    apply Subtype.ext
    exact hexp i j r.2 c.1
      (Subgroup.mem_subgroupOf.mp (hcomm hc))
  have hangle := ClassTwoOrthogonality.epsilonOrthogonal
    rho
    XL YL n hn hgen hXcomm hYcomm hXexp hYexp hcentral hCexp hno
  exact hangle

end A2System
end GroupApproximation
