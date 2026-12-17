/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kazhdan.SemidirectProductKazhdan
public import SoficSectionConjecture.Library.PropertyT.IntegralColumnPlaneClosure
public import SoficSectionConjecture.Library.ThomGroup.Ext
public import SoficSectionConjecture.Library.ThomGroup.RelTSpectral

/-!
# Relative property (T) for `(L³ ⋊ EL_3(L), L³)`, `L = F_p[t,t⁻¹]`

After M. Burger and Y. Shalom, with the estimate of M. Kassabov, *Universal lattices and unbounded
rank expanders*.
-/

@[expose] public section

namespace GroupApproximation.Full.A2ThomT

open GroupApproximation
open scoped Matrix

noncomputable section

universe v

section Generic

variable {R : Type*} [CommRing R]

/-- The linear action of an elementary matrix on `R³`, as an automorphism of the multiplicative
copy of `R³`. -/
def relTActionAut (A : elementaryGroup (Fin 3) R) : MulAut (Multiplicative (Fin 3 → R)) where
  toFun n := Multiplicative.ofAdd
    (((A : (Matrix (Fin 3) (Fin 3) R)ˣ) : Matrix (Fin 3) (Fin 3) R) *ᵥ Multiplicative.toAdd n)
  invFun n := Multiplicative.ofAdd
    ((((A : (Matrix (Fin 3) (Fin 3) R)ˣ)⁻¹ : (Matrix (Fin 3) (Fin 3) R)ˣ) :
      Matrix (Fin 3) (Fin 3) R) *ᵥ Multiplicative.toAdd n)
  left_inv n := by
    simp only [toAdd_ofAdd, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, ofAdd_toAdd]
  right_inv n := by
    simp only [toAdd_ofAdd, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, ofAdd_toAdd]
  map_mul' x y := by
    simp only [toAdd_mul, Matrix.mulVec_add, ofAdd_add]

theorem relTActionAut_apply (A : elementaryGroup (Fin 3) R) (n : Multiplicative (Fin 3 → R)) :
    relTActionAut A n = Multiplicative.ofAdd
      (((A : (Matrix (Fin 3) (Fin 3) R)ˣ) : Matrix (Fin 3) (Fin 3) R) *ᵥ Multiplicative.toAdd n) :=
  rfl

variable (R) in
/-- The linear action `A • v = A *ᵥ v` of `EL_3(R)` on `R³`. -/
def relTActionHom : elementaryGroup (Fin 3) R →* MulAut (Multiplicative (Fin 3 → R)) where
  toFun := relTActionAut
  map_one' := MulEquiv.ext fun n ↦ by
    simp only [relTActionAut_apply, MulAut.one_apply, Subgroup.coe_one, OneMemClass.coe_one,
      Units.val_one, Matrix.one_mulVec, ofAdd_toAdd]
  map_mul' A B := MulEquiv.ext fun n ↦ by
    simp only [MulAut.mul_apply, relTActionAut_apply, toAdd_ofAdd, Matrix.mulVec_mulVec,
      Subgroup.coe_mul, MulMemClass.coe_mul, Units.val_mul]

theorem relTActionHom_apply (A : elementaryGroup (Fin 3) R) (n : Multiplicative (Fin 3 → R)) :
    relTActionHom R A n = Multiplicative.ofAdd
      (((A : (Matrix (Fin 3) (Fin 3) R)ˣ) : Matrix (Fin 3) (Fin 3) R) *ᵥ Multiplicative.toAdd n) :=
  rfl

variable (R) in
/-- The semidirect product `R³ ⋊ EL_3(R)` for the linear action. -/
abbrev RelTSemi : Type _ :=
  SemidirectProduct (Multiplicative (Fin 3 → R)) (elementaryGroup (Fin 3) R) (relTActionHom R)

/-- The elementary matrix `x_{ij}(c)` on the plane spanned by `eᵢ, eⱼ`. -/
theorem elementaryUnit_mulVec_single {i j : Fin 3} (h : i ≠ j) (c x y : R) :
    ((elementaryUnit i j h c : (Matrix (Fin 3) (Fin 3) R)ˣ) : Matrix (Fin 3) (Fin 3) R) *ᵥ
        (Pi.single i x + Pi.single j y) = Pi.single i (x + c * y) + Pi.single j y := by
  show (1 + Matrix.single i j c) *ᵥ (Pi.single i x + Pi.single j y) = _
  have hj : (Pi.single i x + Pi.single j y : Fin 3 → R) j = y := by
    simp [Pi.single_apply, h.symm]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec, hj]
  ext k
  by_cases hki : k = i
  · subst hki
    simp [Pi.single_apply, h]
  · simp [Pi.single_apply, Function.update_apply, hki]

/-- The elementary matrix `x_{ji}(c)` on the plane spanned by `eᵢ, eⱼ`. -/
theorem elementaryUnit_mulVec_single_low {i j : Fin 3} (h : i ≠ j) (c x y : R) :
    ((elementaryUnit j i h.symm c : (Matrix (Fin 3) (Fin 3) R)ˣ) : Matrix (Fin 3) (Fin 3) R) *ᵥ
        (Pi.single i x + Pi.single j y) = Pi.single i x + Pi.single j (y + c * x) := by
  rw [add_comm (Pi.single i x : Fin 3 → R), elementaryUnit_mulVec_single h.symm c y x]
  exact add_comm _ _

/-- The plane vector `x eᵢ + y eⱼ` in the normal copy of `R³`. -/
def planeVec (i j : Fin 3) (x y : R) : RelTSemi R :=
  SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i x + Pi.single j y))

/-- The root shear `x_{ij}(c)` in the complement `EL_3(R)`. -/
def planeShear (i j : Fin 3) (h : i ≠ j) (c : R) : RelTSemi R :=
  SemidirectProduct.inr ⟨elementaryUnit i j h c, elementaryUnit_mem i j h c⟩

theorem planeVec_add (i j : Fin 3) (x y x' y' : R) :
    planeVec i j (x + x') (y + y') = planeVec i j x y * planeVec i j x' y' := by
  unfold planeVec
  have hv : (Pi.single i (x + x') + Pi.single j (y + y') : Fin 3 → R) =
      (Pi.single i x + Pi.single j y) + (Pi.single i x' + Pi.single j y') := by
    rw [Pi.single_add, Pi.single_add]
    abel
  rw [hv, ofAdd_add, map_mul]

theorem planeVec_zero_right (i j : Fin 3) (x : R) :
    planeVec i j x 0 = SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i x)) := by
  unfold planeVec
  rw [Pi.single_zero, add_zero]

theorem planeShear_conj {i j : Fin 3} (h : i ≠ j) (c x y : R) :
    planeShear i j h c * planeVec i j x y * (planeShear i j h c)⁻¹ =
      planeVec i j (x + c * y) y := by
  unfold planeShear planeVec
  rw [← map_inv, ← SemidirectProduct.inl_aut, relTActionHom_apply, toAdd_ofAdd]
  exact congrArg
    (fun w : Fin 3 → R ↦ (SemidirectProduct.inl (Multiplicative.ofAdd w) : RelTSemi R))
    (elementaryUnit_mulVec_single h c x y)

theorem planeShear_conj_low {i j : Fin 3} (h : i ≠ j) (c x y : R) :
    planeShear j i h.symm c * planeVec i j x y * (planeShear j i h.symm c)⁻¹ =
      planeVec i j x (y + c * x) := by
  unfold planeShear planeVec
  rw [← map_inv, ← SemidirectProduct.inl_aut, relTActionHom_apply, toAdd_ofAdd]
  exact congrArg
    (fun w : Fin 3 → R ↦ (SemidirectProduct.inl (Multiplicative.ofAdd w) : RelTSemi R))
    (elementaryUnit_mulVec_single_low h c x y)

/-- The triangle inequality for displacements. -/
theorem relT_norm_map_mul_sub_le {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (g h : G) (x : E) :
    ‖ρ (g * h) x - x‖ ≤ ‖ρ g x - x‖ + ‖ρ h x - x‖ := by
  have hmul : ρ (g * h) x = ρ g (ρ h x) :=
    congrArg (fun T : E ≃ₗᵢ[ℝ] E ↦ T x) (map_mul ρ g h)
  have hsplit : ρ (g * h) x - x = ρ g (ρ h x - x) + (ρ g x - x) := by
    rw [hmul, map_sub]
    abel
  rw [hsplit]
  calc ‖ρ g (ρ h x - x) + (ρ g x - x)‖ ≤ ‖ρ g (ρ h x - x)‖ + ‖ρ g x - x‖ := norm_add_le _ _
    _ = ‖ρ h x - x‖ + ‖ρ g x - x‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖ρ g x - x‖ + ‖ρ h x - x‖ := add_comm _ _

theorem relT_norm_map_mul6_sub_le {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (x : E) (g₁ g₂ g₃ g₄ g₅ g₆ : G) :
    ‖ρ (g₁ * g₂ * g₃ * g₄ * g₅ * g₆) x - x‖ ≤ ‖ρ g₁ x - x‖ + ‖ρ g₂ x - x‖ + ‖ρ g₃ x - x‖ +
      ‖ρ g₄ x - x‖ + ‖ρ g₅ x - x‖ + ‖ρ g₆ x - x‖ := by
  have h5 := relT_norm_map_mul_sub_le ρ (g₁ * g₂ * g₃ * g₄ * g₅) g₆ x
  have h4 := relT_norm_map_mul_sub_le ρ (g₁ * g₂ * g₃ * g₄) g₅ x
  have h3 := relT_norm_map_mul_sub_le ρ (g₁ * g₂ * g₃) g₄ x
  have h2 := relT_norm_map_mul_sub_le ρ (g₁ * g₂) g₃ x
  have h1 := relT_norm_map_mul_sub_le ρ g₁ g₂ x
  linarith

/-- A vector of `R³` written through two ring maps, as a product of six coordinate vectors in the
normal copy. -/
theorem inl_ofAdd_eq_prod {S : Type*} [Semiring S] (ι₁ ι₂ : S →+* R) (w : Fin 3 → R)
    (a b : Fin 3 → S) (hab : ∀ k, ι₁ (a k) + ι₂ (b k) = w k) :
    (SemidirectProduct.inl (Multiplicative.ofAdd w) : RelTSemi R) =
      SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single 0 (ι₁ (a 0)))) *
        SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single 0 (ι₂ (b 0)))) *
        SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single 1 (ι₁ (a 1)))) *
        SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single 1 (ι₂ (b 1)))) *
        SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single 2 (ι₁ (a 2)))) *
        SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single 2 (ι₂ (b 2)))) := by
  have hv : w = Pi.single 0 (ι₁ (a 0)) + Pi.single 0 (ι₂ (b 0)) + Pi.single 1 (ι₁ (a 1)) +
      Pi.single 1 (ι₂ (b 1)) + Pi.single 2 (ι₁ (a 2)) + Pi.single 2 (ι₂ (b 2)) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [Fin.sum_univ_three, ← hab 0, ← hab 1, ← hab 2, Pi.single_add, Pi.single_add,
      Pi.single_add]
    abel
  rw [hv]
  simp only [ofAdd_add, map_mul]

end Generic

section Laurent

variable (p : ℕ)

theorem fin3_ne_succ (i : Fin 3) : i ≠ i + 1 := by
  revert i
  decide

end Laurent

end

end GroupApproximation.Full.A2ThomT
