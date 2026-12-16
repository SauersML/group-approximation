/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TwistedSymmetricGroups.Defs

/-!
# The Hopf algebra of functions on a finite group

`FunctionAlgebra G` is `C(G)`, with `Δ(f)(g, h) = f(g h)`, `ε(f) = f(1)`, `S(f)(g) = f(g⁻¹)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TwistedSymmetricGroups

open Coalgebra
open scoped TensorProduct

noncomputable section

/-! ## The coalgebra of functions on a finite group

It is written for a vector space `A` with a linear isomorphism `e` onto the functions on `G`,
because the algebra `C(G)` and its twists have the same coalgebra. -/

section Functions

variable {G : Type} [Group G] [DecidableEq G] {A : Type} [AddCommMonoid A] [Module ℂ A]
  (e : A ≃ₗ[ℂ] (G → ℂ))

/-- The function with the value `1` at `g` and `0` elsewhere. -/
def pt (g : G) : A := e.symm (Pi.single g 1)

omit [Group G] in
@[simp] lemma apply_pt (g h : G) : e (pt e g) h = if h = g then 1 else 0 := by
  simp [pt, Pi.single_apply]

/-- The function `h ↦ f (g h)`. -/
def translate (g : G) : A →ₗ[ℂ] A :=
  e.symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ (fun h : G => g * h) ∘ₗ e.toLinearMap

omit [DecidableEq G] in
@[simp] lemma apply_translate (g h : G) (f : A) : e (translate e g f) h = e f (g * h) := by
  simp [translate, LinearMap.funLeft_apply]

lemma translate_pt (k g : G) : translate e k (pt e g) = pt e (k⁻¹ * g) := by
  apply e.injective
  funext h
  rw [apply_translate, apply_pt, apply_pt]
  exact if_congr eq_inv_mul_iff_mul_eq.symm rfl rfl

omit [DecidableEq G] in
lemma translate_translate (g k : G) (f : A) :
    translate e g (translate e k f) = translate e (k * g) f := by
  apply e.injective
  funext h
  simp only [apply_translate, mul_assoc]

omit [DecidableEq G] in
lemma translate_one (f : A) : translate e 1 f = f := by
  apply e.injective
  funext h
  simp only [apply_translate, one_mul]

variable [Fintype G]

omit [Group G] in
lemma sum_pt (f : A) : ∑ g, e f g • pt e g = f := by
  apply e.injective
  funext h
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, apply_pt, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The comultiplication `Δ(f) = ∑_g δ_g ⊗ f(g ·)`, that is, `Δ(f)(g, h) = f(gh)`. -/
def comulOf : A →ₗ[ℂ] A ⊗[ℂ] A :=
  ∑ g : G, TensorProduct.mk ℂ A A (pt e g) ∘ₗ translate e g

/-- The counit `ε(f) = f(1)`. -/
def counitOf : A →ₗ[ℂ] ℂ := LinearMap.proj (1 : G) ∘ₗ e.toLinearMap

lemma comulOf_apply (f : A) : comulOf e f = ∑ g : G, pt e g ⊗ₜ[ℂ] translate e g f := by
  simp only [comulOf, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply]

omit [DecidableEq G] [Fintype G] in
lemma counitOf_apply (f : A) : counitOf e f = e f 1 := rfl

lemma coassocOf : (TensorProduct.assoc ℂ A A A).toLinearMap ∘ₗ (comulOf e).rTensor A ∘ₗ comulOf e =
    (comulOf e).lTensor A ∘ₗ comulOf e := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comulOf_apply, map_sum,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.assoc_tmul, translate_pt, translate_translate]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine (Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g => ?_).symm
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left]

lemma rTensor_counitOf : (counitOf e).rTensor A ∘ₗ comulOf e = TensorProduct.mk ℂ ℂ A 1 := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, comulOf_apply, map_sum, Finset.sum_eq_single (1 : G)]
  · rw [LinearMap.rTensor_tmul, counitOf_apply, apply_pt, if_pos rfl, translate_one,
      TensorProduct.mk_apply]
  · intro g _ hg
    rw [LinearMap.rTensor_tmul, counitOf_apply, apply_pt, if_neg (Ne.symm hg),
      TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma lTensor_counitOf :
    (counitOf e).lTensor A ∘ₗ comulOf e = (TensorProduct.mk ℂ A ℂ).flip 1 := by
  refine LinearMap.ext fun f => ?_
  have h (g : G) : (counitOf e).lTensor A (pt e g ⊗ₜ[ℂ] translate e g f) =
      (e f g • pt e g) ⊗ₜ[ℂ] (1 : ℂ) := by
    rw [LinearMap.lTensor_tmul, counitOf_apply, apply_translate, mul_one,
      TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [LinearMap.comp_apply, comulOf_apply, map_sum, Finset.sum_congr rfl fun g _ => h g,
    ← TensorProduct.sum_tmul, sum_pt, LinearMap.flip_apply, TensorProduct.mk_apply]

/-- The coalgebra of functions on a finite group. -/
abbrev coalgebraOf : Coalgebra ℂ A where
  comul := comulOf e
  counit := counitOf e
  coassoc := coassocOf e
  rTensor_counit_comp_comul := rTensor_counitOf e
  lTensor_counit_comp_comul := lTensor_counitOf e

/-- The value of a tensor, read as a function of two variables. -/
def evalTwo (g h : G) : A ⊗[ℂ] A →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.proj g ∘ₗ e.toLinearMap)
    (LinearMap.proj h ∘ₗ e.toLinearMap))

omit [Group G] [DecidableEq G] [Fintype G] in
@[simp] lemma evalTwo_tmul (g h : G) (a b : A) : evalTwo e g h (a ⊗ₜ[ℂ] b) = e a g * e b h := by
  simp [evalTwo]

/-- The comultiplication is the transpose of the product of `G`. -/
lemma evalTwo_comulOf (g h : G) (f : A) : evalTwo e g h (comulOf e f) = e f (g * h) := by
  simp only [comulOf_apply, map_sum, evalTwo_tmul, apply_pt, apply_translate, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [Group G] in
lemma eq_sum_evalTwo (S : A ⊗[ℂ] A) :
    S = ∑ g, ∑ h, evalTwo e g h S • (pt e g ⊗ₜ[ℂ] pt e h) := by
  induction S using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_smul, Finset.sum_const_zero]
  | tmul a b =>
    conv_lhs => rw [← sum_pt e a, ← sum_pt e b]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [evalTwo_tmul, TensorProduct.smul_tmul_smul]
  | add S T hS hT =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← hS, ← hT]

omit [Group G] in
lemma tensor_ext {S T : A ⊗[ℂ] A} (h : ∀ g k, evalTwo e g k S = evalTwo e g k T) : S = T :=
  calc S = ∑ g, ∑ k, evalTwo e g k S • (pt e g ⊗ₜ[ℂ] pt e k) := eq_sum_evalTwo e S
    _ = ∑ g, ∑ k, evalTwo e g k T • (pt e g ⊗ₜ[ℂ] pt e k) := by simp only [h]
    _ = T := (eq_sum_evalTwo e T).symm

end Functions

/-! ## The Hopf algebra `C(G)` of a finite group -/

/-- `C(G)`: the complex functions on `G`, with the pointwise product. -/
def FunctionAlgebra (G : Type) : Type := G → ℂ

namespace FunctionAlgebra

variable {G : Type}

instance : CommRing (FunctionAlgebra G) := inferInstanceAs (CommRing (G → ℂ))

instance : Algebra ℂ (FunctionAlgebra G) := inferInstanceAs (Algebra ℂ (G → ℂ))

/-- An element of `C(G)` as a function. -/
def fn : FunctionAlgebra G ≃ₗ[ℂ] (G → ℂ) where
  toFun f := f
  invFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma fn_mul (f k : FunctionAlgebra G) (g : G) : fn (f * k) g = fn f g * fn k g := rfl

@[simp] lemma fn_one (g : G) : fn (1 : FunctionAlgebra G) g = 1 := rfl

@[simp] lemma fn_algebraMap (c : ℂ) (g : G) :
    fn (algebraMap ℂ (FunctionAlgebra G) c) g = c := rfl

lemma ext_fn {f k : FunctionAlgebra G} (h : ∀ g, fn f g = fn k g) : f = k :=
  fn.injective (funext h)

variable [Group G] [Fintype G] [DecidableEq G]

/-- `Δ(φ) = (g,h) → φ(gh)` and `ε(φ) = φ(1)`. -/
instance : Coalgebra ℂ (FunctionAlgebra G) := coalgebraOf fn

lemma comul_eq (f : FunctionAlgebra G) : comul (R := ℂ) f = comulOf fn f := rfl

lemma counit_eq (f : FunctionAlgebra G) : counit (R := ℂ) f = fn f 1 := rfl

/-- The printed formula `Δ(φ) = (g,h) → φ(gh)`. -/
lemma evalTwo_comul (g h : G) (f : FunctionAlgebra G) :
    evalTwo fn g h (comul (R := ℂ) f) = fn f (g * h) :=
  evalTwo_comulOf fn g h f

omit [Group G] [Fintype G] [DecidableEq G] in
lemma evalTwo_mul (g h : G) (S T : FunctionAlgebra G ⊗[ℂ] FunctionAlgebra G) :
    evalTwo fn g h (S * T) = evalTwo fn g h S * evalTwo fn g h T := by
  induction S using TensorProduct.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | add S S' hS hS' => rw [add_mul, map_add, map_add, hS, hS', add_mul]
  | tmul a b =>
    induction T using TensorProduct.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | add T T' hT hT' => rw [mul_add, map_add, map_add, hT, hT', mul_add]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, evalTwo_tmul, evalTwo_tmul, evalTwo_tmul, fn_mul,
        fn_mul]
      ring

instance : Bialgebra ℂ (FunctionAlgebra G) :=
  Bialgebra.mk' ℂ (FunctionAlgebra G) rfl (fun {_ _} => rfl)
    (tensor_ext fn fun g h => by
      rw [evalTwo_comul, Algebra.TensorProduct.one_def, evalTwo_tmul, fn_one, fn_one, fn_one,
        mul_one])
    (fun {a b} => tensor_ext fn fun g h => by
      rw [evalTwo_comul, evalTwo_mul, evalTwo_comul, evalTwo_comul, fn_mul])

/-- The antipode `S(φ) = g → φ(g⁻¹)`. -/
def inversion : FunctionAlgebra G →ₗ[ℂ] FunctionAlgebra G :=
  fn.symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ (fun g : G => g⁻¹) ∘ₗ fn.toLinearMap

omit [Fintype G] [DecidableEq G] in
@[simp] lemma fn_inversion (f : FunctionAlgebra G) (g : G) : fn (inversion f) g = fn f g⁻¹ := by
  simp [inversion, LinearMap.funLeft_apply]

omit [Group G] [Fintype G] [DecidableEq G] in
lemma fn_sum {ι : Type} (s : Finset ι) (f : ι → FunctionAlgebra G) (g : G) :
    fn (∑ i ∈ s, f i) g = ∑ i ∈ s, fn (f i) g := by
  rw [map_sum, Finset.sum_apply]

instance : HopfAlgebra ℂ (FunctionAlgebra G) where
  antipode := inversion
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun f => ext_fn fun t => ?_
    simp only [LinearMap.comp_apply, comul_eq, comulOf_apply, map_sum, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, fn_sum, fn_mul, fn_inversion, apply_pt, apply_translate, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, inv_mul_cancel,
      Algebra.linearMap_apply, fn_algebraMap, counit_eq]
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun f => ext_fn fun t => ?_
    simp only [LinearMap.comp_apply, comul_eq, comulOf_apply, map_sum, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply, fn_sum, fn_mul, fn_inversion, apply_pt, apply_translate, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_inv_cancel,
      Algebra.linearMap_apply, fn_algebraMap, counit_eq]

/-- The printed formula `S(φ) = g → φ(g⁻¹)`. -/
lemma fn_antipode (f : FunctionAlgebra G) (g : G) :
    fn (HopfAlgebra.antipode ℂ f) g = fn f g⁻¹ :=
  fn_inversion f g

/-- The Hopf algebra above is `C(G)` in the sense of the statement. -/
theorem isFunctionAlgebra : IsFunctionAlgebra G (FunctionAlgebra G) := by
  refine ⟨AlgEquiv.ofLinearEquiv fn (fun _ _ => rfl), fun f => ⟨fun g h => ?_, rfl, fn_antipode f⟩⟩
  have e := congrArg (evalTwo fn g h) (ℛ ℂ f).eq
  rw [map_sum] at e
  simp only [evalTwo_tmul] at e
  exact e.trans (evalTwo_comul g h f)

end FunctionAlgebra

end

end TwistedSymmetricGroups
