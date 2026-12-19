/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Weight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.RingTheory.TensorProduct.Finite

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Families of elements of `L ^ p` at one point

A linear or bilinear map with values in `L ^ p` is at almost every point a linear or bilinear map
(`exists_ae_linear`, `exists_ae_bilinear`). Two finite families of elements of `L ^ p` form one
element of `L ^ p` with values in pairs of vectors (`pack`), and this is continuous and linear.

A linear map of `L ^ p` that moves the norms of the values by a map that preserves the measure also
moves their inner products in this way (`ae_inner_smul`). So the integral of `‖b‖ ^ s ⟪h, b⟫` is
invariant under such maps (`integral_weight_smul`).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace TensorProduct

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {p : ENNReal} {H : Type*}
  [NormedAddCommGroup H]

/-! ### Linear maps with values in `L ^ p` -/

section Linear

variable [NormedSpace ℝ H] {W : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]

theorem exists_ae_linear (L : W →ₗ[ℝ] Lp H p m) :
    ∃ L' : X → W →ₗ[ℝ] H, ∀ w, ∀ᵐ x ∂m, L w x = L' x w := by
  obtain ⟨b, -⟩ : ∃ _ : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W, True :=
    ⟨Module.finBasis ℝ W, trivial⟩
  refine ⟨fun x => b.constr ℝ fun i => L (b i) x, fun w => ?_⟩
  have h1 : L w = ∑ i, b.equivFun w i • L (b i) := by
    have h := congrArg L (b.sum_equivFun w)
    rw [map_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => map_smul L _ _
  have h2 := Lp.coeFn_fun_finsetSum Finset.univ fun i => b.equivFun w i • L (b i)
  have h3 : ∀ i, ∀ᵐ x ∂m, (b.equivFun w i • L (b i) : Lp H p m) x =
      b.equivFun w i • L (b i) x := fun i => Lp.coeFn_smul _ _
  rw [h1]
  filter_upwards [h2, ae_all_iff.2 h3] with x h4 h5
  rw [h4, Module.Basis.constr_apply_fintype]
  exact Finset.sum_congr rfl fun i _ => h5 i

theorem exists_ae_bilinear (L : W →ₗ[ℝ] W →ₗ[ℝ] Lp H p m) :
    ∃ L' : X → W →ₗ[ℝ] W →ₗ[ℝ] H, ∀ w w', ∀ᵐ x ∂m, L w w' x = L' x w w' := by
  obtain ⟨M, hM⟩ := exists_ae_linear (TensorProduct.lift L)
  refine ⟨fun x => TensorProduct.curry (M x), fun w w' => ?_⟩
  have h := hM (w ⊗ₜ[ℝ] w')
  rw [TensorProduct.lift.tmul] at h
  exact h

theorem ae_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι → κ → Lp H p m) :
    ∀ᵐ x ∂m, (∑ i, ∑ k, e i k : Lp H p m) x = ∑ i, ∑ k, e i k x := by
  have h1 := Lp.coeFn_fun_finsetSum Finset.univ fun i => ∑ k, e i k
  have h2 : ∀ i, ∀ᵐ x ∂m, (∑ k, e i k : Lp H p m) x = ∑ k, e i k x := fun i =>
    Lp.coeFn_fun_finsetSum Finset.univ fun k => e i k
  filter_upwards [h1, ae_all_iff.2 h2] with x h3 h4
  rw [h3]
  exact Finset.sum_congr rfl fun i _ => h4 i

end Linear

/-! ### Two families as one element -/

section Pack

variable [NormedSpace ℝ H] {K : Type*} [Fintype K] [DecidableEq K]

/-- The inclusion of one coordinate. -/
def incl (k : K) : H →L[ℝ] PiLp 2 fun _ : K => H :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : K => H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : K => H) k)

theorem sum_incl (v : K → H) : ∑ k, incl k (v k) = WithLp.toLp 2 v := by
  have h : ∀ k, incl k (v k) =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : K => H).symm (Pi.single k (v k)) := fun _ => rfl
  simp only [h]
  rw [← map_sum, Finset.univ_sum_single]
  rfl

variable (m p) in
/-- Two families of elements of `L ^ p` as one element, with values in the pairs of vectors. -/
def pack [Fact (1 ≤ p)] : (K → Lp H p m) × (K → Lp H p m) →L[ℝ]
    Lp ((PiLp 2 fun _ : K => H) × PiLp 2 fun _ : K => H) p m :=
  ∑ k, ((((ContinuousLinearMap.inl ℝ _ _).comp (incl k)).compLpL p m).comp
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ _ _)) +
    (((ContinuousLinearMap.inr ℝ _ _).comp (incl k)).compLpL p m).comp
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem pack_ae [Fact (1 ≤ p)] (e e' : K → Lp H p m) :
    ∀ᵐ x ∂m, pack (H := H) (K := K) m p (e, e') x =
      (WithLp.toLp 2 fun k => e k x, WithLp.toLp 2 fun k => e' k x) := by
  obtain ⟨a, ha⟩ : ∃ a : K → Lp ((PiLp 2 fun _ : K => H) × PiLp 2 fun _ : K => H) p m,
      ∀ k, a k = ((ContinuousLinearMap.inl ℝ _ _).comp (incl k)).compLpL p m (e k) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : K → Lp ((PiLp 2 fun _ : K => H) × PiLp 2 fun _ : K => H) p m,
      ∀ k, b k = ((ContinuousLinearMap.inr ℝ _ _).comp (incl k)).compLpL p m (e' k) :=
    ⟨_, fun _ => rfl⟩
  have h0 : pack (H := H) (K := K) m p (e, e') = ∑ k, (a k + b k) := by
    rw [pack, _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha, hb]
    rfl
  have h1 : ∀ k, ∀ᵐ x ∂m, a k x = (incl k (e k x), 0) := fun k => by
    rw [ha]
    exact ContinuousLinearMap.coeFn_compLpL _ _
  have h2 : ∀ k, ∀ᵐ x ∂m, b k x = (0, incl k (e' k x)) := fun k => by
    rw [hb]
    exact ContinuousLinearMap.coeFn_compLpL _ _
  have h3 : ∀ k, ∀ᵐ x ∂m, (a k + b k : Lp _ p m) x = a k x + b k x := fun k =>
    Lp.coeFn_add _ _
  rw [h0]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k => a k + b k, ae_all_iff.2 h1,
    ae_all_iff.2 h2, ae_all_iff.2 h3] with x h4 h5 h6 h7
  have h8 : ∀ k, (a k + b k : Lp _ p m) x = (incl k (e k x), incl k (e' k x)) := fun k => by
    rw [h7, h5, h6]
    exact Prod.ext (add_zero _) (zero_add _)
  rw [h4]
  simp only [h8]
  exact Prod.ext (Prod.fst_sum.trans (sum_incl _)) (Prod.snd_sum.trans (sum_incl _))

end Pack

/-! ### Maps that move the norms of the values -/

section Invariant

variable [InnerProductSpace ℝ H] {Γ : Type*} [Group Γ] [MulAction Γ X] [MeasurableConstSMul Γ X]
  [SMulInvariantMeasure Γ X m]

/-- A linear map that moves the norms of the values also moves their inner products. -/
theorem ae_inner_smul {γ : Γ} {L : Lp H p m →ₗ[ℝ] Lp H p m}
    (hL : ∀ f, ∀ᵐ x ∂m, ‖L f x‖ = ‖f (γ⁻¹ • x)‖) (f g : Lp H p m) :
    ∀ᵐ x ∂m, ⟪L f x, L g x⟫ = ⟪f (γ⁻¹ • x), g (γ⁻¹ • x)⟫ := by
  have h1 := (measurePreserving_smul γ⁻¹ m).quasiMeasurePreserving.ae (Lp.coeFn_add f g)
  have h2 := Lp.coeFn_add (L f) (L g)
  rw [← map_add] at h2
  filter_upwards [h1, h2, hL f, hL g, hL (f + g)] with x h3 h4 h5 h6 h7
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, h5, h6]
  have h8 : ‖L f x + L g x‖ = ‖f (γ⁻¹ • x) + g (γ⁻¹ • x)‖ := by
    rw [h4, h3] at h7
    exact h7
  rw [h8]

theorem weight_congr {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (s : ℝ)
    {a a' : F × F} (h1 : ⟪a.1, a.1⟫ = ⟪a'.1, a'.1⟫) (h2 : ⟪a.2, a.1⟫ = ⟪a'.2, a'.1⟫) :
    weight s a = weight s a' := by
  have h3 : ‖a.1‖ = ‖a'.1‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h1]
  rw [weight, weight, h2, h3]

/-- The integral of `‖b‖ ^ s ⟪h, b⟫` is invariant under a linear map that moves the norms of the
values. -/
theorem integral_weight_smul [Fact (1 ≤ p)] {K : Type*} [Fintype K] [DecidableEq K] (s : ℝ) {γ : Γ}
    {L : Lp H p m →ₗ[ℝ] Lp H p m} (hL : ∀ f, ∀ᵐ x ∂m, ‖L f x‖ = ‖f (γ⁻¹ • x)‖)
    {e e' f f' : K → Lp H p m} (hf : ∀ k, f k = L (e k)) (hf' : ∀ k, f' k = L (e' k)) :
    ∫ x, weight s (pack (H := H) (K := K) m p (f, f') x) ∂m = ∫ x, weight s (pack (H := H) (K := K) m p (e, e') x) ∂m := by
  rw [← integral_smul_eq_self (μ := m) (fun x => weight s (pack (H := H) (K := K) m p (e, e') x)) (g := γ⁻¹)]
  have h1 := (measurePreserving_smul γ⁻¹ m).quasiMeasurePreserving.ae (pack_ae e e')
  have h2 : ∀ k, ∀ᵐ x ∂m, ⟪f k x, f k x⟫ = ⟪e k (γ⁻¹ • x), e k (γ⁻¹ • x)⟫ := fun k => by
    rw [hf]
    exact ae_inner_smul hL _ _
  have h3 : ∀ k, ∀ᵐ x ∂m, ⟪f' k x, f k x⟫ = ⟪e' k (γ⁻¹ • x), e k (γ⁻¹ • x)⟫ := fun k => by
    rw [hf, hf']
    exact ae_inner_smul hL _ _
  refine integral_congr_ae ?_
  filter_upwards [pack_ae f f', h1, ae_all_iff.2 h2, ae_all_iff.2 h3] with x h4 h5 h6 h7
  rw [h4, h5]
  refine weight_congr s ?_ ?_
  · rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => h6 k
  · rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => h7 k

end Invariant

end HyperbolicLatticeCouplings.Lib.Taut.Lr
