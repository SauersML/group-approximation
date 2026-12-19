/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Pack
public import HyperbolicLatticeCouplings.Taut.Lr.PlanePoint

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The first derivatives are bounded by a sum of derivatives, in `L ^ r`, for the Cayley plane

Let `x u` be operators on a vector space whose brackets are those of the vector fields of the Cayley
hyperbolic plane, `β` a vector as in `Kazhdan.IsPlaneGapData`, and `J` a linear map to `L ^ r`,
`r = s + 2`, with values in a Hilbert space. The values of `J` on the derivatives of `β` are the
derivatives of a function on the group. If `J` vanishes on the Laplacian of `β` and on its
derivatives, the inequality at one point of the file `PlanePoint` can be integrated
(`exists_flux_le`). It bounds the first derivatives in `L ^ r` by a sum of 16 numbers `flux`, which
are derivatives of the integrals of `‖B‖ ^ s ⟪(κ A - H) (a, ·), B⟫`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace TensorProduct

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine

open Kazhdan (IsNine IsPlaneGapData turned)

variable {ι E A F α : Type*} [Fintype ι] [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (e : OrthonormalBasis α ℝ E) (S : ι → E →ₗ[ℝ] E) (x : E →ₗ[ℝ] A →ₗ[ℝ] A) (β : A) (κ : ℝ)

/-! ### The tensor `κ A - H`, as a derivative of `β` -/

/-- The element whose value under `J` is `(κ A - H) (a, b)`. -/
def bend (a b : E) : A :=
  κ • (x a (x b β) + (3 / 8 : ℝ) • ∑ i, ⟪S i a, b⟫ • turned e x β (S i)) - x a (x b β)

variable {S x β}

/-- **The divergence of `κ A - H`.** Apart from the Laplacian it is 36 times the first
derivative. -/
theorem sum_bend {T : A →ₗ[ℝ] F} (hX : IsPlaneGapData S x T β) (hS : IsNine S)
    (hι : Fintype.card ι = 9) (hα : Fintype.card α = 16) (c : E) :
    ∑ a, x (e a) (bend e S x β κ (e a) c) =
      (κ * (11 / 8) - 1) • x c (turned e x β LinearMap.id) + (36 : ℝ) • x c β := by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have k1 : (3 * Fintype.card α - 3 - Fintype.card ι : ℝ) = 36 := by
    rw [hι, hα]
    norm_num
  have h1 : ∀ a, x (e a) (bend e S x β κ (e a) c) =
      κ • (x (e a) (x (e a) (x c β)) +
        (3 / 8 : ℝ) • ∑ i, ⟪S i (e a), c⟫ • x (e a) (turned e x β (S i))) -
          x (e a) (x (e a) (x c β)) := fun a => by
    simp only [bend, map_sub, map_smul, map_add, map_sum]
  have h2 : ∑ a, ∑ i, ⟪S i (e a), c⟫ • x (e a) (turned e x β (S i)) =
      ∑ i, x (S i c) (turned e x β (S i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (sum_inner_smul_map e (x.flip (turned e x β (S i))) (S i c))
    exact Finset.sum_congr rfl fun a _ => by
      rw [LinearMap.flip_apply, hS.inner_swap i c (e a)]
  have h3 : ∑ a, x (e a) (x (e a) (x c β)) =
      x c (turned e x β LinearMap.id) - (36 : ℝ) • x c β :=
    hX.sum_third e (R := LinearMap.id) (κ := 36)
      (fun c => (hS.sum_curv_self e c).trans (by rw [k1])) c
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Finset.smul_sum, h2, sum_full e hX hS hι hα c, h3]
  module

variable (S x β)

/-- The second derivatives, as a bilinear map. -/
def hess : E →ₗ[ℝ] E →ₗ[ℝ] A :=
  LinearMap.mk₂ ℝ (fun u v => x u (x v β))
    (fun u u' v => by rw [map_add, LinearMap.add_apply])
    (fun c u v => by rw [map_smul, LinearMap.smul_apply])
    (fun u v v' => by rw [map_add, LinearMap.add_apply, map_add])
    (fun c u v => by rw [map_smul, LinearMap.smul_apply, map_smul])

theorem hess_apply (u v : E) : hess x β u v = x u (x v β) := rfl

/-- The combination of tensors that gives `κ A - H`. -/
def bendTensor (a b : E) : E ⊗[ℝ] E :=
  κ • (a ⊗ₜ[ℝ] b + (3 / 8 : ℝ) • ∑ i, ⟪S i a, b⟫ • ∑ c, e c ⊗ₜ[ℝ] S i (e c)) - a ⊗ₜ[ℝ] b

theorem apply_bendTensor {N : Type*} [AddCommGroup N] [Module ℝ N] (M : E ⊗[ℝ] E →ₗ[ℝ] N)
    (a b : E) : M (bendTensor e S κ a b) =
      κ • (M (a ⊗ₜ[ℝ] b) + (3 / 8 : ℝ) • ∑ i, ⟪S i a, b⟫ • ∑ c, M (e c ⊗ₜ[ℝ] S i (e c))) -
        M (a ⊗ₜ[ℝ] b) := by
  simp only [bendTensor, map_sub, map_smul, map_add, map_sum]

theorem lift_bendTensor (a b : E) :
    TensorProduct.lift (hess x β) (bendTensor e S κ a b) = bend e S x β κ a b := by
  rw [apply_bendTensor]
  simp only [TensorProduct.lift.tmul, hess_apply]
  rfl

theorem bent_curry (M : E ⊗[ℝ] E →ₗ[ℝ] F) (a b : E) :
    bent e S κ (TensorProduct.curry M) a b = M (bendTensor e S κ a b) := by
  rw [apply_bendTensor]
  simp only [bent, top, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, form_apply, trip_apply]
  rfl

/-! ### The derivatives of a function with values in `L ^ r` -/

section Derivatives

variable {N : Type*} [AddCommGroup N] [Module ℝ N] (J : A →ₗ[ℝ] N)

/-- The first derivatives. -/
def first (k : α) : N := J (x (e k) β)

/-- The second derivatives. -/
def second (a k : α) : N := J (x (e a) (x (e k) β))

/-- The tensor `κ A - H`. -/
def mid (a k : α) : N := J (bend e S x β κ (e a) (e k))

/-- The derivatives of `mid a` in the direction `a`. -/
def third (a k : α) : N := J (x (e a) (bend e S x β κ (e a) (e k)))

theorem sum_third_eq {T : A →ₗ[ℝ] F} (hX : IsPlaneGapData S x T β) (hS : IsNine S)
    (hι : Fintype.card ι = 9) (hα : Fintype.card α = 16)
    (hJ : ∀ c, J (x c (turned e x β LinearMap.id)) = 0) (k : α) :
    ∑ a, third e S x β κ J a k = (36 : ℝ) • first e x β J k := by
  have h := congrArg J (sum_bend e κ hX hS hι hα (e k))
  rw [map_sum, map_add, map_smul, map_smul, hJ, smul_zero, zero_add] at h
  exact h

end Derivatives

/-! ### The inequality in `L ^ r` -/

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {s : ℝ}

theorem sum_toLp {v : α → α → H} {w : α → H} {c : ℝ} (h : ∀ k, ∑ a, v a k = c • w k) :
    ∑ a, (WithLp.toLp 2 (v a) : Vec α H) = c • (WithLp.toLp 2 w : Vec α H) := by
  have h1 : ∑ a, v a = c • w := funext fun k => by
    simp only [Finset.sum_apply]
    exact h k
  have h2 : ∑ a, (WithLp.toLp 2 (v a) : Vec α H) = WithLp.toLp 2 (∑ a, v a) := by
    simp only [WithLp.toLp_sum]
  rw [h2, h1]
  rfl

variable [DecidableEq α] [Fact (1 ≤ ENNReal.ofReal (s + 2))]
  (J : A →ₗ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m)

/-- The derivative of `‖B‖ ^ s ⟪(κ A - H) (a, ·), B⟫` in the direction `a`, at one point. -/
def fluxAt (a : α) (y : X) : ℝ :=
  weightDeriv s (pack (H := H) (K := α) m (ENNReal.ofReal (s + 2)) (first e x β J, mid e S x β κ J a) y)
    (pack (H := H) (K := α) m (ENNReal.ofReal (s + 2)) (second e x β J a, third e S x β κ J a) y)

/-- The integral of `fluxAt`. -/
def flux (a : α) : ℝ := ∫ y, fluxAt e S x β κ J a y ∂m

theorem integrable_fluxAt (hs0 : 0 ≤ s) (a : α) : Integrable (fluxAt e S x β κ J a) m :=
  (isGrowth_weight (F := Vec α H) hs0).integrable_deriv (by linarith) _ _

theorem integrable_sum_fluxAt (hs0 : 0 ≤ s) :
    Integrable (fun y => ∑ a, fluxAt e S x β κ J a y) m :=
  integrable_finsetSum _ fun a _ => integrable_fluxAt e S x β κ J hs0 a

theorem integral_sum_fluxAt (hs0 : 0 ≤ s) :
    ∫ y, ∑ a, fluxAt e S x β κ J a y ∂m = ∑ a, flux e S x β κ J a :=
  integral_finsetSum _ fun a _ => integrable_fluxAt e S x β κ J hs0 a

/-- At almost every point the values of `J` are those of linear and bilinear maps. -/
theorem exists_ae_rate [FiniteDimensional ℝ E] (hsym : ∀ u v, x u (x v β) = x v (x u β)) :
    ∃ (h : X → E →ₗ[ℝ] E →ₗ[ℝ] H) (B : X → E →ₗ[ℝ] H),
      (∀ᵐ y ∂m, ∀ k, first e x β J k y = B y (e k)) ∧
        (∀ᵐ y ∂m, ∀ u v, h y u v = h y v u) ∧
        (J (turned e x β LinearMap.id) = 0 → ∀ᵐ y ∂m, trip e LinearMap.id (h y) = 0) ∧
        ∀ᵐ y ∂m, ∀ a, fluxAt e S x β κ J a y =
          rate e S s κ (h y) (B y) (WithLp.toLp 2 fun k => third e S x β κ J a k y) (e a) := by
  obtain ⟨B, hB⟩ := exists_ae_linear (J ∘ₗ x.flip β)
  obtain ⟨M, hM⟩ := exists_ae_linear (J ∘ₗ TensorProduct.lift (hess x β))
  have e1 : ∀ᵐ y ∂m, ∀ k, first e x β J k y = B y (e k) := ae_all_iff.2 fun k => hB (e k)
  have e2 : ∀ᵐ y ∂m, ∀ a k, second e x β J a k y = TensorProduct.curry (M y) (e a) (e k) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun k => by
      have h := hM (e a ⊗ₜ[ℝ] e k)
      rw [LinearMap.comp_apply, TensorProduct.lift.tmul] at h
      exact h
  have e3 : ∀ᵐ y ∂m, ∀ a k, mid e S x β κ J a k y =
      bent e S κ (TensorProduct.curry (M y)) (e a) (e k) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun k => by
      have h := hM (bendTensor e S κ (e a) (e k))
      rw [LinearMap.comp_apply, lift_bendTensor] at h
      filter_upwards [h] with y hy
      rw [bent_curry]
      exact hy
  have e4 : ∀ᵐ y ∂m, ∀ a b, TensorProduct.curry (M y) (e a) (e b) =
      TensorProduct.curry (M y) (e b) (e a) := by
    have h2 : ∀ a b, second e x β J a b = second e x β J b a := fun a b =>
      congrArg J (hsym (e a) (e b))
    filter_upwards [e2] with y hy a b
    rw [← hy a b, ← hy b a, h2 a b]
  refine ⟨fun y => TensorProduct.curry (M y), B, e1, ?_, fun h0 => ?_, ?_⟩
  · filter_upwards [e4] with y hy u v
    have h1 : TensorProduct.curry (M y) = (TensorProduct.curry (M y)).flip :=
      e.toBasis.ext fun a => e.toBasis.ext fun b => by
        rw [e.coe_toBasis]
        exact hy a b
    exact congrArg (fun f : E →ₗ[ℝ] E →ₗ[ℝ] H => f u v) h1
  · have h1 : (J ∘ₗ TensorProduct.lift (hess x β)) (∑ c, e c ⊗ₜ[ℝ] e c) = 0 := by
      rw [LinearMap.comp_apply, map_sum]
      simp only [TensorProduct.lift.tmul, hess_apply]
      exact h0
    have h := hM (∑ c, e c ⊗ₜ[ℝ] e c)
    rw [h1] at h
    filter_upwards [h, Lp.coeFn_zero H (ENNReal.ofReal (s + 2)) m] with y h2 h3
    have h4 : trip e LinearMap.id (TensorProduct.curry (M y)) = M y (∑ c, e c ⊗ₜ[ℝ] e c) :=
      (map_sum (M y) _ _).symm
    exact h4.trans (h2.symm.trans h3)
  · have e5 : ∀ᵐ y ∂m, ∀ a, pack (H := H) (K := α) m (ENNReal.ofReal (s + 2)) (first e x β J, mid e S x β κ J a) y =
        (WithLp.toLp 2 fun k => first e x β J k y, WithLp.toLp 2 fun k => mid e S x β κ J a k y) :=
      ae_all_iff.2 fun a => pack_ae _ _
    have e6 : ∀ᵐ y ∂m, ∀ a, pack (H := H) (K := α) m (ENNReal.ofReal (s + 2)) (second e x β J a, third e S x β κ J a) y =
        (WithLp.toLp 2 fun k => second e x β J a k y,
          WithLp.toLp 2 fun k => third e S x β κ J a k y) := ae_all_iff.2 fun a => pack_ae _ _
    filter_upwards [e1, e2, e3, e5, e6] with y a1 a2 a3 a5 a6 a
    have g1 : pack (H := H) (K := α) m (ENNReal.ofReal (s + 2)) (first e x β J, mid e S x β κ J a) y =
        (gradVec e (B y), gradVec e (bent e S κ (TensorProduct.curry (M y)) (e a))) :=
      (a5 a).trans (Prod.ext (congrArg (WithLp.toLp 2) (funext a1))
        (congrArg (WithLp.toLp 2) (funext fun k => a3 a k)))
    have g2 : pack (H := H) (K := α) m (ENNReal.ofReal (s + 2)) (second e x β J a, third e S x β κ J a) y =
        (gradVec e (TensorProduct.curry (M y) (e a)),
          WithLp.toLp 2 fun k => third e S x β κ J a k y) :=
      (a6 a).trans (Prod.ext (congrArg (WithLp.toLp 2) (funext fun k => a2 a k)) rfl)
    rw [fluxAt, g1, g2]
    rfl

variable {S x β}

theorem ae_sum_third {T : A →ₗ[ℝ] F} (hX : IsPlaneGapData S x T β) (hS : IsNine S)
    (hι : Fintype.card ι = 9) (hα : Fintype.card α = 16)
    (hJ : ∀ c, J (x c (turned e x β LinearMap.id)) = 0) :
    ∀ᵐ y ∂m, ∀ k, ∑ a, third e S x β κ J a k y = (36 : ℝ) • first e x β J k y :=
  ae_all_iff.2 fun k => by
    have h1 : ∀ᵐ y ∂m, (∑ a, third e S x β κ J a k : Lp H (ENNReal.ofReal (s + 2)) m) y =
        ∑ a, third e S x β κ J a k y :=
      Lp.coeFn_fun_finsetSum Finset.univ fun a => third e S x β κ J a k
    rw [sum_third_eq e S x β κ J hX hS hι hα hJ k] at h1
    filter_upwards [h1, Lp.coeFn_smul (36 : ℝ) (first e x β J k)] with y h2 h3
    rw [← h2, h3]
    rfl

variable (m H) in
/-- **The first derivatives in `L ^ r` are bounded by a sum of derivatives.** -/
theorem exists_flux_le [FiniteDimensional ℝ E] {T : A →ₗ[ℝ] F} (hX : IsPlaneGapData S x T β)
    (hS : IsNine S) (hι : Fintype.card ι = 9) (hα : Fintype.card α = 16) (hs0 : 0 < s)
    (hs : 9 * s ^ 2 < 120 * s + 128) :
    ∃ κ : ℝ, ∀ J : A →ₗ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m,
      J (turned e x β LinearMap.id) = 0 → (∀ c, J (x c (turned e x β LinearMap.id)) = 0) →
        ∀ k, 36 * ‖first e x β J k‖ ^ (s + 2) ≤ ∑ a, flux e S x β κ J a := by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨κ, hκ⟩ := exists_rate_le (F := H) e hS hα hs0 hs
  refine ⟨κ, fun J hJ₀ hJ k₀ => ?_⟩
  have h0 : 0 < s + 2 := by linarith
  obtain ⟨h, B, hB, hsw, htr, hr⟩ := exists_ae_rate e S x β κ J hX.symm
  have key : ∀ᵐ y ∂m, 36 * ‖first e x β J k₀ y‖ ^ (s + 2) ≤ ∑ a, fluxAt e S x β κ J a y := by
    filter_upwards [hB, hsw, htr hJ₀, hr, ae_sum_third e κ J hX hS hι hα hJ]
      with y a0 b1 b2 a1 c1
    have hg : (WithLp.toLp 2 fun k => first e x β J k y : Vec α H) = gradVec e (B y) :=
      congrArg (WithLp.toLp 2) (funext a0)
    have h1 := hκ (h y) (B y) (fun a => WithLp.toLp 2 fun k => third e S x β κ J a k y) b1 b2
      ((sum_toLp c1).trans (by rw [hg]))
    rw [Finset.sum_congr rfl fun a _ => a1 a]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ h0.le)
      (by norm_num)).trans h1
    rw [← hg]
    exact PiLp.norm_apply_le (WithLp.toLp 2 fun k => first e x β J k y : Vec α H) k₀
  have h1 := integral_mono_ae ((integrable_norm_rpow h0 (first e x β J k₀)).const_mul _)
    (integrable_sum_fluxAt e S x β κ J hs0.le) key
  rw [integral_const_mul, ← norm_rpow_eq h0, integral_sum_fluxAt e S x β κ J hs0.le] at h1
  exact h1

end HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine
