/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.Laplace
public import HyperbolicLatticeCouplings.Taut.Lr.Pack
public import HyperbolicLatticeCouplings.Taut.Lr.Point

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The first derivatives are bounded by sums of derivatives, in `L ^ r`

Let `J` be a linear map from test functions to `L ^ r`, `r = s + 2`, with values in a Hilbert space.
Its values on the first, second and third derivatives of one test function are the derivatives of
a function on the group (`first`, `second`, `third`). If `J` vanishes on the Laplacian of the test
function and on its derivatives, the inequality at one point of the file `Point` can be integrated
(`exists_flux_le`). It bounds the first derivatives in `L ^ r` by sums of numbers `flux`, which are
derivatives of the integrals of `‖B‖ ^ s ⟪h, B⟫`.
-/

@[expose] public section

open MeasureTheory
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

open Kazhdan

variable {n : ℕ} {b : ℝ → ℝ} (hb : IsProfile b)

/-! ### Derivatives of one test function -/

section Derivatives

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (J : Test n →ₗ[ℝ] E)

/-- The first derivatives. -/
def first (k : Fin n × Fin 4) : E := J (op k.1 (qu k.2) (base hb))

/-- The second derivatives, in the direction `qu p` at the place `i`, rotated by `q`. -/
def second (q : ℍ[ℝ]) (i : Fin n) (p : Fin 4) (k : Fin n × Fin 4) : E :=
  J (op i (qu p * q) (op k.1 (qu k.2 * q) (base hb)))

/-- The derivatives of `second` in the direction `qu p` at the place `i`. -/
def third (q : ℍ[ℝ]) (i : Fin n) (p : Fin 4) (k : Fin n × Fin 4) : E :=
  J (op i (qu p) (op i (qu p * q) (op k.1 (qu k.2 * q) (base hb))))

theorem isGapData_zero : IsGapData op (0 : Test n →ₗ[ℝ] ℝ) (base hb) :=
  isGapData hb fun i y φ ψ => by
    simp only [LinearMap.zero_apply, inner_zero_left, neg_zero]

theorem sum_third_unit {q : ℍ[ℝ]} (hq : IsImUnit q) (k : Fin n × Fin 4) :
    ∑ i, ∑ p, third hb J q i p k = (4 * n : ℝ) • first hb J k := by
  have h := congrArg J ((isGapData_zero hb).sum_sum_unit k.1 (qu k.2) hq)
  simp only [map_sum, map_smul] at h
  exact h

theorem sum_third_one (hJ : ∀ j r, J (op j (qu r) (lap op (base hb))) = 0) (k : Fin n × Fin 4) :
    ∑ i, ∑ p, third hb J 1 i p k = (-(4 * n + 8) : ℝ) • first hb J k := by
  have h := congrArg J ((isGapData_zero hb).sum_sum_one k.1 (qu k.2))
  rw [map_sub, hJ, zero_sub, map_smul, ← neg_smul] at h
  simp only [map_sum] at h
  simp only [third, mul_one]
  exact h

end Derivatives

/-! ### Integrals of a combination -/

theorem integral_combination {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f₁ f₂ f₃ f₄ : Y → ℝ} (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν) (h₃ : Integrable f₃ ν)
    (h₄ : Integrable f₄ ν) (κ a c : ℝ) :
    Integrable (fun y => κ * (a * f₁ y + c * (f₂ y + f₃ y + f₄ y)) - f₁ y) ν ∧
      ∫ y, (κ * (a * f₁ y + c * (f₂ y + f₃ y + f₄ y)) - f₁ y) ∂ν =
        κ * (a * ∫ y, f₁ y ∂ν + c * (∫ y, f₂ y ∂ν + ∫ y, f₃ y ∂ν + ∫ y, f₄ y ∂ν)) -
          ∫ y, f₁ y ∂ν := by
  have i1 : Integrable (fun y => f₂ y + f₃ y) ν := h₂.add h₃
  have i2 : Integrable (fun y => f₂ y + f₃ y + f₄ y) ν := i1.add h₄
  have i3 : Integrable (fun y => a * f₁ y) ν := h₁.const_mul a
  have i4 : Integrable (fun y => c * (f₂ y + f₃ y + f₄ y)) ν := i2.const_mul c
  have i5 : Integrable (fun y => a * f₁ y + c * (f₂ y + f₃ y + f₄ y)) ν := i3.add i4
  have i6 : Integrable (fun y => κ * (a * f₁ y + c * (f₂ y + f₃ y + f₄ y))) ν := i5.const_mul κ
  refine ⟨i6.sub h₁, ?_⟩
  rw [integral_sub i6 h₁, integral_const_mul, integral_add i3 i4, integral_const_mul,
    integral_const_mul, integral_add i1 h₄, integral_add h₂ h₃]

/-! ### The inequality in `L ^ r` -/

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {s : ℝ}

theorem sum_sum_toLp {v : Fin n → Fin 4 → Fin n × Fin 4 → H} {w : Fin n × Fin 4 → H} {c : ℝ}
    (h : ∀ k, ∑ i, ∑ p, v i p k = c • w k) :
    ∑ i, ∑ p, (WithLp.toLp 2 (v i p) : Vec n H) = c • (WithLp.toLp 2 w : Vec n H) := by
  have h1 : ∑ i, ∑ p, v i p = c • w := funext fun k => by
    simp only [Finset.sum_apply]
    exact h k
  have h2 : ∑ i, ∑ p, (WithLp.toLp 2 (v i p) : Vec n H) = WithLp.toLp 2 (∑ i, ∑ p, v i p) := by
    simp only [WithLp.toLp_sum]
  rw [h2, h1]
  rfl

variable [Fact (1 ≤ ENNReal.ofReal (s + 2))] (J : Test n →ₗ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m)

/-- The derivative of `‖B‖ ^ s ⟪h, B⟫` at one point, for the first derivatives `B` and the second
derivatives `h` rotated by `q`. -/
def fluxAt (q : ℍ[ℝ]) (i : Fin n) (p : Fin 4) (x : X) : ℝ :=
  weightDeriv s (pack (H := H) (K := Fin n × Fin 4) m (ENNReal.ofReal (s + 2)) (first hb J, second hb J q i p) x)
    (pack (H := H) (K := Fin n × Fin 4) m (ENNReal.ofReal (s + 2)) (second hb J 1 i p, third hb J q i p) x)

/-- The integral of `fluxAt`. -/
def flux (q : ℍ[ℝ]) (i : Fin n) (p : Fin 4) : ℝ := ∫ x, fluxAt hb J q i p x ∂m

theorem integrable_fluxAt (hs0 : 0 ≤ s) (q : ℍ[ℝ]) (i : Fin n) (p : Fin 4) :
    Integrable (fluxAt hb J q i p) m :=
  (isGrowth_weight (F := Vec n H) hs0).integrable_deriv (by linarith) _ _

theorem integrable_sum_fluxAt (hs0 : 0 ≤ s) (q : ℍ[ℝ]) :
    Integrable (fun x => ∑ i, ∑ p, fluxAt hb J q i p x) m :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ =>
    integrable_fluxAt hb J hs0 q i p

theorem integral_sum_fluxAt (hs0 : 0 ≤ s) (q : ℍ[ℝ]) :
    ∫ x, ∑ i, ∑ p, fluxAt hb J q i p x ∂m = ∑ i, ∑ p, flux hb J q i p := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ =>
    integrable_fluxAt hb J hs0 q i p]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finsetSum _ fun p _ => integrable_fluxAt hb J hs0 q i p

/-- At almost every point the values of `J` are those of linear and bilinear maps. -/
theorem exists_ae_rate :
    ∃ (h : X → Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] H) (B : X → Fin n → ℍ[ℝ] →ₗ[ℝ] H),
      (∀ᵐ x ∂m, ∀ k : Fin n × Fin 4, first hb J k x = B x k.1 (qu k.2)) ∧
        (∀ᵐ x ∂m, swap (h x) = h x) ∧
        (J (lap op (base hb)) = 0 → ∀ᵐ x ∂m, trace (h x) = 0) ∧
        ∀ q, ∀ᵐ x ∂m, ∀ i p, fluxAt hb J q i p x =
          rate (h x) (B x) s q (WithLp.toLp 2 fun k => third hb J q i p k x) i p := by
  have hB : ∀ j, ∃ B : X → ℍ[ℝ] →ₗ[ℝ] H, ∀ y, ∀ᵐ x ∂m, J (op j y (base hb)) x = B x y := fun j =>
    exists_ae_linear (J ∘ₗ (op j).flip (base hb))
  have hh : ∀ i j, ∃ h : X → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] H, ∀ y z, ∀ᵐ x ∂m,
      J (op i y (op j z (base hb))) x = h x y z := fun i j =>
    exists_ae_bilinear (LinearMap.mk₂ ℝ (fun y z => J (op i y (op j z (base hb))))
      (fun y y' z => by simp only [map_add, LinearMap.add_apply])
      (fun c y z => by simp only [map_smul, LinearMap.smul_apply])
      (fun y z z' => by simp only [map_add, LinearMap.add_apply])
      (fun c y z => by simp only [map_smul, LinearMap.smul_apply]))
  choose B hB using hB
  choose h hh using hh
  have e1 : ∀ᵐ x ∂m, ∀ k : Fin n × Fin 4, first hb J k x = B k.1 x (qu k.2) :=
    ae_all_iff.2 fun k => hB _ _
  have e2 : ∀ q, ∀ᵐ x ∂m, ∀ i p (k : Fin n × Fin 4),
      second hb J q i p k x = h i k.1 x (qu p * q) (qu k.2 * q) := fun q =>
    ae_all_iff.2 fun i => ae_all_iff.2 fun p => ae_all_iff.2 fun k => hh _ _ _ _
  have e5 : ∀ᵐ x ∂m, ∀ i j p r, h j i x (qu r) (qu p) = h i j x (qu p) (qu r) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun p => ae_all_iff.2 fun r => by
      filter_upwards [hh j i (qu r) (qu p), hh i j (qu p) (qu r)] with x a1 a2
      rw [← a1, ← a2, op_symm hb]
  have e6 : J (lap op (base hb)) = 0 → ∀ᵐ x ∂m, trace (fun i j => h i j x) = 0 := fun h1 => by
    simp only [lap, map_sum] at h1
    have h2 := ae_sum_sum fun i p => J (op i (qu p) (op i (qu p) (base hb)))
    rw [h1] at h2
    have h3 : ∀ᵐ x ∂m, ∀ i p, J (op i (qu p) (op i (qu p) (base hb))) x = h i i x (qu p) (qu p) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun p => hh _ _ _ _
    filter_upwards [h2, h3, Lp.coeFn_zero H (ENNReal.ofReal (s + 2)) m] with x a1 a2 a3
    have h4 : trace (fun i j => h i j x) =
        ∑ i, ∑ p, J (op i (qu p) (op i (qu p) (base hb))) x :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => (a2 i p).symm
    exact h4.trans (a1.symm.trans a3)
  refine ⟨fun x i j => h i j x, fun x j => B j x, e1, e5.mono fun x a => swap_eq a, e6,
    fun q => ?_⟩
  have e3 : ∀ᵐ x ∂m, ∀ i p, pack (H := H) (K := Fin n × Fin 4) m (ENNReal.ofReal (s + 2)) (first hb J, second hb J q i p) x =
      (WithLp.toLp 2 fun k => first hb J k x, WithLp.toLp 2 fun k => second hb J q i p k x) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun p => pack_ae _ _
  have e4 : ∀ᵐ x ∂m, ∀ i p, pack (H := H) (K := Fin n × Fin 4) m (ENNReal.ofReal (s + 2)) (second hb J 1 i p, third hb J q i p) x =
      (WithLp.toLp 2 fun k => second hb J 1 i p k x, WithLp.toLp 2 fun k => third hb J q i p k x) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun p => pack_ae _ _
  filter_upwards [e1, e2 q, e2 1, e3, e4] with x a1 a2 a3 a4 a5 i p
  have g1 : pack (H := H) (K := Fin n × Fin 4) m (ENNReal.ofReal (s + 2)) (first hb J, second hb J q i p) x =
      (gradVec (fun j => B j x), hessVec q (fun i j => h i j x) i p) :=
    (a4 i p).trans (Prod.ext (congrArg (WithLp.toLp 2) (funext a1))
      (congrArg (WithLp.toLp 2) (funext fun k => a2 i p k)))
  have g2 : pack (H := H) (K := Fin n × Fin 4) m (ENNReal.ofReal (s + 2)) (second hb J 1 i p, third hb J q i p) x =
      (hessVec 1 (fun i j => h i j x) i p, WithLp.toLp 2 fun k => third hb J q i p k x) :=
    (a5 i p).trans (Prod.ext (congrArg (WithLp.toLp 2) (funext fun k => a3 i p k)) rfl)
  rw [fluxAt, g1, g2]
  rfl

theorem ae_sum_third {q : ℍ[ℝ]} {c : ℝ}
    (h : ∀ k, ∑ i, ∑ p, third hb J q i p k = c • first hb J k) :
    ∀ᵐ x ∂m, ∀ k, ∑ i, ∑ p, third hb J q i p k x = c • first hb J k x :=
  ae_all_iff.2 fun k => by
    have h1 := ae_sum_sum fun i p => third hb J q i p k
    rw [h k] at h1
    filter_upwards [h1, Lp.coeFn_smul c (first hb J k)] with x h2 h3
    rw [← h2, h3]
    rfl

/-- **The first derivatives in `L ^ r` are bounded by sums of derivatives.** -/
theorem exists_flux_le (hn : 2 ≤ n) (hs0 : 0 < s)
    (hs : ((n + 2) * s) ^ 2 < 4 * (n + 1) * ((4 * n - 1) * s + 4 * n)) :
    ∃ κ : ℝ, ∀ J : Test n →ₗ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m, J (lap op (base hb)) = 0 →
      (∀ j r, J (op j (qu r) (lap op (base hb))) = 0) → ∀ k,
        (4 * n + 8) * ‖first hb J k‖ ^ (s + 2) ≤
          κ * (3 * n * ∑ i, ∑ p, flux hb J 1 i p +
            (n + 2) * (∑ i, ∑ p, flux hb J qi i p + ∑ i, ∑ p, flux hb J qj i p +
              ∑ i, ∑ p, flux hb J qk i p)) - ∑ i, ∑ p, flux hb J 1 i p := by
  obtain ⟨κ, hκ⟩ := exists_rate_le (H := H) hn hs0 hs
  refine ⟨κ, fun J hJ₀ hJ k₀ => ?_⟩
  have h0 : 0 < s + 2 := by linarith
  obtain ⟨h, B, hB, hsw, htr, hr⟩ := exists_ae_rate hb J
  have hi := integrable_sum_fluxAt hb J hs0.le
  obtain ⟨i1, i2⟩ := integral_combination (hi 1) (hi qi) (hi qj) (hi qk) κ (3 * n) (n + 2)
  have key : ∀ᵐ x ∂m, (4 * n + 8) * ‖first hb J k₀ x‖ ^ (s + 2) ≤
      κ * (3 * n * ∑ i, ∑ p, fluxAt hb J 1 i p x +
        (n + 2) * (∑ i, ∑ p, fluxAt hb J qi i p x + ∑ i, ∑ p, fluxAt hb J qj i p x +
          ∑ i, ∑ p, fluxAt hb J qk i p x)) - ∑ i, ∑ p, fluxAt hb J 1 i p x := by
    filter_upwards [hB, hsw, htr hJ₀, hr 1, hr qi, hr qj, hr qk,
      ae_sum_third hb J (sum_third_one hb J hJ),
      ae_sum_third hb J (sum_third_unit hb J (Or.inl rfl)),
      ae_sum_third hb J (sum_third_unit hb J (Or.inr (Or.inl rfl))),
      ae_sum_third hb J (sum_third_unit hb J (Or.inr (Or.inr rfl)))]
      with x a0 b1 b2 a1 a2 a3 a4 c1 c2 c3 c4
    have hg : (WithLp.toLp 2 fun k => first hb J k x : Vec n H) = gradVec (B x) :=
      congrArg (WithLp.toLp 2) (funext a0)
    have hg' : ∀ c : ℝ, c • (WithLp.toLp 2 fun k => first hb J k x : Vec n H) =
        c • gradVec (B x) := fun c => by rw [hg]
    have h1 := hκ (h x) (B x) (fun q i p => WithLp.toLp 2 fun k => third hb J q i p k x)
      b1 b2 ((sum_sum_toLp c1).trans (hg' _)) fun q hq => by
        rcases hq with rfl | rfl | rfl
        exacts [(sum_sum_toLp c2).trans (hg' _), (sum_sum_toLp c3).trans (hg' _),
          (sum_sum_toLp c4).trans (hg' _)]
    simp only [a1, a2, a3, a4]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ h0.le)
      (by positivity)).trans h1
    rw [← hg]
    exact PiLp.norm_apply_le (WithLp.toLp 2 fun k => first hb J k x : Vec n H) k₀
  have h1 := integral_mono_ae ((integrable_norm_rpow h0 (first hb J k₀)).const_mul _) i1 key
  rw [i2, integral_const_mul, ← norm_rpow_eq h0] at h1
  simp only [integral_sum_fluxAt hb J hs0.le] at h1
  exact h1

end HyperbolicLatticeCouplings.Lib.Taut.Lr
