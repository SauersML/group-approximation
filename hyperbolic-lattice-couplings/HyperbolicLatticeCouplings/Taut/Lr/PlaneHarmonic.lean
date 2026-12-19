/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.OrbitSmooth
public import HyperbolicLatticeCouplings.Taut.Lr.PlaneEnergy
public import HyperbolicLatticeCouplings.Taut.Lr.Solve
public import Mathlib.Analysis.Calculus.Deriv.Prod

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Equivariant harmonic functions with values in `L ^ r` are constant, for the Cayley plane

Let `G` be a group with an orbit map (`Kazhdan.Orbit.IsOrbit`) whose vector fields have the brackets
of the Cayley hyperbolic plane (`Kazhdan.IsPlaneGapData`). Let `Γ` be a cocompact subgroup that
preserves a measure on a space `X` and acts by affine isometries on `L ^ r` of `X` with values in a
Hilbert space, such that the linear part moves the norms of the values by the action on `X`. Let `u`
be a continuous equivariant function on `G` with values in `L ^ r`, whose averages over the
Laplacian of a function of the size are 0. If `2 < r` and `9 (r - 2)² < 120 (r - 2) + 128`, that is,
`r < (26 + 4 √33) / 3`, about `16.3`, all first derivatives of the averages of `u` vanish
(`first_eq_zero`).

The inequality for the first derivatives in the file `PlaneEnergy` has the integral 0 over a
fundamental domain on its right side (`setIntegral_flux`). For the exponent 2 this is the method of
N. Mok (1995) and P. Pansu (1998), with a formula for the Cayley plane credited to K. Corlette. The
weight `‖B‖ ^ (r - 2)` is known from the work of K. Uhlenbeck on `p`-harmonic maps. C. Blacker and
S. Seto (2019) use such a weight together with a parallel tensor, for functions on Kähler manifolds.
-/

@[expose] public section

open MeasureTheory Topology
open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine

open Kazhdan.Orbit
open Kazhdan (Domain IsNine IsPlaneGapData turned)

/-- The derivatives of test functions along the vector fields `Y v`. -/
abbrev ops {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : W →L[ℝ] ℝ) (Y : E →ₗ[ℝ] W →L[ℝ] W) :
    E →ₗ[ℝ] Test σ →ₗ[ℝ] Test σ := der σ ∘ₗ Y

variable {W E G α ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Fintype α] [DecidableEq α] [Fintype ι]
  {σ : W →L[ℝ] ℝ} {Y : E →ₗ[ℝ] W →L[ℝ] W} {p : G → W} {rot : E → ℝ → G}
  (hO : IsOrbit σ Y p rot) {μ : Measure G} [μ.IsHaarMeasure] (e : OrthonormalBasis α ℝ E)
  (S : ι → E →ₗ[ℝ] E) {b : ℝ → ℝ} (hb : IsProfile b) (κ : ℝ)

/-! ### Test functions with integral 0 -/

include hO in
variable (μ) in
theorem integral_fn_ops (v : E) (φ : Test σ) : ∫ g, fn p (ops σ Y v φ) g ∂μ = 0 :=
  hO.integral_fn_der μ v φ

include hO in
variable (μ) in
theorem integral_fn_bend (v w : E) :
    ∫ g, fn p (bend e S (ops σ Y) (base σ hb) κ v w) g ∂μ = 0 := by
  -- the integral as a linear function
  obtain ⟨I, hI⟩ : ∃ I : Test σ →ₗ[ℝ] ℝ, ∀ φ, I φ = ∫ g, fn p φ g ∂μ :=
    ⟨jet hO μ (u := fun _ => (1 : ℝ)) continuous_const 1, fun φ => by
      rw [jet_apply, conv]
      simp only [smul_eq_mul, mul_one]⟩
  have h0 : ∀ (c : E) (φ : Test σ), I (ops σ Y c φ) = 0 := fun c φ => by
    rw [hI, integral_fn_ops hO μ]
  rw [← hI]
  simp only [bend, turned, map_sub, map_smul, map_add, map_sum, h0, smul_zero,
    Finset.sum_const_zero, add_zero, sub_zero]

/-! ### Equivariant functions on the group -/

variable {Γ : Subgroup G} {X : Type*} [MeasurableSpace X] {m : Measure X} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {s : ℝ}
  [Fact (1 ≤ ENNReal.ofReal (s + 2))] {u : G → Lp H (ENNReal.ofReal (s + 2)) m}
  {π : Γ →* (Lp H (ENNReal.ofReal (s + 2)) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m)}
  {c : Γ → Lp H (ENNReal.ofReal (s + 2)) m}

/-- The derivative of the integral of `‖B‖ ^ s ⟪(κ A - H) (a, ·), B⟫` in the direction `a`. -/
theorem hasDerivAt_integral_weight (hs : 0 ≤ s) (hu : Continuous u) (a : α) (g : G) :
    HasDerivAt (fun t => ∫ y, weight s (pack (H := H) (K := α) m _
      (first e (ops σ Y) (base σ hb) (jet hO μ hu (g * rot (e a) t)),
        mid e S (ops σ Y) (base σ hb) κ (jet hO μ hu (g * rot (e a) t)) a) y) ∂m)
      (flux e S (ops σ Y) (base σ hb) κ (jet hO μ hu g) a) 0 := by
  have h1 : ∀ φ, HasDerivAt (fun t => jet hO μ hu (g * rot (e a) t) φ)
      (jet hO μ hu g (ops σ Y (e a) φ)) 0 := fun φ => hasDerivAt_jet hO hu (e a) g φ
  have h2 : HasDerivAt (fun t =>
      (first e (ops σ Y) (base σ hb) (jet hO μ hu (g * rot (e a) t)),
        mid e S (ops σ Y) (base σ hb) κ (jet hO μ hu (g * rot (e a) t)) a))
      (second e (ops σ Y) (base σ hb) (jet hO μ hu g) a,
        third e S (ops σ Y) (base σ hb) κ (jet hO μ hu g) a) 0 :=
    HasDerivAt.prodMk (hasDerivAt_pi.2 fun k => h1 (ops σ Y (e k) (base σ hb)))
      (hasDerivAt_pi.2 fun k => h1 (bend e S (ops σ Y) (base σ hb) κ (e a) (e k)))
  have h3 := (pack (H := H) (K := α) m (ENNReal.ofReal (s + 2))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h4 := (isGrowth_weight (F := Vec α H) hs).hasDerivAt_integral (by linarith)
    (β := fun t => pack (H := H) (K := α) m (ENNReal.ofReal (s + 2)) (first e (ops σ Y) (base σ hb) (jet hO μ hu (g * rot (e a) t)),
      mid e S (ops σ Y) (base σ hb) κ (jet hO μ hu (g * rot (e a) t)) a)) h3
  have h5 : g * rot (e a) 0 = g := by rw [hO.rot_zero, mul_one]
  simp only [h5] at h4
  exact h4

theorem continuous_integral_weight (hs : 0 ≤ s) (hu : Continuous u) (a : α) :
    Continuous fun g => ∫ y, weight s (pack (H := H) (K := α) m _
      (first e (ops σ Y) (base σ hb) (jet hO μ hu g),
        mid e S (ops σ Y) (base σ hb) κ (jet hO μ hu g) a) y) ∂m :=
  ((isGrowth_weight (F := Vec α H) hs).continuous_integral (by linarith)).comp
    ((pack (H := H) (K := α) m (ENNReal.ofReal (s + 2))).continuous.comp (Continuous.prodMk
      (continuous_pi fun _ => continuous_jet hO hu _)
      (continuous_pi fun _ => continuous_jet hO hu _)))

variable (hu : Continuous u) (hi : ∀ (γ : Γ) (g : G), u (γ • g) = π γ (u g) + c γ)
include hi

theorem jet_smul {φ : Test σ} (hφ : ∫ g, fn p φ g ∂μ = 0) (γ : Γ) (g : G) :
    jet hO μ hu (γ • g) φ = π γ (jet hO μ hu g φ) :=
  jet_affine hO hu (fun k => (congrArg u (mul_assoc (γ : G) g k)).trans (hi γ (g * k))) hφ

variable (D : Domain μ Γ) (hD : IsCompact (closure D.carrier))
include D hD

/-- The families of averages are bounded on the group. -/
theorem exists_pack_bound {φ ψ : α → Test σ} (hφ : ∀ k, ∫ g, fn p (φ k) g ∂μ = 0)
    (hψ : ∀ k, ∫ g, fn p (ψ k) g ∂μ = 0) : ∃ R : ℝ, ∀ g,
      ‖pack (H := H) (K := α) m (ENNReal.ofReal (s + 2))
        (fun k => jet hO μ hu g (φ k), fun k => jet hO μ hu g (ψ k))‖ ≤ R := by
  have h1 : ∀ φ : α → Test σ, (∀ k, ∫ g, fn p (φ k) g ∂μ = 0) →
      ∃ C : ℝ, ∀ g, ‖fun k => jet hO μ hu g (φ k)‖ ≤ C := fun φ hφ => by
    choose C hC using fun k => exists_bound D hD (continuous_jet hO (μ := μ) hu (φ k)) fun γ g => by
      rw [jet_smul hO hu hi (hφ k), LinearIsometryEquiv.norm_map]
    have h0 : ∀ k, 0 ≤ C k := fun k => (norm_nonneg _).trans (hC k 1)
    exact ⟨∑ k, C k, fun g => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => h0 k)).2
      fun k => (hC k g).trans (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k))⟩
  obtain ⟨C, hC⟩ := h1 φ hφ
  obtain ⟨C', hC'⟩ := h1 ψ hψ
  refine ⟨‖pack m (ENNReal.ofReal (s + 2)) (H := H) (K := α)‖ * max C C', fun g => ?_⟩
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_def]
  exact max_le_max (hC g) (hC' g)

variable [Countable Γ] [μ.IsMulRightInvariant] [MulAction Γ X] [MeasurableConstSMul Γ X]
  [SMulInvariantMeasure Γ X m]

/-- The integral of `flux` over a fundamental domain is 0. -/
theorem setIntegral_flux (hs : 0 ≤ s) (hπ : ∀ γ f, ∀ᵐ y ∂m, ‖π γ f y‖ = ‖f (γ⁻¹ • y)‖) (a : α) :
    IntegrableOn (fun g => flux e S (ops σ Y) (base σ hb) κ (jet hO μ hu g) a) D.carrier μ ∧
      ∫ g in D.carrier, flux e S (ops σ Y) (base σ hb) κ (jet hO μ hu g) a ∂μ = 0 := by
  obtain ⟨R, hR⟩ := exists_pack_bound hO (s := s) (φ := fun k => ops σ Y (e k) (base σ hb))
    (ψ := fun k => bend e S (ops σ Y) (base σ hb) κ (e a) (e k)) hu hi D hD
    (fun k => integral_fn_ops hO μ _ _) fun k => integral_fn_bend hO μ e S hb κ _ _
  obtain ⟨R', hR'⟩ := exists_pack_bound hO (s := s)
    (φ := fun k => ops σ Y (e a) (ops σ Y (e k) (base σ hb)))
    (ψ := fun k => ops σ Y (e a) (bend e S (ops σ Y) (base σ hb) κ (e a) (e k))) hu hi D hD
    (fun k => integral_fn_ops hO μ _ _) fun k => integral_fn_ops hO μ _ _
  refine setIntegral_deriv hO D hD (v := e a) (continuous_integral_weight hO e S hb κ hs hu a)
    (fun γ g => ?_) (hasDerivAt_integral_weight hO e S hb κ hs hu a) (C := (2 + s) *
      (2 ^ (s + 2) * (max R R' ^ (s + 2) + max R R' ^ (s + 2)))) fun g => ?_
  · exact integral_weight_smul s (L := (π γ).toLinearEquiv.toLinearMap) (hπ γ)
      (fun k => jet_smul hO hu hi (integral_fn_ops hO μ _ _) γ g)
      fun k => jet_smul hO hu hi (integral_fn_bend hO μ e S hb κ _ _) γ g
  · exact (isGrowth_weight (F := Vec α H) hs).norm_integral_deriv_le (by linarith)
      ((hR g).trans (le_max_left _ _)) ((hR' g).trans (le_max_right _ _))

/-- **A harmonic equivariant function has no derivatives.** -/
theorem first_eq_zero [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {T : Test σ →ₗ[ℝ] F}
    (hX : IsPlaneGapData S (ops σ Y) T (base σ hb)) (hS : IsNine S)
    (hι : Fintype.card ι = 9) (hα : Fintype.card α = 16) (hs0 : 0 < s)
    (hs : 9 * s ^ 2 < 120 * s + 128) (hπ : ∀ γ f, ∀ᵐ y ∂m, ‖π γ f y‖ = ‖f (γ⁻¹ • y)‖)
    (hL : ∀ g, jet hO μ hu g (turned e (ops σ Y) (base σ hb) LinearMap.id) = 0) (g : G) (k : α) :
    first e (ops σ Y) (base σ hb) (jet hO μ hu g) k = 0 := by
  have hJ : ∀ g v, jet hO μ hu g
      (ops σ Y v (turned e (ops σ Y) (base σ hb) LinearMap.id)) = 0 := fun g v => by
    have h1 := hasDerivAt_jet hO (μ := μ) hu v g
      (turned e (ops σ Y) (base σ hb) LinearMap.id)
    simp only [hL] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) _)
  obtain ⟨κ, hκ⟩ := exists_flux_le e m H hX hS hι hα hs0 hs
  have hf := setIntegral_flux hO e S hb κ hu hi D hD hs0.le hπ
  have i1 : IntegrableOn
      (fun g => ∑ a, flux e S (ops σ Y) (base σ hb) κ (jet hO μ hu g) a) D.carrier μ :=
    integrable_finsetSum _ fun a _ => (hf a).1
  have i2 : ∫ g in D.carrier, ∑ a, flux e S (ops σ Y) (base σ hb) κ (jet hO μ hu g) a ∂μ = 0 := by
    rw [integral_finsetSum _ fun a _ => (hf a).1]
    exact Finset.sum_eq_zero fun a _ => (hf a).2
  have h0 : 0 < s + 2 := by linarith
  have hc : Continuous fun g => first e (ops σ Y) (base σ hb) (jet hO μ hu g) k :=
    continuous_jet hO hu _
  have h3 := setIntegral_mono_on ((integrableOn_domain D hD
    (hc.norm.rpow_const fun _ => Or.inr h0.le)).const_mul _) i1 D.measurableSet
    fun g _ => hκ (jet hO μ hu g) (hL g) (hJ g) k
  rw [i2, integral_const_mul] at h3
  exact eq_zero_of_setIntegral_le D hD hc (fun γ g => by
    change ‖jet hO μ hu (γ • g) (ops σ Y (e k) (base σ hb))‖ = _
    rw [jet_smul hO hu hi (integral_fn_ops hO μ _ _), LinearIsometryEquiv.norm_map]
    rfl) h0 (by linarith) g

end HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine
