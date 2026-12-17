import Mathlib

/-!
# A Riemannian metric on an open set of a vector space: the data

The definitions that the files on geodesics and on curvature share.

* `ChartData U G Γ`: `G` is a Riemannian metric on the open set `U`, with Christoffel symbols `Γ`,
  and its curvature is nonpositive.
* `IsChartExp`: the properties of an exponential map near a point of `U`.
* `exists_sharp`: a positive form on a space of finite dimension represents all linear forms.
-/

open Metric Set
open scoped ContDiff

namespace SmoothCAT

/-! ### Orders of differentiability -/

theorem natCast_le_infty (k : ℕ) : ((k : ℕ∞) : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

theorem one_le_infty : (1 : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast le_top

theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ :=
  natCast_le_infty 2

theorem one_add_one_le_infty : (1 : ℕ∞ω) + 1 ≤ ∞ :=
  one_add_one_eq_two.trans_le two_le_infty

theorem two_add_one_le_infty : (2 : ℕ∞ω) + 1 ≤ ∞ :=
  two_add_one_eq_three.trans_le (natCast_le_infty 3)

theorem infty_add_one_le : (∞ : ℕ∞ω) + 1 ≤ ∞ :=
  le_rfl

theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by
  simp

theorem two_ne_infty : (2 : ℕ∞ω) ≠ ∞ :=
  WithTop.coe_injective.ne (ENat.coe_ne_top 2)

/-! ### Positive forms -/

/-- A vector is determined by its products. -/
theorem eq_of_metric_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v, v ≠ 0 → 0 < B v v) {u v : V}
    (h : ∀ w, B u w = B v w) : u = v := by
  by_contra ne
  have e : B (u - v) (u - v) = 0 :=
    (congrArg (fun L : V →L[ℝ] ℝ => L (u - v)) (B.map_sub u v)).trans
      (sub_eq_zero.2 (h (u - v)))
  exact (hB (u - v) (sub_ne_zero.2 ne)).ne' e

/-- A positive bilinear form on a space of finite dimension represents all linear forms. -/
theorem exists_sharp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ S : (V →L[ℝ] ℝ) →L[ℝ] V, ∀ φ v, B (S φ) v = φ v := by
  have inj : Function.Injective (B : V →ₗ[ℝ] V →L[ℝ] ℝ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra h
    have k := hB v h
    rw [show B v = 0 from hv, zero_apply] at k
    exact lt_irrefl _ k
  have e₀ : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  have : FiniteDimensional ℝ (V →L[ℝ] ℝ) := Module.Finite.equiv e₀
  have fr : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm.trans e₀.finrank_eq
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank fr).1 inj
  let e := LinearEquiv.ofBijective (B : V →ₗ[ℝ] V →L[ℝ] ℝ) ⟨inj, sur⟩
  refine ⟨LinearMap.toContinuousLinearMap (e.symm : (V →L[ℝ] ℝ) →ₗ[ℝ] V), fun φ v => ?_⟩
  have k : e (e.symm φ) = φ := e.apply_symm_apply φ
  exact congrArg (fun ψ : V →L[ℝ] ℝ => ψ v) k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curvature tensor `R(a, b) c` in terms of the Christoffel symbols `Γ z a b = ∇_a b`. -/
noncomputable def chartCurv (Γ : E → E →L[ℝ] E →L[ℝ] E) (z a b c : E) : E :=
  fderiv ℝ Γ z a b c - fderiv ℝ Γ z b a c + Γ z a (Γ z b c) - Γ z b (Γ z a c)

/-- A Riemannian metric `G` on the open set `U`, with Christoffel symbols `Γ`, of nonpositive
curvature. -/
structure ChartData (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E) :
    Prop where
  isOpen : IsOpen U
  smooth_G : ContDiffOn ℝ 1 G U
  smooth_Γ : ContDiffOn ℝ 2 Γ U
  symm_G : ∀ z ∈ U, ∀ a b, G z a b = G z b a
  pos : ∀ z ∈ U, ∀ a, a ≠ 0 → 0 < G z a a
  symm_Γ : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a
  compat : ∀ z ∈ U, ∀ c a b, fderiv ℝ G z c a b = G z (Γ z c a) b + G z a (Γ z c b)
  curv : ∀ z ∈ U, ∀ a b, G z (chartCurv Γ z a b b) a ≤ 0

/-- The properties of the exponential map `e z v` in a chart, for `z` in `B(z₀, ρ)` and `v` in
`B(0, ρ)`. The derivative of `e z` at `v` is `A z v`. -/
structure IsChartExp (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z₀ : E) (ρ δ : ℝ) (e : E → E → E)
    (A : E → E → E →L[ℝ] E) : Prop where
  ρ_pos : 0 < ρ
  δ_pos : 0 < δ
  δ_le : δ ≤ ρ
  zero : ∀ z ∈ ball z₀ ρ, e z 0 = z
  hasFDerivAt : ∀ z ∈ ball z₀ ρ, ∀ v ∈ ball (0 : E) ρ, HasFDerivAt (e z) (A z v) v
  /-- The derivative does not shrink vectors. -/
  expand : ∀ z ∈ ball z₀ ρ, ∀ v ∈ ball (0 : E) ρ, ∀ w,
    G z w w ≤ G (e z v) (A z v w) (A z v w)
  injOn : ∀ z ∈ ball z₀ ρ, InjOn (e z) (ball 0 ρ)
  /-- The image contains a fixed ball, and the inverse is `C¹` there. -/
  inverse : ∀ z ∈ ball z₀ δ, ∃ l : E → E, ContDiffOn ℝ 1 l (ball z₀ δ) ∧
    ∀ y ∈ ball z₀ δ, l y ∈ ball (0 : E) ρ ∧ e z (l y) = y
  /-- `t ↦ e z (t v)` is a geodesic of constant speed. One stays on it after a new start. -/
  geodesic : ∀ z ∈ ball z₀ ρ, ∀ v ∈ ball (0 : E) ρ, ∃ T : ℝ → E, ContinuousOn T (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, e z (t • v) ∈ U ∧
      HasDerivWithinAt (fun s : ℝ => e z (s • v)) (T t) (Icc 0 1) t ∧
      G (e z (t • v)) (T t) (T t) = G z v v ∧
      (e z (t • v) ∈ ball z₀ ρ → T t ∈ ball (0 : E) ρ →
        e (e z (t • v)) ((1 - t) • T t) = e z v ∧ e (e z (t • v)) (-(t • T t)) = z)

end SmoothCAT
