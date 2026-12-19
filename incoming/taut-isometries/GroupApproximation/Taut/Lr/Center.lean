import GroupApproximation.Taut.Isometries.Centre
import GroupApproximation.Taut.Lr.Convex
import GroupApproximation.Taut.Lr.Induce
import GroupApproximation.Taut.Lr.Product

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Bounded affine actions have fixed points

Let a group act by affine isometries `x ↦ π γ x + a γ` on a Banach space with Clarkson's inequality
(`IsConvexNorm`), such as `L ^ r` with `2 ≤ r`. If `a` is bounded, then the action has a fixed point
(`exists_fixed_point_of_bounded`), by the theorem on bounded orbits in the file `Isometries/Centre`.

With `exists_bound_of_induced` this gives fixed points for the actions of one lattice, if another
lattice in the same group has fixed points and the induced cocycle is in `L ^ r`
(`exists_fixed_point_of_induced`).
-/

open Filter MeasureTheory Topology

noncomputable section

namespace GroupApproximation.Taut.Lr

open Kazhdan (Domain)

section Bounded

variable {Γ E : Type*} [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The action by the isometries `x ↦ π γ x + a γ`. -/
def affineAction (π : Γ →* (E ≃ₗᵢ[ℝ] E)) {a : Γ → E} (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    Γ →* (E ≃ᵢ E) where
  toFun γ := (π γ).toIsometryEquiv.trans (IsometryEquiv.addRight (a γ))
  map_one' := IsometryEquiv.ext fun x => by
    have h := ha 1 1
    rw [mul_one, map_one] at h
    have h1 : a 1 = 0 := right_eq_add.1 h
    change π 1 x + a 1 = x
    rw [h1, map_one, add_zero]
    rfl
  map_mul' γ δ := IsometryEquiv.ext fun x => by
    change π (γ * δ) x + a (γ * δ) = π γ (π δ x + a δ) + a γ
    rw [ha, map_mul, map_add, ← add_assoc]
    rfl

/-- **An affine isometric action with a bounded cocycle has a fixed point**, on a complete space
with Clarkson's inequality. -/
theorem exists_fixed_point_of_bounded [CompleteSpace E] {r : ℝ} (hr : 0 < r)
    (hE : IsConvexNorm E r) (π : Γ →* (E ≃ₗᵢ[ℝ] E)) {a : Γ → E}
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) {C : ℝ} (hC : ∀ γ, ‖a γ‖ ≤ C) :
    ∃ x, ∀ γ, π γ x + a γ = x := by
  obtain ⟨x, hx⟩ := Isometries.exists_fixed_of_bounded hr hE (affineAction π ha) (M := C)
    fun γ => by
      change ‖π γ 0 + a γ‖ ≤ C
      rw [map_zero, zero_add]
      exact hC γ
  exact ⟨x, fun γ => hx γ⟩

end Bounded

/-- **Fixed points for one lattice from fixed points for another one.** `Γ` and `Γ₀` are lattices in
the unimodular group `G`. All actions of `Γ₀` on `L ^ r` that come from an action that preserves a
measure have fixed points. Then an action of `Γ` of this kind has a fixed point if there is an
equivariant function `F₀` on `G` whose translates by `Γ₀` differ from it by functions in `L ^ r` of
a fundamental domain of `Γ`. -/
theorem exists_fixed_point_of_induced {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {Γ Γ₀ : Subgroup G} [Countable Γ] [Countable Γ₀] (D : Domain μ Γ)
    (D₀ : Domain μ Γ₀) {X H : Type} [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (hr : 2 ≤ r)
    {π : Γ →* (Lp H (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal r) m)}
    {a : Γ → Lp H (ENNReal.ofReal r) m} (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) (hfix : HasFixedLp Γ₀ H (ENNReal.ofReal r))
    {F₀ : G → Lp H (ENNReal.ofReal r) m} (hF : StronglyMeasurable F₀)
    (hFa : ∀ (γ : Γ) (g : G), F₀ (γ • g) = π γ (F₀ g) + a γ)
    (hL : ∀ k : Γ₀, MemLp (fun g => F₀ (g * (k : G)) - F₀ g) (ENNReal.ofReal r)
      (μ.restrict D.carrier)) :
    ∃ f : Lp H (ENNReal.ofReal r) m, ∀ γ, π γ f + a γ = f := by
  obtain ⟨Φ, hΦ⟩ := exists_product_isometry (ν := pointMeasure D) (m := m) (H := H)
    (p := ENNReal.ofReal r) ENNReal.ofReal_ne_top
  obtain ⟨C, hC⟩ := exists_bound_of_induced D D₀ hπ hfix Φ hΦ hF hFa hL
  exact exists_fixed_point_of_bounded (two_pos.trans_le hr) (isConvexNorm_Lp hr) π ha hC

end GroupApproximation.Taut.Lr
