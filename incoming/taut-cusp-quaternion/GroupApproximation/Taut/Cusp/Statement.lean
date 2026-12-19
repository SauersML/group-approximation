import GroupApproximation.Taut.Couplings.Statement
import GroupApproximation.Taut.Lr.Range
import GroupApproximation.Taut.Model.Group
import GroupApproximation.Taut.Frame.PlaneAllGroups
import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false

/-!
# Fixed points on `L ^ r` for all lattices: the statements

`FixedPointsLr μ r₀` says: for every lattice `Γ` in the group `G` with the Haar measure `μ`, and for
`2 < r < r₀`, every affine action of `Γ` on `L ^ r` of a space `X` with a σ-finite measure, with
values in a Hilbert space, has a fixed point, if `Γ` preserves the measure of `X` and the linear
part moves the norms of the values by the action on `X`. The lattice may have torsion, and its
quotient need not be compact.

This is not every action by isometries: those that also rescale the measure are not covered.

`QuaternionicStatement` is this for `Sp(n,1)`, `2 ≤ n`, with `r₀ = rStar n`, and `PlaneStatement` is
this for the isometry group of the Cayley hyperbolic plane, with `r₀ = (26 + 4 √33) / 3`.

For lattices with compact quotient this is proved in the files `Full` and `PlaneFull`. These files
do not need that the measure of `X` is σ-finite. On paper the step to all lattices follows from two
theorems of A. Marrakchi and M. de la Salle (arXiv:2001.02490), for real functions on standard
measure spaces: Theorem 4.3, which leads from all isometric actions to those that preserve a
measure, and Theorem 8.6, by which all lattices in such a group have the same critical exponent.

Theorem 8.6 uses the induction of affine actions of U. Bader, A. Furman, T. Gelander and N. Monod
(2007), and that these lattices are integrable of every order below `4 n + 2` and below `22`. The
integrability is due to R. Schwartz, in the appendix of Y. Shalom, Ann. of Math. 152 (2000); for the
exponents other than 2 and for the Cayley plane see the appendix of Marrakchi and de la Salle.
-/

open MeasureTheory
open scoped Quaternion

namespace GroupApproximation.Taut.Lr

/-- Every lattice in `G` has fixed points on `L ^ r`, `2 < r < r₀`, for the affine actions whose
linear part moves the norms of the values by an action that preserves the measure, which is assumed
σ-finite. -/
def FixedPointsLr {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)
    (r₀ : ℝ) : Prop :=
  ∀ (Γ : Subgroup G), Couplings.IsLattice μ Γ →
    ∀ (X : Type) [MeasurableSpace X] (m : Measure X) [SigmaFinite m] [MulAction Γ X]
      [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m] (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)],
      2 < r → r < r₀ →
        ∀ (π : Γ →* (Lp H (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal r) m))
          (a : Γ → Lp H (ENNReal.ofReal r) m),
          (∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) →
            (∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) →
              ∃ f : Lp H (ENNReal.ofReal r) m, ∀ γ, π γ f + a γ = f

/-- All lattices in `Sp(n,1)`, `2 ≤ n`. -/
def QuaternionicStatement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ [MeasurableSpace (hypGroup ℍ[ℝ] n)] [BorelSpace (hypGroup ℍ[ℝ] n)]
    (μ : Measure (hypGroup ℍ[ℝ] n)) [μ.IsHaarMeasure], FixedPointsLr μ (rStar n)

/-- All lattices in the isometry group of the Cayley hyperbolic plane. -/
def PlaneStatement : Prop :=
  ∀ (μ : Measure Plane.CayleyIsom) [μ.IsHaarMeasure], FixedPointsLr μ ((26 + 4 * √33) / 3)

end GroupApproximation.Taut.Lr
