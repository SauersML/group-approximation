import GroupApproximation.Taut.Cusp.CayleyPlane
import GroupApproximation.Taut.Cusp.Quaternionic
import GroupApproximation.Taut.Isometries.Lattices

/-!
# Every isometric action of every lattice on `L ^ r` has a fixed point

Let `Γ` be a lattice in `Sp(n,1)`, `2 ≤ n`, or in the isometry group of the Cayley hyperbolic plane:
a discrete subgroup of finite covolume, with or without compact quotient. Let it act by isometries
on the real or the complex space `L ^ r` of a sigma-finite measure space. The action is any
homomorphism into the group of all isometries of `L ^ r` onto itself.

* If `2 ≤ r < R`, the action has a fixed point.
* If `1 ≤ r < R` and `r ≠ 2`, its orbits are bounded.

Here `R` is `rStar n` for `Sp(n,1)` and `(26 + 4 √33) / 3` for the plane.

The file only joins two results. The files in `Taut.Cusp` prove the fixed points for all lattices,
for actions whose linear part comes from an action that preserves the measure. The file
`Taut.Isometries.Lattices` passes from these actions to all isometric actions, and states the result
for lattices with compact quotient.

That a lattice has the same range of exponents as the group around it is known: see Theorem 8.6 of
A. Marrakchi and M. de la Salle, *Isometric actions on L_p-spaces: dependence on the value of p*,
arXiv:2001.02490. It uses the induction of U. Bader, A. Furman, T. Gelander and N. Monod, *Property
(T) and rigidity for actions on Banach spaces*, Acta Math. 198 (2007), and the integrability of
lattices in Y. Shalom, *Rigidity, unitary representations of semisimple groups, and fundamental
groups of manifolds with rank one transformation group*, Ann. of Math. 152 (2000).
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Quaternion

namespace GroupApproximation.Taut.Isometries

/-- If every lattice in `G` has fixed points on `L ^ q`, `2 < q < R`, a single lattice has them for
real functions, in the form that the general steps use. -/
theorem hasFixedLp_of_fixedPointsLr {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {R : ℝ} (h : Lr.FixedPointsLr μ R) {Γ : Subgroup G}
    (hΓ : Couplings.IsLattice μ Γ) (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (h1 : 2 < q) (h2 : q < R) :
    Lr.HasFixedLp Γ ℝ (ENNReal.ofReal q) := by
  intro Y _ n _ _ _ _ π a hπ ha
  exact h Γ hΓ Y n ℝ q h1 h2 π a hπ ha

/-! ### The group `Sp(n,1)` -/

section Quaternion

variable {n : ℕ} [MeasurableSpace (hypGroup ℍ[ℝ] n)] [BorelSpace (hypGroup ℍ[ℝ] n)]
  {μ : Measure (hypGroup ℍ[ℝ] n)} [μ.IsHaarMeasure] {Γ : Subgroup (hypGroup ℍ[ℝ] n)}
  {X : Type} [MeasurableSpace X] {m : Measure X} [SigmaFinite m] {r : ℝ}
  [Fact (1 ≤ ENNReal.ofReal r)]

/-- **Every isometric action of a lattice in `Sp(n,1)` on the real space `L ^ r` of a sigma-finite
measure space has a fixed point**, if `2 ≤ n` and `2 ≤ r < rStar n`. The quotient need not be
compact. -/
theorem exists_fixed_point_quaternion_of_isLattice (hn : 2 ≤ n) (hΓ : Couplings.IsLattice μ Γ)
    (hr : 2 ≤ r) (hrn : r < Lr.rStar n)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  haveI := countable_of_discrete hΓ.discrete
  exact exists_fixed_point_of_range
    (fun q _ h1 h2 => hasFixedLp_of_fixedPointsLr (Cusp.quaternionicStatement n hn μ) hΓ q h1 h2)
    (Kazhdan.hasKazhdanPropertyT_lattice hn μ hΓ) hr hrn ρ

/-- **Every isometric action of a lattice in `Sp(n,1)` on the complex space `L ^ r` of a
sigma-finite measure space has a fixed point**, if `2 ≤ n` and `2 ≤ r < rStar n`. The quotient need
not be compact, and the action need not be complex linear. -/
theorem exists_fixed_point_quaternion_complex_of_isLattice (hn : 2 ≤ n)
    (hΓ : Couplings.IsLattice μ Γ) (hr : 2 ≤ r) (hrn : r < Lr.rStar n)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  haveI := countable_of_discrete hΓ.discrete
  exact exists_fixed_point_of_range_complex
    (fun q _ h1 h2 => hasFixedLp_of_fixedPointsLr (Cusp.quaternionicStatement n hn μ) hΓ q h1 h2)
    (Kazhdan.hasKazhdanPropertyT_lattice hn μ hΓ) hr hrn ρ

/-- **Every isometric action of a lattice in `Sp(n,1)` on the real space `L ^ r` of a sigma-finite
measure space has bounded orbits**, if `2 ≤ n`, `1 ≤ r < rStar n` and `r ≠ 2`. The bound is for the
orbit of `0`; an orbit of `f` stays within `‖f‖` of it. -/
theorem exists_bound_quaternion_of_isLattice (hn : 2 ≤ n) (hΓ : Couplings.IsLattice μ Γ)
    (hr : 1 ≤ r) (h2 : r ≠ 2) (hrn : r < Lr.rStar n)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  haveI := countable_of_discrete hΓ.discrete
  exact exists_bound_of_range
    (fun q _ h1 h2 => hasFixedLp_of_fixedPointsLr (Cusp.quaternionicStatement n hn μ) hΓ q h1 h2)
    (two_lt_rStar hn) hr h2 hrn ρ

/-- **Every isometric action of a lattice in `Sp(n,1)` on the complex space `L ^ r` of a
sigma-finite measure space has bounded orbits**, if `2 ≤ n`, `1 ≤ r < rStar n` and `r ≠ 2`. The
bound is for the orbit of `0`; an orbit of `f` stays within `‖f‖` of it. -/
theorem exists_bound_quaternion_complex_of_isLattice (hn : 2 ≤ n) (hΓ : Couplings.IsLattice μ Γ)
    (hr : 1 ≤ r) (h2 : r ≠ 2) (hrn : r < Lr.rStar n)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  haveI := countable_of_discrete hΓ.discrete
  exact exists_bound_of_range_complex
    (fun q _ h1 h2 => hasFixedLp_of_fixedPointsLr (Cusp.quaternionicStatement n hn μ) hΓ q h1 h2)
    (two_lt_rStar hn) hr h2 hrn ρ

end Quaternion

/-! ### The Cayley hyperbolic plane -/

section Cayley

variable {μ : Measure Plane.CayleyIsom} [μ.IsHaarMeasure] {Γ : Subgroup Plane.CayleyIsom}
  {X : Type} [MeasurableSpace X] {m : Measure X} [SigmaFinite m] {r : ℝ}
  [Fact (1 ≤ ENNReal.ofReal r)]

/-- **Every isometric action of a lattice of the Cayley hyperbolic plane on the real space `L ^ r`
of a sigma-finite measure space has a fixed point**, if `2 ≤ r < (26 + 4 √33) / 3`. The quotient
need not be compact. -/
theorem exists_fixed_point_cayley_of_isLattice (hΓ : Couplings.IsLattice μ Γ) (hr : 2 ≤ r)
    (hrn : r < (26 + 4 * √33) / 3)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  haveI := countable_of_discrete hΓ.discrete
  exact exists_fixed_point_of_range
    (fun q _ h1 h2 => hasFixedLp_of_fixedPointsLr (Cusp.planeStatement μ) hΓ q h1 h2)
    (Kazhdan.hasKazhdanPropertyT_of_isLattice_cayleyIsom μ hΓ) hr hrn ρ

/-- **Every isometric action of a lattice of the Cayley hyperbolic plane on the complex space
`L ^ r` of a sigma-finite measure space has a fixed point**, if `2 ≤ r < (26 + 4 √33) / 3`. The
quotient need not be compact, and the action need not be complex linear. -/
theorem exists_fixed_point_cayley_complex_of_isLattice (hΓ : Couplings.IsLattice μ Γ) (hr : 2 ≤ r)
    (hrn : r < (26 + 4 * √33) / 3)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  haveI := countable_of_discrete hΓ.discrete
  exact exists_fixed_point_of_range_complex
    (fun q _ h1 h2 => hasFixedLp_of_fixedPointsLr (Cusp.planeStatement μ) hΓ q h1 h2)
    (Kazhdan.hasKazhdanPropertyT_of_isLattice_cayleyIsom μ hΓ) hr hrn ρ

/-- **Every isometric action of a lattice of the Cayley hyperbolic plane on the real space `L ^ r`
of a sigma-finite measure space has bounded orbits**, if `1 ≤ r < (26 + 4 √33) / 3` and `r ≠ 2`. The
bound is for the orbit of `0`; an orbit of `f` stays within `‖f‖` of it. -/
theorem exists_bound_cayley_of_isLattice (hΓ : Couplings.IsLattice μ Γ) (hr : 1 ≤ r) (h2 : r ≠ 2)
    (hrn : r < (26 + 4 * √33) / 3)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  haveI := countable_of_discrete hΓ.discrete
  have hR : (2 : ℝ) < (26 + 4 * √33) / 3 := by linarith [Real.sqrt_nonneg (33 : ℝ)]
  exact exists_bound_of_range
    (fun q _ h1 h2 => hasFixedLp_of_fixedPointsLr (Cusp.planeStatement μ) hΓ q h1 h2)
    hR hr h2 hrn ρ

/-- **Every isometric action of a lattice of the Cayley hyperbolic plane on the complex space
`L ^ r` of a sigma-finite measure space has bounded orbits**, if `1 ≤ r < (26 + 4 √33) / 3` and
`r ≠ 2`. The bound is for the orbit of `0`; an orbit of `f` stays within `‖f‖` of it. -/
theorem exists_bound_cayley_complex_of_isLattice (hΓ : Couplings.IsLattice μ Γ) (hr : 1 ≤ r)
    (h2 : r ≠ 2) (hrn : r < (26 + 4 * √33) / 3)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  haveI := countable_of_discrete hΓ.discrete
  have hR : (2 : ℝ) < (26 + 4 * √33) / 3 := by linarith [Real.sqrt_nonneg (33 : ℝ)]
  exact exists_bound_of_range_complex
    (fun q _ h1 h2 => hasFixedLp_of_fixedPointsLr (Cusp.planeStatement μ) hΓ q h1 h2)
    hR hr h2 hrn ρ

end Cayley

end GroupApproximation.Taut.Isometries