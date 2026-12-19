/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Kazhdan.DelormeFixedPoint
public import HyperbolicLatticeCouplings.Taut.Isometries.Transfer
public import HyperbolicLatticeCouplings.Taut.Lr.Instances
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Every isometric action of these lattices on `L ^ r` has a fixed point

Let `Γ` be a discrete subgroup with compact quotient of `Sp(n,1)`, `2 ≤ n`, or of the isometry group
of the Cayley hyperbolic plane. Let it act by isometries on the real or the complex space `L ^ r` of
a sigma-finite measure space. Nothing else is asked of the action: it need not be linear, in the
complex case its linear part need not be complex linear, and it may rescale the measure of the
space. Then it has a fixed point

* for `2 ≤ r < rStar n` in the case of `Sp(n,1)` (`exists_fixed_point_quaternion`,
  `exists_fixed_point_quaternion_complex`), where
  `rStar n = 2 + 2 ((4 n - 1) (n + 1) + (2 n + 1) √((n + 1) (5 n + 1))) / (n + 2)²`; this is
  `(37 + 5 √33) / 8`, about `8.2`, for `n = 2`, and `10` for `n = 3`;
* for `2 ≤ r < (26 + 4 √33) / 3`, about `16.3`, in the case of the Cayley hyperbolic plane
  (`exists_fixed_point_cayley`, `exists_fixed_point_cayley_complex`).

For `1 ≤ r < 2` the theorem here is that the orbit of `0` is bounded, and so is every other orbit
(`exists_bound_quaternion`, `exists_bound_cayley`, and the same names with `_complex`). That bounded
orbits give a fixed point is known for these `r` as well (U. Bader, A. Furman, T. Gelander and N.
Monod 2007 for `1 < r`, U. Bader, T. Gelander and N. Monod 2012 for `r = 1`), but it is not in this
file.

For `r = 2` this is P. Delorme's theorem for groups with property (T). For `r ≠ 2` it is the fixed
point theorem for actions that preserve a measure, used for an exponent `q` with `2 < q` and `r < q`
below the bound, and Theorem 4.3 of A. Marrakchi and M. de la Salle (arXiv:2001.02490), which leads
from all isometric actions to those. Their theorem is for complex `L ^ p` of a standard measure
space and complex linear parts. The proof here follows their idea and also covers real spaces, every
sigma-finite space, and linear parts that are only real linear.

*What is not stated.* Lattices without compact quotient, and the groups `Sp(n,1)` and `CayleyIsom`
themselves. The exponent `r = rStar n` (for the plane `r = (26 + 4 √33) / 3`) and larger ones.
Closed subspaces of `L ^ r`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal Quaternion

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

/-! ### Groups with property (T) and fixed points above the exponent 2 -/

/-- The case of a Hilbert space: P. Delorme's theorem for actions by isometries. -/
theorem exists_fixed_point_hilbert {Γ : Type} [Group Γ] (hT : HasKazhdanPropertyT.{0, 0} Γ)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : Γ →* (E ≃ᵢ E)) : ∃ x, ∀ γ, ρ γ x = x := by
  obtain ⟨π, h1, h2⟩ := exists_linear_part ρ
  obtain ⟨x, hx⟩ := Delorme.exists_fixed_point_of_hasKazhdanPropertyT hT π
    (b := fun γ => ρ γ 0) fun γ δ => (h2 γ δ).trans (add_comm _ _)
  exact ⟨x, fun γ => (h1 γ x).trans (hx γ)⟩

/-- A complex Hilbert space is a real one, and an action by isometries doesn't see the scalars. -/
theorem exists_fixed_point_hilbert_complex {Γ : Type} [Group Γ]
    (hT : HasKazhdanPropertyT.{0, 0} Γ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (ρ : Γ →* (E ≃ᵢ E)) : ∃ x, ∀ γ, ρ γ x = x := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  exact exists_fixed_point_hilbert hT ρ

/-- The real space `L ^ 2`. The exponent is a variable, because `ENNReal.ofReal 2` is not `2` by
definition. -/
theorem exists_fixed_point_two {Γ : Type} [Group Γ] (hT : HasKazhdanPropertyT.{0, 0} Γ) {X : Type}
    [MeasurableSpace X] {m : Measure X} {p : ℝ≥0∞} (hp : p = 2) [Fact (1 ≤ p)]
    (ρ : Γ →* (Lp ℝ p m ≃ᵢ Lp ℝ p m)) : ∃ f, ∀ γ, ρ γ f = f := by
  subst hp
  exact exists_fixed_point_hilbert hT ρ

/-- The complex space `L ^ 2`. -/
theorem exists_fixed_point_two_complex {Γ : Type} [Group Γ] (hT : HasKazhdanPropertyT.{0, 0} Γ)
    {X : Type} [MeasurableSpace X] {m : Measure X} {p : ℝ≥0∞} (hp : p = 2) [Fact (1 ≤ p)]
    (ρ : Γ →* (Lp ℂ p m ≃ᵢ Lp ℂ p m)) : ∃ f, ∀ γ, ρ γ f = f := by
  subst hp
  exact exists_fixed_point_hilbert_complex hT ρ

theorem fact_one_le {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨ENNReal.one_le_ofReal.2 hq⟩

section General

variable {Γ : Type} [Group Γ] [Countable Γ] {R : ℝ}
  (h : ∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)], 2 < q → q < R →
    Lr.HasFixedLp Γ ℝ (ENNReal.ofReal q))
  {X : Type} [MeasurableSpace X] {m : Measure X} [SigmaFinite m] {r : ℝ}
  [Fact (1 ≤ ENNReal.ofReal r)]

include h

/-- If the actions on `L ^ q` that preserve a measure have fixed points for all `q` between 2 and
`R`, all isometric actions on `L ^ r` have bounded orbits, `1 ≤ r < R`, `r ≠ 2`. -/
theorem exists_bound_of_range (hR : 2 < R) (hr : 1 ≤ r) (h2 : r ≠ 2) (hrR : r < R)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  obtain ⟨q, hq, hqR⟩ := exists_between (max_lt hrR hR)
  have hq1 : r < q := (le_max_left r 2).trans_lt hq
  have hq2 : 2 < q := (le_max_right r 2).trans_lt hq
  haveI := fact_one_le (one_le_two.trans hq2.le)
  exact exists_bound (zero_lt_one.trans_le hr) h2 hq1 (h q hq2 hqR) ρ

/-- If the actions on `L ^ q` that preserve a measure have fixed points for all `q` between 2 and
`R`, all isometric actions on complex `L ^ r` have bounded orbits, `1 ≤ r < R`, `r ≠ 2`. -/
theorem exists_bound_of_range_complex (hR : 2 < R) (hr : 1 ≤ r) (h2 : r ≠ 2) (hrR : r < R)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  obtain ⟨q, hq, hqR⟩ := exists_between (max_lt hrR hR)
  have hq1 : r < q := (le_max_left r 2).trans_lt hq
  have hq2 : 2 < q := (le_max_right r 2).trans_lt hq
  haveI := fact_one_le (one_le_two.trans hq2.le)
  exact exists_bound_complex (zero_lt_one.trans_le hr) h2 hq1 (h q hq2 hqR) ρ

/-- If the group has property (T), and the actions on `L ^ q` that preserve a measure have fixed
points for all `q` between 2 and `R`, all isometric actions on `L ^ r` have fixed points,
`2 ≤ r < R`. -/
theorem exists_fixed_point_of_range (hT : HasKazhdanPropertyT.{0, 0} Γ) (hr : 2 ≤ r) (hrR : r < R)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  rcases hr.eq_or_lt with h1 | h1
  · exact exists_fixed_point_two hT (by rw [← h1, ENNReal.ofReal_ofNat]) ρ
  · obtain ⟨q, hq, hqR⟩ := exists_between hrR
    have hq2 : 2 < q := h1.trans hq
    haveI := fact_one_le (one_le_two.trans hq2.le)
    exact exists_fixed_point_of_hasFixedLp h1 hq (Lr.isConvexNorm_Lp h1.le) (h q hq2 hqR) ρ

/-- If the group has property (T), and the actions on `L ^ q` that preserve a measure have fixed
points for all `q` between 2 and `R`, all isometric actions on complex `L ^ r` have fixed points,
`2 ≤ r < R`. -/
theorem exists_fixed_point_of_range_complex (hT : HasKazhdanPropertyT.{0, 0} Γ) (hr : 2 ≤ r)
    (hrR : r < R)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  rcases hr.eq_or_lt with h1 | h1
  · exact exists_fixed_point_two_complex hT (by rw [← h1, ENNReal.ofReal_ofNat]) ρ
  · obtain ⟨q, hq, hqR⟩ := exists_between hrR
    have hq2 : 2 < q := h1.trans hq
    haveI := fact_one_le (one_le_two.trans hq2.le)
    exact exists_fixed_point_of_hasFixedLp_complex h1 hq (Lr.isConvexNorm_Lp h1.le) (h q hq2 hqR) ρ

end General

theorem countable_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] {Γ : Subgroup G} (hd : DiscreteTopology Γ) : Countable Γ := by
  haveI := hd
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-! ### The group `Sp(n,1)` -/

section Quaternion

variable {n : ℕ} {Γ : Subgroup (hypGroup ℍ[ℝ] n)} {X : Type} [MeasurableSpace X] {m : Measure X}
  [SigmaFinite m] {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]

theorem two_lt_rStar (hn : 2 ≤ n) : 2 < Lr.rStar n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (4 * (n : ℝ) - 1) * (n + 1) := mul_pos (by linarith) (by linarith)
  have h2 : 0 ≤ (2 * (n : ℝ) + 1) * √((n + 1) * (5 * n + 1)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  rw [Lr.rStar]
  exact lt_add_of_pos_right 2
    (div_pos (mul_pos two_pos (add_pos_of_pos_of_nonneg h1 h2)) (by positivity))

/-- **Every isometric action of a cocompact lattice in `Sp(n,1)` on `L ^ r` has a fixed point**, if
`2 ≤ n` and `2 ≤ r < rStar n`. The action is any homomorphism into the group of all isometries of
the real space `L ^ r` of a sigma-finite measure space onto itself. -/
theorem exists_fixed_point_quaternion (hn : 2 ≤ n) (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set (hypGroup ℍ[ℝ] n), IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (hr : 2 ≤ r)
    (hrn : r < Lr.rStar n)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  letI : MeasurableSpace (hypGroup ℍ[ℝ] n) := borel _
  haveI : BorelSpace (hypGroup ℍ[ℝ] n) := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (hypGroup ℍ[ℝ] n), μ.IsHaarMeasure :=
    ⟨Measure.haar, inferInstance⟩
  haveI := countable_of_discrete hd
  exact exists_fixed_point_of_range (fun q _ h1 h2 => Lr.hasFixedLp_quaternion hn hd hco ℝ h1 h2)
    (Kazhdan.hasKazhdanPropertyT_lattice hn μ (Lr.isLattice_of_cocompact μ hd hco)) hr hrn ρ

/-- **Every isometric action of a cocompact lattice in `Sp(n,1)` on complex `L ^ r` has a fixed
point**, if `2 ≤ n` and `2 ≤ r < rStar n`. The action is any homomorphism into the group of all
isometries of the complex space `L ^ r` of a sigma-finite measure space onto itself; it need not be
complex linear. -/
theorem exists_fixed_point_quaternion_complex (hn : 2 ≤ n) (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set (hypGroup ℍ[ℝ] n), IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (hr : 2 ≤ r)
    (hrn : r < Lr.rStar n)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  letI : MeasurableSpace (hypGroup ℍ[ℝ] n) := borel _
  haveI : BorelSpace (hypGroup ℍ[ℝ] n) := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (hypGroup ℍ[ℝ] n), μ.IsHaarMeasure :=
    ⟨Measure.haar, inferInstance⟩
  haveI := countable_of_discrete hd
  exact exists_fixed_point_of_range_complex
    (fun q _ h1 h2 => Lr.hasFixedLp_quaternion hn hd hco ℝ h1 h2)
    (Kazhdan.hasKazhdanPropertyT_lattice hn μ (Lr.isLattice_of_cocompact μ hd hco)) hr hrn ρ

/-- **Every isometric action of a cocompact lattice in `Sp(n,1)` on the real space `L ^ r` of a
sigma-finite measure space has bounded orbits**, if `2 ≤ n`, `1 ≤ r < rStar n` and `r ≠ 2`. The
bound is for the orbit of `0`; an orbit of `f` stays within `‖f‖` of it. -/
theorem exists_bound_quaternion (hn : 2 ≤ n) (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set (hypGroup ℍ[ℝ] n), IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (hr : 1 ≤ r)
    (h2 : r ≠ 2) (hrn : r < Lr.rStar n)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  haveI := countable_of_discrete hd
  exact exists_bound_of_range (fun q _ h1 h2 => Lr.hasFixedLp_quaternion hn hd hco ℝ h1 h2)
    (two_lt_rStar hn) hr h2 hrn ρ

/-- **Every isometric action of a cocompact lattice in `Sp(n,1)` on the complex space `L ^ r` of a
sigma-finite measure space has bounded orbits**, if `2 ≤ n`, `1 ≤ r < rStar n` and `r ≠ 2`. The
bound is for the orbit of `0`; an orbit of `f` stays within `‖f‖` of it. -/
theorem exists_bound_quaternion_complex (hn : 2 ≤ n) (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set (hypGroup ℍ[ℝ] n), IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (hr : 1 ≤ r)
    (h2 : r ≠ 2) (hrn : r < Lr.rStar n)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  haveI := countable_of_discrete hd
  exact exists_bound_of_range_complex (fun q _ h1 h2 => Lr.hasFixedLp_quaternion hn hd hco ℝ h1 h2)
    (two_lt_rStar hn) hr h2 hrn ρ

end Quaternion

/-! ### The Cayley hyperbolic plane -/

section Cayley

variable {Γ : Subgroup Plane.CayleyIsom} {X : Type} [MeasurableSpace X] {m : Measure X}
  [SigmaFinite m] {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]

/-- **Every isometric action of a cocompact lattice of the Cayley hyperbolic plane on the real space
`L ^ r` of a sigma-finite measure space has a fixed point**, if `2 ≤ r < (26 + 4 √33) / 3`. -/
theorem exists_fixed_point_cayley (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set Plane.CayleyIsom, IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (hr : 2 ≤ r)
    (hrn : r < (26 + 4 * √33) / 3)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure Plane.CayleyIsom, μ.IsHaarMeasure :=
    ⟨Measure.haar, inferInstance⟩
  haveI := countable_of_discrete hd
  exact exists_fixed_point_of_range (fun q _ h1 h2 => Lr.hasFixedLp_cayley hd hco ℝ h1 h2)
    (Kazhdan.hasKazhdanPropertyT_of_isLattice_cayleyIsom μ (Lr.isLattice_of_cocompact μ hd hco))
    hr hrn ρ

/-- **Every isometric action of a cocompact lattice of the Cayley hyperbolic plane on the complex
space `L ^ r` of a sigma-finite measure space has a fixed point**, if `2 ≤ r < (26 + 4 √33) / 3`. -/
theorem exists_fixed_point_cayley_complex (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set Plane.CayleyIsom, IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (hr : 2 ≤ r)
    (hrn : r < (26 + 4 * √33) / 3)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure Plane.CayleyIsom, μ.IsHaarMeasure :=
    ⟨Measure.haar, inferInstance⟩
  haveI := countable_of_discrete hd
  exact exists_fixed_point_of_range_complex (fun q _ h1 h2 => Lr.hasFixedLp_cayley hd hco ℝ h1 h2)
    (Kazhdan.hasKazhdanPropertyT_of_isLattice_cayleyIsom μ (Lr.isLattice_of_cocompact μ hd hco))
    hr hrn ρ

/-- **Every isometric action of a cocompact lattice of the Cayley hyperbolic plane on the real space
`L ^ r` of a sigma-finite measure space has bounded orbits**, if `1 ≤ r < (26 + 4 √33) / 3` and
`r ≠ 2`. The bound is for the orbit of `0`; an orbit of `f` stays within `‖f‖` of it. -/
theorem exists_bound_cayley (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set Plane.CayleyIsom, IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (hr : 1 ≤ r)
    (h2 : r ≠ 2) (hrn : r < (26 + 4 * √33) / 3)
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  haveI := countable_of_discrete hd
  have hR : (2 : ℝ) < (26 + 4 * √33) / 3 := by linarith [Real.sqrt_nonneg (33 : ℝ)]
  exact exists_bound_of_range (fun q _ h1 h2 => Lr.hasFixedLp_cayley hd hco ℝ h1 h2) hR hr h2 hrn ρ

/-- **Every isometric action of a cocompact lattice of the Cayley hyperbolic plane on the complex
space `L ^ r` of a sigma-finite measure space has bounded orbits**, if `1 ≤ r < (26 + 4 √33) / 3`
and `r ≠ 2`. The bound is for the orbit of `0`; an orbit of `f` stays within `‖f‖` of it. -/
theorem exists_bound_cayley_complex (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set Plane.CayleyIsom, IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (hr : 1 ≤ r)
    (h2 : r ≠ 2) (hrn : r < (26 + 4 * √33) / 3)
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  haveI := countable_of_discrete hd
  have hR : (2 : ℝ) < (26 + 4 * √33) / 3 := by linarith [Real.sqrt_nonneg (33 : ℝ)]
  exact exists_bound_of_range_complex (fun q _ h1 h2 => Lr.hasFixedLp_cayley hd hco ℝ h1 h2) hR
    hr h2 hrn ρ

end Cayley

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
