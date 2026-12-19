/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Bridge

/-!
# Proof of the statement in `HyperbolicLatticeCouplings/Challenge.lean`

The definitions are in `HyperbolicLatticeCouplings/Defs.lean`, with the same text as in the
Challenge. The proof is in the namespace `Lib`; the way from there to these definitions is in
`HyperbolicLatticeCouplings/Bridge.lean`. The main steps:

* `Lib.Taut.theoremOne`: let `n` be at least 2 and the real dimension of the hyperbolic space at
  least 4. Then an integrable ergodic coupling with itself of a torsion-free cocompact lattice that
  preserves the orientation, as it always does over `ℂ` and `ℍ`, is given by isometries. A coupling
  gives maps between the boundaries, the barycentre method turns them into maps of the space that
  do not increase volume, and a degree argument shows that no volume is lost.
* `Lib.Taut.Quaternionic.isGivenByIsometries`: for torsion-free cocompact lattices in `Sp(n,1)`
  integrability is not assumed. These lattices have property (T), a theorem of B. Kostant and
  D. Kazhdan, proved here as `Lib.Taut.Kazhdan.hasKazhdanPropertyT_of_isUniformLattice`. With it,
  every ergodic coupling of such a lattice with itself is integrable for a suitable fundamental
  domain.
* `Lib.Taut.Quaternionic.measureEquivalent_lattice`: from one lattice to all groups that are measure
  equivalent to a lattice, after Bader, Furman and Sauer.
* `Lib.Taut.Isometries.exists_fixed_point_quaternion` and its complex form: fixed points in `L ^ r`,
  first for actions that preserve a measure, then for all isometric actions by an idea of
  A. Marrakchi and M. de la Salle.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Matrix Quaternion

namespace HyperbolicLatticeCouplings

universe u

/-- **All groups that are measure equivalent to a lattice.** Let `n ≥ 2`, let `Γ` be any lattice in the
isometry group of the quaternionic hyperbolic space of dimension `n`, and let `Λ` be a countable group
that is measure equivalent to `Γ`. Then `Λ` has a homomorphism to the isometry group with finite kernel
whose image is a lattice. -/
theorem measureEquivalent_quaternionic_lattice {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (isomGroup ℍ n)) [μ.IsHaarMeasure] (Γ : Subgroup (isomGroup ℍ n))
    (hΓ : IsLattice μ Γ) (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* isomGroup ℍ n, Finite ρ.ker ∧ IsLattice μ ρ.range :=
  measureEquivalent_of_taut hn μ hΓ Λ h

/-- **Complex hyperbolic spaces.** Let `n ≥ 2` and let `Γ` be a torsion-free cocompact lattice in
`U(n,1)`. Every integrable ergodic coupling of `Γ` with itself is given by isometries. -/
theorem complex_integrable {n : ℕ} (hn : 2 ≤ n) (Γ : Subgroup (hypGroup ℂ n))
    (hΓ : IsUniformLattice Γ) {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MulAction (Γ × Γ) Ω] (m : Measure Ω) (hm : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m)
    (hi : IsIntegrable Γ Γ m) : IsGivenByIsometries Γ m :=
  integrable_of_taut hn (by rw [Complex.finrank_real_complex]; omega) hΓ
    (fun g => Lib.Taut.orientedAction_complex n g.1) hm he hi

/-- **Actions on `L ^ r`.** Let `n ≥ 2`, let `Γ` be a discrete subgroup of `Sp(n,1)` with compact
quotient, and let `2 ≤ r < rStar n`. Then every action of `Γ` by isometries on the real or on the
complex space `L ^ r` of a sigma-finite measure space has a fixed point. The action is any homomorphism
into the group of all isometries of `L ^ r` onto itself; it need not be linear. -/
theorem fixedPoint_quaternionic_lattice {n : ℕ} (hn : 2 ≤ n) (Γ : Subgroup (hypGroup ℍ n))
    (hd : DiscreteTopology Γ)
    (hco : ∃ C : Set (hypGroup ℍ n), IsCompact C ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ C)
    {X : Type} [MeasurableSpace X] (m : Measure X) [SigmaFinite m] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (hr : 2 ≤ r) (hrn : r < rStar n) :
    (∀ ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m), ∃ f, ∀ γ, ρ γ f = f) ∧
      ∀ ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m), ∃ f, ∀ γ, ρ γ f = f :=
  ⟨fun ρ => Lib.Taut.Isometries.exists_fixed_point_quaternion (Γ := Γ) hn hd hco hr
      (hrn.trans_eq (rStar_eq n)) ρ,
    fun ρ => Lib.Taut.Isometries.exists_fixed_point_quaternion_complex (Γ := Γ) hn hd hco hr
      (hrn.trans_eq (rStar_eq n)) ρ⟩

end HyperbolicLatticeCouplings
