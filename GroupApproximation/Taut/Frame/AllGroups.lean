import GroupApproximation.Taut.Frame.IsomICC
import GroupApproximation.Taut.Frame.Statement
import GroupApproximation.Taut.Lattice.Proper

/-!
# All groups that are measure equivalent to a lattice

Let `Γ` be a torsion-free cocompact lattice in `Sp(n,1)`, `n ≥ 2`, with Kazhdan's property (T), and let
`G` be the isometry group of the quaternionic hyperbolic space of dimension `n`. Then every countable
group that is measure equivalent to a lattice in `G` has a homomorphism to `G` with finite kernel whose
image is a lattice (`allGroups_of_theoremTwo`), in particular every countable group that is measure
equivalent to `Γ`.

The group `G` itself is taut: each of its couplings with itself has exactly one equivariant map to `G`
(`isTaut_of_theoremTwo`).

Three statements are hypotheses here, because they are proved in other parts: Theorem 2 on the ergodic
couplings of `Γ` with itself, and two theorems of U. Bader, A. Furman and R. Sauer (arXiv:1006.5193)
that this is enough, `Couplings.RigidityStatement` (Theorem 2.1) and `Couplings.WholeGroupStatement`.
`Couplings/Isom.lean` puts in the proofs of these two.
-/

set_option autoImplicit false

open MeasureTheory Metric Set
open scoped Quaternion

namespace GroupApproximation.Taut

universe u

/-- Measure equivalence does not change if the second group is replaced by an isomorphic one. -/
theorem MeasureEquivalent.congr_right {A B B' : Type u} [Group A] [Group B] [Group B'] (e : B ≃* B')
    (h : MeasureEquivalent A B) : MeasureEquivalent A B' := by
  obtain ⟨Ω, mΩ, sb, act, m, hm⟩ := h
  letI act' : MulAction (A × B') Ω :=
    MulAction.compHom Ω ((MonoidHom.id A).prodMap e.symm.toMonoidHom)
  obtain ⟨Y, hY⟩ := hm.left
  obtain ⟨X, hX⟩ := hm.right
  refine ⟨Ω, mΩ, sb, act', m, ⟨fun g => hm.measurable_smul (g.1, e.symm g.2),
    fun g => hm.invariant (g.1, e.symm g.2), hm.ne_zero,
    ⟨Y, hY.measurableSet, hY.measure_ne_top, ?_⟩, ⟨X, hX.measurableSet, hX.measure_ne_top, ?_⟩⟩⟩
  · filter_upwards [hY.existsUnique] with ω hω
    obtain ⟨a, ha, hu⟩ := hω
    refine ⟨a, ?_, fun a' ha' => hu a' ?_⟩
    · change (a, e.symm 1) • ω ∈ Y
      rw [map_one]
      exact ha
    · have h1 : (a', e.symm 1) • ω ∈ Y := ha'
      rwa [map_one] at h1
  · filter_upwards [hX.existsUnique] with ω hω
    obtain ⟨b, hb, hu⟩ := hω
    refine ⟨e b, ?_, fun b' hb' => ?_⟩
    · change ((1 : A), e.symm (e b)) • ω ∈ X
      rw [e.symm_apply_apply]
      exact hb
    · have h1 : e.symm b' = b := hu (e.symm b') hb'
      rw [← h1, e.apply_symm_apply]

/-- A group that acts properly discontinuously on a proper metric space is countable. -/
theorem countable_of_isUniformAction {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (h : IsUniformAction Γ X) : Countable Γ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine countable_univ_iff.1 ((countable_iUnion fun k : ℕ => (h.finite_inter {x₀}
    (closedBall x₀ (k : ℝ)) isCompact_singleton (isCompact_closedBall x₀ _)).countable).mono ?_)
  intro γ _
  obtain ⟨k, hk⟩ := exists_nat_ge (dist (γ • x₀) x₀)
  exact mem_iUnion.2 ⟨k, x₀, rfl, mem_closedBall.2 hk⟩

/-- A subgroup of a group of isometries acts by isometries. -/
theorem isIsometricSMul_subgroup {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (Γ : Subgroup G) : IsIsometricSMul Γ X :=
  ⟨fun g => isometry_smul X (g : G)⟩

section Quaternionic

variable {n : ℕ} {Γ : Subgroup (hypGroup ℍ[ℝ] n)}

/-- **All groups that are measure equivalent to a lattice.** -/
theorem allGroups_of_theoremTwo (h2 : TheoremTwo.{0}) (hR : Couplings.RigidityStatement.{0})
    (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) [μ.IsHaarMeasure]
    (Λ : Type) [Group Λ] [Countable Λ] (Γ' : Subgroup (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n))
    (hΓ' : Couplings.IsLattice μ Γ') (h : MeasureEquivalent Λ Γ') :
    ∃ ρ : Λ →* (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n), Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range := by
  haveI : IsIsometricSMul Γ (Hyp ℍ[ℝ] n) := isIsometricSMul_subgroup Γ
  have ha : IsUniformAction Γ (Hyp ℍ[ℝ] n) := uniformActionOfLattice ℍ[ℝ] n Γ hΓ
  haveI : Countable Γ := countable_of_isUniformAction ha
  haveI : μ.IsMulRightInvariant := isMulRightInvariant_hyp ℍ[ℝ] n μ
  refine hR Γ (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n) Λ μ (IsomGroup.isomHom Γ (Hyp ℍ[ℝ] n))
    (IsomGroup.isomHom_injective ha) (IsomGroup.isLattice_range ha μ) (stronglyICC_isomHom hn ha)
    ?_ Γ' hΓ' h
  intro Ω _ _ _ m hm he
  exact IsomGroup.exists_isTautening (h2 n hn Γ hΓ hT Ω m hm he)

/-- In particular, every countable group that is measure equivalent to `Γ` itself has a homomorphism
to the isometry group with finite kernel whose image is a lattice. -/
theorem allGroups_self_of_theoremTwo (h2 : TheoremTwo.{0}) (hR : Couplings.RigidityStatement.{0})
    (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) [μ.IsHaarMeasure]
    (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n), Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range := by
  haveI : IsIsometricSMul Γ (Hyp ℍ[ℝ] n) := isIsometricSMul_subgroup Γ
  have ha : IsUniformAction Γ (Hyp ℍ[ℝ] n) := uniformActionOfLattice ℍ[ℝ] n Γ hΓ
  exact allGroups_of_theoremTwo h2 hR hn hΓ hT μ Λ _ (IsomGroup.isLattice_range ha μ)
    (h.congr_right (MonoidHom.ofInjective (IsomGroup.isomHom_injective ha)))

/-- **The isometry group is taut**, if it has a torsion-free cocompact lattice `Γ` in `Sp(n,1)` with
property (T): every coupling of it with itself has exactly one equivariant map to it, up to null
sets. -/
theorem isTaut_of_theoremTwo (h2 : TheoremTwo.{0}) (hW : Couplings.WholeGroupStatement.{0})
    (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) [μ.IsHaarMeasure] : Couplings.IsTaut μ := by
  haveI : IsIsometricSMul Γ (Hyp ℍ[ℝ] n) := isIsometricSMul_subgroup Γ
  have ha : IsUniformAction Γ (Hyp ℍ[ℝ] n) := uniformActionOfLattice ℍ[ℝ] n Γ hΓ
  haveI : Countable Γ := countable_of_isUniformAction ha
  haveI : μ.IsMulRightInvariant := isMulRightInvariant_hyp ℍ[ℝ] n μ
  refine hW Γ (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n) μ (IsomGroup.isomHom Γ (Hyp ℍ[ℝ] n))
    (IsomGroup.isomHom_injective ha) (IsomGroup.isLattice_range ha μ) (stronglyICC_isomHom hn ha) ?_
  intro Ω _ _ _ m hm he
  exact IsomGroup.exists_isTautening (h2 n hn Γ hΓ hT Ω m hm he)

end Quaternionic

end GroupApproximation.Taut
