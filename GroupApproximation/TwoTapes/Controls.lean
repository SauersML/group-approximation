import GroupApproximation.TwoTapes.Corollaries

/-!
# Controls

The exclusions would be worthless if the notions held for no group, and `NoImitation` would be
worthless if it held for every group.  The trivial group is sofic, hyperlinear and MF.  A group with a
nontrivial sign character does not satisfy `NoImitation`.
-/

namespace GroupApproximation
namespace TwoTapes

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u v

theorem isSofic_of_subsingleton (G : Type) [Group G] [Subsingleton G] : IsSofic G :=
  isSofic_of_finite G

theorem isHyperlinear_of_subsingleton (G : Type) [Group G] [Subsingleton G] : IsHyperlinear G :=
  isHyperlinear_of_finite G

theorem isCoronaMF_of_subsingleton (G : Type u) [Group G] [Subsingleton G] : IsCoronaMF G :=
  (isSequentialMF_of_subsingleton G).isCoronaMF

/-- One matrix of size one, modulo the zero ideal: a proper ideal. -/
theorem opNull_unit_ne_top :
    (opNull (fun _ : PUnit.{v + 1} ↦ Unit) (⊤ : Filter PUnit.{v + 1})).toIdeal ≠ ⊤ := by
  intro e
  have h1 : (1 : BoundedFamilies fun _ : PUnit.{v + 1} ↦ Unit) ∈
      (opNull (fun _ : PUnit.{v + 1} ↦ Unit) (⊤ : Filter PUnit.{v + 1})).toIdeal := by
    rw [e]; exact Submodule.mem_top
  have h2 := mem_opNull.mp h1
  have h3 : ∀ i, (1 : BoundedFamilies fun _ : PUnit.{v + 1} ↦ Unit).1 i = (1 : Matrix Unit Unit ℂ) :=
    fun _ ↦ rfl
  simp only [h3, CStarRing.norm_one] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- `NoImitation` is a real restriction: it fails for every group with a nontrivial sign character,
for instance for the group of order two. -/
theorem not_noImitation_of_sign {G : Type u} [Group G] (χ : G →* ℤˣ) {g : G} (hg : χ g = -1) :
    ¬ NoImitation.{u, v} G := by
  intro h
  let J := opNull (fun _ : PUnit.{v + 1} ↦ Unit) (⊤ : Filter PUnit.{v + 1})
  have hsq : ∀ w : ℤˣ, (((w : ℤ) : J.Quot)) * ((w : ℤ) : J.Quot) = 1 := fun w ↦ by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  let ρ : G →* unitary J.Quot :=
    { toFun := fun a ↦ ⟨((χ a : ℤ) : J.Quot), by
        rw [Unitary.mem_iff, star_intCast]
        exact ⟨hsq _, hsq _⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp) }
  have h1 : ρ g = 1 := by rw [h _ _ J ρ]; rfl
  have h2 : ((χ g : ℤ) : J.Quot) = 1 := congrArg Subtype.val h1
  rw [hg] at h2
  refine neg_one_ne_one_of_proper J opNull_unit_ne_top ?_
  simpa using h2

end

end TwoTapes
end GroupApproximation
