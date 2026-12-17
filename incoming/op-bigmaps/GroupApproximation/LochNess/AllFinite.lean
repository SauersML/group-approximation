import GroupApproximation.LochNess.MainCover
import GroupApproximation.LochNess.SignedCircle

/-!
# Every finite group is a quotient of the mapping class group

The mapping class group of the Loch Ness monster surface, that is the group of its
orientation-preserving homeomorphisms up to isotopy, maps onto every finite group. The homomorphisms
are trivial on the classes of homeomorphisms with compact support.

The circles of the surface give, for every `n ≥ 1`, a system of distances on the images of the
`n`-th circle (`CircleFamily`), and the twists have a sign that the group keeps (`SignedCircle`).
With a sign one can read any element `q` along a twist, and `q⁻¹` on the way back, so no condition
on the finite group is needed.
-/

noncomputable section

namespace GroupApproximation.LochNess

open HalfPlane Interlace

/-- The twists around the images of every circle have a sign, for large distances. -/
theorem exists_sign_of_circle (n : ℕ) (hn : 1 ≤ n) :
    ∃ (r : ℕ) (e : Classes orientationPreserving (circleGen n) →
      Classes orientationPreserving (circleGen n) → Classes orientationPreserving (circleGen n) →
        ℤˣ), (((circleFamily orientationPreserving hn isRep_mat comparison_mat).weakSystem
          isRep_mat).raise r).Sign e := by
  obtain ⟨e, h1, h2, h3⟩ := exists_signs hn
  exact ⟨10, e, ⟨h1, h2, h3⟩⟩

/-- **Every finite group is a quotient of the mapping class group**, by a homomorphism that is
trivial on the classes with compact support. -/
theorem mappingClassGroup_exists_hom_finite (Q : Type*) [Group Q] [Finite Q] :
    ∃ ρ : MappingClassGroup →* Q, Function.Surjective ρ ∧
      ∀ f : orientationPreserving, (f : Surface ≃ₜ Surface) ∈ compactSupport Surface →
        ρ (QuotientGroup.mk f) = 1 := by
  obtain ⟨m, ⟨s⟩⟩ := Finite.exists_equiv_fin Q
  have hs : Subgroup.closure (Set.range s.symm) = ⊤ := by
    rw [s.symm.surjective.range_eq, Subgroup.closure_univ]
  obtain ⟨ρ, h1, h2⟩ := exists_hom_of_signs isRep_mat comparison_mat exists_sign_of_circle
    (fun i => s.symm i) hs
  exact ⟨ρ, h2, h1⟩

/-- **Finite quotients of the mapping class group of the Loch Ness monster surface.** `Surface` is a
connected orientable surface without boundary, with one end and infinite genus. Every finite group
is a quotient of the group of its orientation-preserving homeomorphisms up to isotopy. -/
theorem lochNessMonster_every_finite_quotient :
    IsLochNessMonster Surface ∧ ∀ (Q : Type) [Group Q] [Finite Q],
      ∃ ρ : MappingClassGroup →* Q, Function.Surjective ρ :=
  ⟨isLochNessMonster_surface, fun Q _ _ =>
    let ⟨ρ, h, _⟩ := mappingClassGroup_exists_hom_finite Q
    ⟨ρ, h⟩⟩

end GroupApproximation.LochNess

end
