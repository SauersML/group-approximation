import GroupApproximation.CommutingSoficActions.KunThomCosetAction
import GroupApproximation.Sofic.HyperlinearReduction
import GroupApproximation.Sofic.RightZeroExtensionOpposite
import GroupApproximation.Sofic.SoficMonoidHamming
import GroupApproximation.SurjunctiveNonsofic.PeripheralCore

/-!
# A monoid that is not sofic, although its group of units is residually finite

M. Kambites, *A large class of sofic monoids*, arXiv:1401.7248, Section 5, asks:

* Question 5.2.  "Let `M` be a monoid in which the `J`-class of the identity is a sofic group `G`,
  and such that quotients of `G` by orbit stabilisers under the right translation action on `M` are
  all sofic.  Is `M` necessarily sofic?"
* Question 5.3.  "Let `M` be a monoid in which the `J`-class of the identity is a sofic group.  Is
  `M` necessarily sofic?"

The answer to both is no (`not_forall_isSoficMonoid_of_orbitStabiliser`,
`not_forall_isSoficMonoid`).  The example is the disjoint union of the group `G = Ambient` and the
coset space `G ⧸ Γ` for `Γ = Peripheral`, the pair of Kun and Thom, in which the cosets are right
zeros and `G` acts on them by right multiplication (`RightZeroExtension`).

* Its group of units is `G`, which is residually finite, and this is the `J`-class of the identity.
* All pointwise stabilisers of orbits are trivial, because `Γ` contains no nontrivial normal
  subgroup of `G`.
* If the monoid were sofic, then the action of `G` on `G ⧸ Γ` would be sofic, and it is not.

If the `J`-class of the identity is a group under the product of `M`, then its identity element is
`1`, so it consists of units; and all units are in it.  So "the `J`-class of the identity is a sofic
group" says that this class is the set of units and that the group of units is sofic
(`jRel_one_iff_isUnit_of_group`).  The questions are stated below in this form.

The opposite monoid is sofic (`cosetMonoid_op_isSoficMonoid`).  So left and right soficity are
different properties (`exists_fg_isSoficMonoid_op_not_isSoficMonoid`).  T. Ceccherini-Silberstein
and M. Coornaert, *On sofic monoids*, arXiv:1304.4919, Section 7, write about these two: "We don't
know, however, whether or not these two notions also coincide for general monoids."  Their
definition of soficity is `IsHammingSoficMonoid`.  It is equivalent to the one used here, and
`exists_fg_rightSofic_not_leftSofic` states the answer with their definition.

The answers are short for a reader who knows that the action of `G` on `G ⧸ Γ` is not sofic.  The
depth is in that theorem of Kun and Thom.
-/

namespace GroupApproximation.SurjunctiveNonsofic

open RightZeroExtension CommutingSoficActions

/-- The group `Ambient` together with the cosets of `Peripheral` as right zeros. -/
abbrev CosetMonoid : Type :=
  RightZeroExtension Ambient (Ambient ⧸ Peripheral)

theorem cosetMonoid_fg : Monoid.FG CosetMonoid := by
  refine fg_of_transitive ambient_fg (QuotientGroup.mk 1) fun x => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨g, congrArg QuotientGroup.mk (mul_one g)⟩

theorem cosetMonoid_units_residuallyFinite : Group.ResiduallyFinite CosetMonoidˣ := by
  haveI : Group.ResiduallyFinite Ambient := ambient_residuallyFinite
  exact units_residuallyFinite

/-- The pointwise stabilisers of the orbits of the units under right translation are trivial. -/
theorem cosetMonoid_orbitStabiliser_eq_bot (m : CosetMonoid) : orbitStabiliser m = ⊥ := by
  refine orbitStabiliser_eq_bot (fun x g hg => ?_) m
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective x
  refine inv_eq_one.mp (eq_one_of_forall_conj_mem_peripheral fun t => ?_)
  have h1 : (QuotientGroup.mk (g * (t * r⁻¹ * r)) : Ambient ⧸ Peripheral) =
      QuotientGroup.mk (t * r⁻¹ * r) := hg (t * r⁻¹)
  rw [inv_mul_cancel_right] at h1
  have h2 := QuotientGroup.eq.mp h1
  rwa [mul_inv_rev] at h2

/-- **The monoid is not sofic.** -/
theorem cosetMonoid_not_isSoficMonoid : ¬ IsSoficMonoid CosetMonoid := fun h =>
  not_isSoficAction_ambient_quotient_peripheral (isSoficAction_of_isSoficMonoid h)

/-- There is a finitely generated monoid that is not sofic, in which the `J`-class of the identity
is a residually finite group and all pointwise stabilisers of orbits of the units under right
translation are trivial. -/
theorem exists_fg_not_isSoficMonoid :
    ∃ (M : Type) (_ : Monoid M), Monoid.FG M ∧ (∀ m : M, JRel m 1 ↔ IsUnit m) ∧
      Group.ResiduallyFinite Mˣ ∧ (∀ m : M, orbitStabiliser m = ⊥) ∧ ¬ IsSoficMonoid M :=
  ⟨CosetMonoid, inferInstance, cosetMonoid_fg, jRel_one_iff_isUnit,
    cosetMonoid_units_residuallyFinite, cosetMonoid_orbitStabiliser_eq_bot,
    cosetMonoid_not_isSoficMonoid⟩

/-- **Kambites, Question 5.3.**  A monoid in which the `J`-class of the identity is a sofic group
need not be sofic. -/
theorem not_forall_isSoficMonoid :
    ¬ ∀ (M : Type) [Monoid M], (∀ m : M, JRel m 1 ↔ IsUnit m) → IsSofic Mˣ →
      IsSoficMonoid M := by
  intro h
  haveI := cosetMonoid_units_residuallyFinite
  exact cosetMonoid_not_isSoficMonoid
    (h CosetMonoid jRel_one_iff_isUnit isSofic_of_residuallyFinite)

/-- **Kambites, Question 5.2.**  It need not be sofic even if moreover all quotients of this group
by pointwise stabilisers of orbits under right translation are sofic. -/
theorem not_forall_isSoficMonoid_of_orbitStabiliser :
    ¬ ∀ (M : Type) [Monoid M], (∀ m : M, JRel m 1 ↔ IsUnit m) → IsSofic Mˣ →
      (∀ m : M, IsSofic (Mˣ ⧸ orbitStabiliser m)) → IsSoficMonoid M := by
  intro h
  haveI := cosetMonoid_units_residuallyFinite
  have hunits : IsSofic CosetMonoidˣ := isSofic_of_residuallyFinite
  refine cosetMonoid_not_isSoficMonoid (h CosetMonoid jRel_one_iff_isUnit hunits fun m => ?_)
  let e : CosetMonoidˣ ⧸ orbitStabiliser m ≃* CosetMonoidˣ :=
    (QuotientGroup.quotientMulEquivOfEq (cosetMonoid_orbitStabiliser_eq_bot m)).trans
      QuotientGroup.quotientBot
  exact isSofic_of_injective e.toMonoidHom e.injective hunits

/-! ## Left and right soficity -/

/-- The monoid is right sofic. -/
theorem cosetMonoid_op_isSoficMonoid : IsSoficMonoid CosetMonoidᵐᵒᵖ :=
  isSoficMonoid_op ambient_isSofic

/-- **Left and right soficity do not coincide.**  There is a finitely generated monoid that is not
sofic and whose opposite monoid is sofic. -/
theorem exists_fg_isSoficMonoid_op_not_isSoficMonoid :
    ∃ (M : Type) (_ : Monoid M), Monoid.FG M ∧ IsSoficMonoid Mᵐᵒᵖ ∧ ¬ IsSoficMonoid M :=
  ⟨CosetMonoid, inferInstance, cosetMonoid_fg, cosetMonoid_op_isSoficMonoid,
    cosetMonoid_not_isSoficMonoid⟩

/-- The same with the definition of Ceccherini-Silberstein and Coornaert: a right sofic monoid need
not be left sofic. -/
theorem exists_fg_rightSofic_not_leftSofic :
    ∃ (M : Type) (_ : Monoid M), Monoid.FG M ∧ IsHammingSoficMonoid Mᵐᵒᵖ ∧
      ¬ IsHammingSoficMonoid M :=
  ⟨CosetMonoid, inferInstance, cosetMonoid_fg, cosetMonoid_op_isSoficMonoid.isHammingSoficMonoid,
    fun h => cosetMonoid_not_isSoficMonoid h.isSoficMonoid⟩

end GroupApproximation.SurjunctiveNonsofic
