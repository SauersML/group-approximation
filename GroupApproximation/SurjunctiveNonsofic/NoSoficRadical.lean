import GroupApproximation.Sofic.NormalSoficSubgroups
import GroupApproximation.SurjunctiveNonsofic.WreathWitnessEndpoint

/-!
# A finitely generated group without a largest normal sofic subgroup

Pestov's survey *Hyperlinear and sofic groups: a brief guide* (arXiv:0804.3968), Open question 11.1,
due to Pierre de la Harpe, asks: "Can one define the sofic radical or the hyperlinear radical of a
group?"  The model is the amenable radical, "a unique maximal (closed) amenable normal subgroup".
This file answers the question for the sofic radical only: the answer is no.  The survey says that
this "requires proving the following permanence property: if `N₁, N₂ ⊲ G` are two normal sofic
(respectively hyperlinear) subgroups of `G`, then the group `N₁N₂` is sofic (resp., hyperlinear)."

For sofic groups the permanence property fails, even for residually finite `N₁` and `N₂`
(`exists_fg_product_of_normal_residuallyFinite_not_isSofic`,
`not_forall_isSofic_sup_of_normal`).  There is a finitely generated group without a unique maximal
normal sofic subgroup: it has two different maximal ones, and none that contains all others
(`exists_fg_no_largest_normal_sofic`).

The group is the wreath product of `ℤ/2` with `G × G` over the cosets of the diagonal copy of `Γ`,
where `Γ < G` is the pair of Kun and Thom, here `Peripheral` and `Ambient`.  It contains the group
`CosetWreath`, which is not sofic.  This file says nothing about hyperlinear groups.

The answer is short for a reader who knows that `CosetWreath` is not sofic: each factor of `G × G`
acts freely on the cosets, and the diagonal does not.  The depth is in the theorem of Kun and Thom.

`Sofic/SoficRadicalQuestion.lean` answers both halves of the question by a shorter argument that
works for every group that is not hyperlinear.  In the example here the intersection of the two
normal subgroups is abelian.
-/

namespace GroupApproximation.SurjunctiveNonsofic

open NormalSoficSubgroups

/-- **The permanence property fails.**  A finitely generated group that is not sofic can be the
product of two normal residually finite subgroups.  Here their intersection is an elementary abelian
2-group: all its elements have order at most two. -/
theorem exists_fg_product_of_normal_residuallyFinite_not_isSofic :
    ∃ (P : Type) (_ : Group P) (N₁ N₂ : Subgroup P),
      Group.FG P ∧ N₁.Normal ∧ N₂.Normal ∧
      Group.ResiduallyFinite ↥N₁ ∧ Group.ResiduallyFinite ↥N₂ ∧
      (∀ p : P, ∃ a ∈ N₁, ∃ b ∈ N₂, a * b = p) ∧
      (∀ p ∈ N₁ ⊓ N₂, p * p = 1) ∧
      ¬ IsSofic P := by
  haveI : Group.ResiduallyFinite Ambient := ambient_residuallyFinite
  exact ⟨DoubleWreath Peripheral, inferInstance, leftFactor Peripheral, rightFactor Peripheral,
    doubleWreath_fg ambient_fg Peripheral, leftFactor_normal Peripheral,
    rightFactor_normal Peripheral, leftFactor_residuallyFinite Peripheral,
    rightFactor_residuallyFinite Peripheral, exists_mul_eq Peripheral,
    mul_self_of_mem_inf Peripheral, not_isSofic_doubleWreath cosetWreath_not_isSofic⟩

/-- The permanence property in the words of the survey, for sofic groups: it is false. -/
theorem not_forall_isSofic_sup_of_normal :
    ¬ ∀ (G : Type) [Group G] (N₁ N₂ : Subgroup G), N₁.Normal → N₂.Normal →
      IsSofic ↥N₁ → IsSofic ↥N₂ → IsSofic ↥(N₁ ⊔ N₂) := by
  intro h
  haveI : Group.ResiduallyFinite Ambient := ambient_residuallyFinite
  haveI := leftFactor_residuallyFinite Peripheral
  haveI := rightFactor_residuallyFinite Peripheral
  have hsup := h (DoubleWreath Peripheral) (leftFactor Peripheral) (rightFactor Peripheral)
    (leftFactor_normal Peripheral) (rightFactor_normal Peripheral)
    isSofic_of_residuallyFinite isSofic_of_residuallyFinite
  rw [leftFactor_sup_rightFactor] at hsup
  exact not_isSofic_doubleWreath cosetWreath_not_isSofic
    ((isSofic_mulEquiv_iff Subgroup.topEquiv).mp hsup)

/-- **There is no sofic radical.**  A finitely generated group need not have a largest normal sofic
subgroup; this one has at least two maximal normal sofic subgroups. -/
theorem exists_fg_no_largest_normal_sofic :
    ∃ (P : Type) (_ : Group P), Group.FG P ∧
      (¬ ∃ R : Subgroup P, IsGreatest {N : Subgroup P | N.Normal ∧ IsSofic ↥N} R) ∧
      ∃ M₁ M₂ : Subgroup P, M₁ ≠ M₂ ∧
        Maximal (fun N : Subgroup P => N.Normal ∧ IsSofic ↥N) M₁ ∧
        Maximal (fun N : Subgroup P => N.Normal ∧ IsSofic ↥N) M₂ := by
  haveI : Group.ResiduallyFinite Ambient := ambient_residuallyFinite
  haveI := leftFactor_residuallyFinite Peripheral
  haveI := rightFactor_residuallyFinite Peripheral
  exact ⟨DoubleWreath Peripheral, inferInstance, doubleWreath_fg ambient_fg Peripheral,
    no_largest_normal_sofic (leftFactor_normal Peripheral) (rightFactor_normal Peripheral)
      isSofic_of_residuallyFinite isSofic_of_residuallyFinite
      (leftFactor_sup_rightFactor Peripheral)
      (not_isSofic_doubleWreath cosetWreath_not_isSofic)⟩

end GroupApproximation.SurjunctiveNonsofic
