import GroupApproximation.TwoTapes.Perfect.Criterion

/-!
# The criterion for a subgroup

The hypotheses of the criterion speak only of the group `A` of the programs, the swap, the carriers and the switch.  So they hold in
each subgroup that contains these elements (`FreeCopies.restrict`), for instance in the subgroup that they generate.
-/

namespace GroupApproximation.TwoTapes.Perfect.FreeCopies

variable {G : Type} [Group G] (H : FreeCopies G)

/-- The central element is a commutator of the other elements. -/
theorem central_mem {K : Subgroup G} (hA : H.A ≤ K) (hσ : H.swap ∈ K) (hx : H.switch ∈ K) : H.central ∈ K := by
  have hz : H.swap⁻¹ * (H.check : G) * H.swap ∈ K := K.mul_mem (K.mul_mem (K.inv_mem hσ) (hA H.check.2)) hσ
  have h1 : H.central = H.swap⁻¹ * (H.check : G) * H.swap * H.switch * (H.switch * (H.swap⁻¹ * (H.check : G) * H.swap))⁻¹ := by
    rw [H.check_switch, mul_assoc H.central, mul_inv_cancel_right]
  rw [h1]
  exact K.mul_mem (K.mul_mem hz hx) (K.inv_mem (K.mul_mem hx hz))

noncomputable section

/-- **The same data in a subgroup** that contains `A`, the swap, the carriers and the switch. -/
def restrict (K : Subgroup G) (hA : H.A ≤ K) (hσ : H.swap ∈ K) (hp : ∀ k, H.carry k ∈ K) (hx : H.switch ∈ K) : FreeCopies K :=
  let e : H.A.subgroupOf K ≃* H.A := Subgroup.subgroupOfEquivOfLe hA
  { A := H.A.subgroupOf K
    finGen := by
      haveI : Group.FG H.A := (Group.fg_iff_subgroup_fg _).2 H.finGen
      exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)
    P := H.P
    incl := H.incl.comp e.toMonoidHom
    incl_mem := fun a => H.incl_mem (e a)
    Room := H.Room
    copy := fun k => e.symm.toMonoidHom.comp (H.copy k)
    everywhere := e.symm.toMonoidHom.comp H.everywhere
    swap := ⟨H.swap, hσ⟩
    carry := fun k => ⟨H.carry k, hp k⟩
    switch := ⟨H.switch, hx⟩
    check := e.symm H.check
    central := ⟨H.central, H.central_mem hA hσ hx⟩
    central_comm := fun g => Subtype.ext (H.central_comm g).eq
    swap_sq_comm := fun a => Subtype.ext (H.swap_sq_comm (e a)).eq
    outside_comm := fun a b => Subtype.ext (H.outside_comm (e a) (e b)).eq
    switch_comm := fun a => Subtype.ext (H.switch_comm (e a)).eq
    check_switch := Subtype.ext H.check_switch
    carry_copy := fun k a => Subtype.ext (H.carry_copy k (e a))
    carry_comm := fun j k h a => Subtype.ext (H.carry_comm j k h (e a)).eq
    copy_comm := fun j k h b b' => Subtype.ext (H.copy_comm j k h b b').eq
    everywhere_comm := fun b k b' => Subtype.ext (H.everywhere_comm b k b').eq }

end

/-- **The criterion for a subgroup.** -/
theorem not_isHyperlinear_subgroup (K : Subgroup G) (hA : H.A ≤ K) (hσ : H.swap ∈ K) (hp : ∀ k, H.carry k ∈ K)
    (hx : H.switch ∈ K) (hc : H.central ≠ 1) : ¬ IsHyperlinear K :=
  (H.restrict K hA hσ hp hx).not_isHyperlinear fun h => hc (congrArg Subtype.val h)

end GroupApproximation.TwoTapes.Perfect.FreeCopies
