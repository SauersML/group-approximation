/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Peripheral

/-!
# Classes of circles, by the group of the covering

`Γ` is a group of homeomorphisms of the surface, and `c` an element of `surfaceGroup`, for example
the generator of a circle. An element `h` of `fixing Γ basePoint` has lifts to the half-plane, and
each lift has an automorphism `φ` of `surfaceGroup` (`IsLift`). Two lifts of `h` differ by an
element of the group, so their automorphisms differ by a conjugation (`IsLift.unique`).

* `classGroup Γ c`: the elements `h` for which the automorphism of some lift maps the cyclic group
  of `c` onto itself.
* `Classes Γ c`: the cosets of this subgroup. The idea is that they stand for the images of the
  circle of `c`, up to isotopy. This is not proved here, and no proof uses it.
* `smul_eq_of_isotopic_one`: homeomorphisms that are isotopic to the identity, where the point stays
  fixed, fix every class.
* `mem_classGroup_of_fix`: a homeomorphism that is the identity on the image of a connected set with
  the points `z` and `c • z` fixes the class of `c`.
-/

@[expose] public section

set_option autoImplicit false

open Topology

noncomputable section

namespace LochNessFiniteQuotients.HalfPlane

open PingPong

/-! ### Lifts and their automorphisms -/

/-- `k` is a lift of `h` to the half-plane, and `φ` is its automorphism of the group. -/
structure IsLift (h : Surface ≃ₜ Surface) (k : Plane ≃ₜ Plane) (φ : MulAut surfaceGroup) :
    Prop where
  lifts : ∀ z, (puncturedCover (k z)).1 = h (puncturedCover z).1
  map_smul : ∀ (g : surfaceGroup) z, k (g • z) = φ g • k z

namespace IsLift

variable {h h' : Surface ≃ₜ Surface} {k k' : Plane ≃ₜ Plane} {φ φ' : MulAut surfaceGroup}

theorem one : IsLift 1 1 1 := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem mul (H : IsLift h k φ) (H' : IsLift h' k' φ') : IsLift (h * h') (k * k') (φ * φ') :=
  ⟨fun z => (H.lifts (k' z)).trans (congrArg h (H'.lifts z)), fun g z =>
    (congrArg k (H'.map_smul g z)).trans (H.map_smul (φ' g) (k' z))⟩

theorem inv (H : IsLift h k φ) : IsLift h⁻¹ k⁻¹ φ⁻¹ := by
  refine ⟨fun z => ?_, fun g z => ?_⟩
  · apply h.injective
    change h (puncturedCover (k.symm z)).1 = h (h.symm (puncturedCover z).1)
    rw [← H.lifts, k.apply_symm_apply, h.apply_symm_apply]
  · apply k.injective
    change k (k.symm (g • z)) = k (MulEquiv.symm φ g • k.symm z)
    rw [H.map_smul (MulEquiv.symm φ g) (k.symm z), MulEquiv.apply_symm_apply, k.apply_symm_apply,
      k.apply_symm_apply]

/-- An element of the group times a lift is again a lift, and its automorphism changes by a
conjugation. -/
theorem conj (H : IsLift h k φ) (g : surfaceGroup) : IsLift h (g.1 * k) (MulAut.conj g * φ) := by
  refine ⟨fun z => (congrArg Subtype.val (puncturedCover_smul g (k z))).trans (H.lifts z),
    fun x z => ?_⟩
  change g • k (x • z) = (g * φ x * g⁻¹) • g • k z
  rw [H.map_smul, mul_smul, mul_smul, inv_smul_smul]

/-- The automorphisms of two lifts differ by a conjugation. -/
theorem unique (H : IsLift h k φ) (H' : IsLift h k' φ') : ∃ g : surfaceGroup,
    φ' = MulAut.conj g * φ := by
  obtain ⟨g, hg⟩ := exists_smul_eq isQuotientCoveringMap_punctured k.continuous k'.continuous
    fun z => Subtype.ext ((H'.lifts z).trans (H.lifts z).symm)
  refine ⟨g, MulEquiv.ext fun x => ?_⟩
  have h1 := H'.map_smul x outerPoint
  rw [hg, hg, H.map_smul, ← mul_smul, ← mul_smul] at h1
  have h2 : g * φ x = φ' x * g := IsCancelSMul.right_cancel _ _ (k outerPoint) h1
  change φ' x = g * φ x * g⁻¹
  exact eq_mul_inv_of_mul_eq h2.symm

end IsLift

/-- A homeomorphism that fixes the point has a lift whose automorphism maps `loop` to `loop` or to
`loop⁻¹`. -/
theorem exists_isLift {h : Surface ≃ₜ Surface} (hp : h basePoint = basePoint) :
    ∃ k φ, IsLift h k φ ∧ (φ loop = loop ∨ φ loop = loop⁻¹) := by
  obtain ⟨k, φ, h1, h2, h3⟩ := exists_lift_loop h hp
  exact ⟨k, φ, ⟨h1, h2⟩, h3⟩

theorem exists_isLift_of_isotopic {h : Surface ≃ₜ Surface}
    (hh : h ∈ isotopic ({basePoint} : Set Surface)) :
    ∃ k, IsLift h k 1 := by
  obtain ⟨k, -, h1, h2⟩ := exists_lift_commute_punctured (Set.mem_singleton basePoint) hh
  exact ⟨k, h1, h2⟩

/-! ### The classes -/

theorem zpowers_apply (φ : MulAut surfaceGroup) {a b : surfaceGroup}
    (h : Subgroup.zpowers a = Subgroup.zpowers b) :
    Subgroup.zpowers (φ a) = Subgroup.zpowers (φ b) := by
  have h1 := MonoidHom.map_zpowers (MulEquiv.toMonoidHom φ) a
  rw [h] at h1
  exact h1.symm.trans (MonoidHom.map_zpowers (MulEquiv.toMonoidHom φ) b)

/-- The action of a group on the cosets of a subgroup. -/
abbrev cosetAction {G : Type*} [Group G] (H : Subgroup G) : MulAction G (G ⧸ H) := inferInstance

variable (Γ : Subgroup (Surface ≃ₜ Surface)) (c : surfaceGroup)

/-- The elements for which the automorphism of some lift maps the cyclic group of `c` onto itself.
-/
def classGroup : Subgroup (fixing Γ basePoint) where
  carrier := {h | ∃ k φ, IsLift (toHomeo h) k φ ∧ Subgroup.zpowers (φ c) = Subgroup.zpowers c}
  one_mem' := ⟨1, 1, IsLift.one, rfl⟩
  mul_mem' := by
    rintro h h' ⟨k, φ, H, e⟩ ⟨k', φ', H', e'⟩
    exact ⟨k * k', φ * φ', H.mul H', (zpowers_apply φ e').trans e⟩
  inv_mem' := by
    rintro h ⟨k, φ, H, e⟩
    refine ⟨k⁻¹, φ⁻¹, H.inv, (zpowers_apply φ⁻¹ e.symm).trans ?_⟩
    rw [MulAut.inv_apply_self]

/-- The cosets of `classGroup Γ c`, in place of the classes of the images of the circle of `c`. -/
abbrev Classes : Type := fixing Γ basePoint ⧸ classGroup Γ c

/-- The action on the classes, stated here because the general search for it takes too long. -/
instance classesAction : MulAction (fixing Γ basePoint) (Classes Γ c) :=
  cosetAction (classGroup Γ c)

instance classesSMul : SMul (fixing Γ basePoint) (Classes Γ c) :=
  (classesAction Γ c).toSemigroupAction.toSMul

/-- The class of `c` itself. -/
def baseClass : Classes Γ c := QuotientGroup.mk 1

variable {Γ c}

theorem smul_baseClass (h : fixing Γ basePoint) : h • baseClass Γ c = QuotientGroup.mk h := by
  change (QuotientGroup.mk (h * 1) : Classes Γ c) = QuotientGroup.mk h
  rw [mul_one]

theorem smul_baseClass_eq_iff (g h : fixing Γ basePoint) :
    g • baseClass Γ c = h • baseClass Γ c ↔ g⁻¹ * h ∈ classGroup Γ c := by
  rw [smul_baseClass, smul_baseClass]
  exact QuotientGroup.eq

theorem smul_baseClass_eq_base_iff (h : fixing Γ basePoint) :
    h • baseClass Γ c = baseClass Γ c ↔ h ∈ classGroup Γ c := by
  have h1 := smul_baseClass_eq_iff (c := c) 1 h
  rw [one_smul, inv_one, one_mul] at h1
  exact ⟨fun h2 => h1.1 h2.symm, fun h2 => (h1.2 h2).symm⟩

/-- For an element of `classGroup` every lift maps the cyclic group of `c` to a conjugate. -/
theorem exists_zpowers_eq {h : fixing Γ basePoint} (hh : h ∈ classGroup Γ c) {k : Plane ≃ₜ Plane}
    {φ : MulAut surfaceGroup} (H : IsLift (toHomeo h) k φ) :
    ∃ g : surfaceGroup, Subgroup.zpowers (g * φ c * g⁻¹) = Subgroup.zpowers c := by
  obtain ⟨k', φ', H', e⟩ := hh
  obtain ⟨g, hg⟩ := H.unique H'
  rw [hg] at e
  exact ⟨g, e⟩

/-- If a lift maps the cyclic group of `c` to a conjugate, the element is in `classGroup`. -/
theorem mem_classGroup_of_zpowers {h : fixing Γ basePoint} {k : Plane ≃ₜ Plane}
    {φ : MulAut surfaceGroup}
    (H : IsLift (toHomeo h) k φ) {g : surfaceGroup}
    (e : Subgroup.zpowers (g * φ c * g⁻¹) = Subgroup.zpowers c) : h ∈ classGroup Γ c :=
  ⟨g.1 * k, MulAut.conj g * φ, H.conj g, e⟩

/-- A homeomorphism that is isotopic to the identity, where the point stays fixed, fixes every
class. -/
theorem smul_eq_of_isotopic_one {h : fixing Γ basePoint}
    (hh : toHomeo h ∈ isotopic ({basePoint} : Set Surface)) (w : Classes Γ c) : h • w = w := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨k, φ, H, -⟩ := exists_isLift (toHomeo_fix g)
  obtain ⟨k', H'⟩ := exists_isLift_of_isotopic hh
  have h1 : g⁻¹ * (h * g) ∈ classGroup Γ c := by
    refine ⟨k⁻¹ * (k' * k), φ⁻¹ * (1 * φ), H.inv.mul (H'.mul H), ?_⟩
    rw [one_mul, inv_mul_cancel, MulAut.one_apply]
  exact (QuotientGroup.eq.2 h1).symm

/-- A homeomorphism that is the identity on the image of a connected set with the points `z` and
`c • z` fixes the class of `c`. -/
theorem mem_classGroup_of_fix {h : fixing Γ basePoint} {L : Set Plane} {z₀ : Plane}
    (hL : IsPreconnected L) (h0 : z₀ ∈ L) (h1 : c • z₀ ∈ L)
    (hf : ∀ z ∈ L, toHomeo h (puncturedCover z).1 = (puncturedCover z).1) : h ∈ classGroup Γ c := by
  obtain ⟨k, hk, hk0⟩ := exists_lift isQuotientCoveringMap_punctured
    (punctured (toHomeo h) (toHomeo_fix h)) z₀ z₀ (Subtype.ext (hf z₀ h0).symm)
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_lifts isQuotientCoveringMap_punctured hk
  have h2 : Set.EqOn k id L := isQuotientCoveringMap_punctured.isCoveringMap.eqOn_of_comp_eqOn hL
    k.continuous.continuousOn continuous_id.continuousOn
    (fun z hz => (hk z).trans (Subtype.ext (hf z hz))) h0 hk0
  have h3 : φ c • z₀ = c • z₀ := by
    have h4 := hφ c z₀
    rw [hk0] at h4
    exact h4.symm.trans (h2 h1)
  have h5 : φ c = c := IsCancelSMul.right_cancel _ _ z₀ h3
  exact ⟨k, φ, ⟨fun z => congrArg Subtype.val (hk z), hφ⟩, congrArg Subgroup.zpowers h5⟩

/-- Two elements that agree on the image of such a connected set move the class of `c` to the same
class. -/
theorem smul_baseClass_congr {g h : fixing Γ basePoint} {L : Set Plane} {z₀ : Plane}
    (hL : IsPreconnected L) (h0 : z₀ ∈ L) (h1 : c • z₀ ∈ L)
    (hf : ∀ z ∈ L, toHomeo g (puncturedCover z).1 = toHomeo h (puncturedCover z).1) :
    g • baseClass Γ c = h • baseClass Γ c := by
  refine (smul_baseClass_eq_iff g h).2 (mem_classGroup_of_fix hL h0 h1 fun z hz => ?_)
  change (toHomeo g).symm (toHomeo h (puncturedCover z).1) = (puncturedCover z).1
  rw [← hf z hz, Homeomorph.symm_apply_apply]

end LochNessFiniteQuotients.HalfPlane

end
