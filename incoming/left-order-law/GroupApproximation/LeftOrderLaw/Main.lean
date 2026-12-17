import GroupApproximation.FiniteShadows.Shadow
import GroupApproximation.LeftOrderLaw.Defs
import GroupApproximation.LeftOrderLaw.TopOrder
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Order.UpperLower.Principal

/-!
# A left-orderable group that satisfies a law is locally indicable

The theorem is `exists_surjective_int_of_law`.  Its statement is explained in `Defs.lean`.

A left-ordered group `K` acts on the set of its lower sets by translation.  This is a complete
chain, and the action preserves its order.  A lower set that is fixed by all of `K` is empty or
everything.  If `K` satisfies a law, then any two elements satisfy a nontrivial relation of bounded
length: a free group of finite rank lies in the free group of rank two.  So the theorem on actions
on complete chains applies to every finitely generated subgroup.

The proof uses the law only in this form (`HasShortRelations`): there is a number `n` such that any
two elements satisfy some nontrivial relation of length at most `n`.  This is not a weaker
condition.  There are only finitely many words of that length, and the normal closures of finitely
many nontrivial elements of a free group of rank two have a nontrivial element in common, which is a
law.
-/

namespace GroupApproximation
namespace LeftOrderLaw

open TwoTapes.Orders

/-! ## From a law to short relations -/

theorem SatisfiesLaw.hasShortRelations {G : Type*} [Group G] (h : SatisfiesLaw G) :
    HasShortRelations G := by
  obtain ⟨n, w, hw, hG⟩ := h
  obtain ⟨j, hj⟩ := FiniteShadows.exists_free_embedding n
  have hne : j w ≠ 1 := fun h1 ↦ hw (hj (h1.trans (map_one j).symm))
  refine ⟨(j w).toWord.length, fun y ↦ ⟨j w, hne, le_rfl, ?_⟩⟩
  have h1 : (FreeGroup.lift y).comp j =
      FreeGroup.lift fun i ↦ FreeGroup.lift y (j (FreeGroup.of i)) :=
    FreeGroup.ext_hom _ _ fun i ↦ by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  exact (DFunLike.congr_fun h1 w).trans (hG _)

theorem SatisfiesLaw.subgroup {G : Type*} [Group G] (h : SatisfiesLaw G) (H : Subgroup G) :
    SatisfiesLaw H := by
  obtain ⟨n, w, hw, hG⟩ := h
  refine ⟨n, w, hw, fun f ↦ Subtype.val_injective ?_⟩
  have h1 : H.subtype.comp (FreeGroup.lift f) = FreeGroup.lift fun i ↦ (f i : G) :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
  exact (DFunLike.congr_fun h1 w).trans (hG _)

/-! ## The action on lower sets -/

section Cuts

variable {K : Type*} [Group K] [LinearOrder K]

/-- A left-ordered group acts on its lower sets by translation. -/
abbrev cutAction (hK : ∀ a b c : K, b ≤ c → a * b ≤ a * c) : MulAction K (LowerSet K) where
  smul g S := ⟨{x | g⁻¹ * x ∈ S}, fun a b hba ha ↦ by
    have h1 : g⁻¹ * a ∈ S := ha
    exact S.lower (hK g⁻¹ b a hba) h1⟩
  one_smul S := SetLike.ext fun x ↦ by
    change (1 : K)⁻¹ * x ∈ S ↔ x ∈ S
    rw [inv_one, one_mul]
  mul_smul g h S := SetLike.ext fun x ↦ by
    change (g * h)⁻¹ * x ∈ S ↔ h⁻¹ * (g⁻¹ * x) ∈ S
    rw [mul_inv_rev, mul_assoc]

/-- **Left-ordered groups with short relations.** -/
theorem exists_surjective_int_of_leftOrder [Group.FG K] [Nontrivial K]
    (hK : ∀ a b c : K, b ≤ c → a * b ≤ a * c) (hrel : HasShortRelations K) :
    ∃ φ : K →* Multiplicative ℤ, Function.Surjective φ := by
  letI : MulAction K (LowerSet K) := cutAction hK
  have hmem : ∀ (g x : K) (S : LowerSet K), x ∈ g • S ↔ g⁻¹ * x ∈ S := fun _ _ _ ↦ Iff.rfl
  have hsub : ∀ {S S' : LowerSet K}, S ≤ S' → ∀ {x : K}, x ∈ S → x ∈ S' := fun h _ hx ↦
    LowerSet.coe_subset_coe.mpr h hx
  have hm : Monotonic K (LowerSet K) := fun g S S' h ↦
    LowerSet.coe_subset_coe.mp fun x hx ↦ hsub h ((hmem g x S).mp hx)
  have hT : LowerSet.Iic (1 : K) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h ↦ ?_
    have h1 : ∀ x : K, x ≤ 1 := by
      intro x
      have h2 : x ∈ LowerSet.Iic (1 : K) := by
        rw [h]
        exact Set.mem_univ x
      exact LowerSet.mem_Iic_iff.mp h2
    obtain ⟨x, hx⟩ := exists_ne (1 : K)
    have h2 := hK x _ _ (h1 x⁻¹)
    rw [mul_inv_cancel, mul_one] at h2
    exact hx (le_antisymm (h1 x) h2)
  refine exists_surjective_int_of_action hm hrel hT fun z h1 h2 h3 ↦ h2.ne ?_
  refine top_le_iff.mp (LowerSet.coe_subset_coe.mp fun x _ ↦ ?_)
  have h4 : (1 : K) ∈ z := hsub h1 (LowerSet.mem_Iic_iff.mpr le_rfl)
  have h5 : x ∈ x • z := (hmem x x z).mpr (by rwa [inv_mul_cancel])
  rw [h3 x (Subgroup.mem_top x)] at h5
  exact h5

end Cuts

/-! ## The theorem -/

/-- **A left-orderable group that satisfies a law is locally indicable:** every finitely generated
subgroup other than the trivial one maps onto the integers. -/
theorem exists_surjective_int_of_law {G : Type*} [Group G] (hG : LeftOrderable G)
    (hw : SatisfiesLaw G) (H : Subgroup G) (hH : H.FG) (hne : H ≠ ⊥) :
    ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ := by
  haveI : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  haveI : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hne
  obtain ⟨o, ho⟩ := hG.of_injective (f := H.subtype) Subtype.val_injective
  exact @exists_surjective_int_of_leftOrder H _ o _ _ ho (hw.subgroup H).hasShortRelations

/-- The same theorem with the definition of local indicability in `TwoTapes/Orders`. -/
theorem locallyIndicable_of_law {G : Type*} [Group G] (hG : LeftOrderable G)
    (hw : SatisfiesLaw G) : LocallyIndicable G := by
  intro H hH hne
  obtain ⟨φ, hφ⟩ := exists_surjective_int_of_law hG hw H hH hne
  refine ⟨φ, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := hφ (Multiplicative.ofAdd 1)
  rw [h, MonoidHom.one_apply] at hx
  exact one_ne_zero (ofAdd_eq_one.mp hx.symm)

end LeftOrderLaw
end GroupApproximation
