/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaConfig

/-!
# The clusters of one foot on the whole plane

The sum `fval` of the clusters with the foot `F` does not depend on the horizontal region `B` of the
cylinder, as long as `F ⊆ B` (`fval_eq_plane`); so it is a quantity of the whole plane
(`fvalPlane`), and it does not change when the foot and the spins are moved together
(`fvalPlane_translate`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset LinkedSets
open Contours (Site Bond bd ind bdry mem_bdry near contours mem_contours)
open ColdIsing.GroupGas
open ColdIsing.Compare
open ColdIsing.Frame (cylinder)
open TrueLaw

variable {k d : ℕ}

theorem mem_cylinder_iff {Q : Finset (Site k)} {p q : ℕ} {x : Site (k + 1)} :
    x ∈ cylinder Q p q ↔ (-(p : ℤ) ≤ x 0 ∧ x 0 < q) ∧ (Fin.tail x : Site k) ∈ Q := by
  unfold cylinder
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_product, mem_Ico] at hy
    rwa [Fin.cons_zero, Fin.tail_cons]
  · rintro ⟨h0, hQ⟩
    exact ⟨(x 0, Fin.tail x), mem_product.2 ⟨mem_Ico.2 h0, hQ⟩, Fin.cons_self_tail x⟩

/-! ## Moving clusters -/

/-- The cluster `K`, moved by the vector `w`. -/
def shiftC (w : Site d) (K : Finset (Finset (Bond d))) : Finset (Finset (Bond d)) :=
  K.image fun Γ ↦ Γ.image (Compare.translate w)

theorem image_translate_neg (w : Site d) (Γ : Finset (Bond d)) :
    (Γ.image (Compare.translate w)).image (Compare.translate (-w)) = Γ := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := Γ)]
  exact image_congr fun b _ ↦ translate_neg w b

theorem shiftC_neg (w : Site d) (K : Finset (Finset (Bond d))) : shiftC (-w) (shiftC w K) = K := by
  unfold shiftC
  rw [image_image]
  conv_rhs => rw [← image_id (s := K)]
  exact image_congr fun Γ _ ↦ image_translate_neg w Γ

theorem shiftC_neg' (w : Site d) (K : Finset (Finset (Bond d))) : shiftC w (shiftC (-w) K) = K := by
  have h := shiftC_neg (-w) K
  rwa [neg_neg] at h

theorem linked_translate (w : Site d) {A : Finset (Bond d)} (h : Linked near A) :
    Linked near (A.image (Compare.translate w)) := by
  intro B hB hne hne'
  have m : ∀ x ∈ B, ∃ a ∈ A, Compare.translate w a = x := fun x hx ↦ mem_image.1 (hB hx)
  have h₁ : (A.filter fun a ↦ Compare.translate w a ∈ B).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a, ha, e⟩ := m x hx
    exact ⟨a, mem_filter.2 ⟨ha, e.symm ▸ hx⟩⟩
  have h₂ : (A \ A.filter fun a ↦ Compare.translate w a ∈ B).Nonempty := by
    obtain ⟨x, hx⟩ := hne'
    obtain ⟨hxA, hxB⟩ := mem_sdiff.1 hx
    obtain ⟨a, ha, e⟩ := mem_image.1 hxA
    exact ⟨a, mem_sdiff.2 ⟨ha, fun c ↦ hxB (e ▸ (mem_filter.1 c).2)⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h _ (filter_subset _ _) h₁ h₂
  obtain ⟨haA, haB⟩ := mem_sdiff.1 ha
  refine ⟨Compare.translate w a, mem_sdiff.2 ⟨mem_image_of_mem _ haA, fun c ↦
    haB (mem_filter.2 ⟨haA, c⟩)⟩, Compare.translate w b, (mem_filter.1 hb).2, translate_near w hab⟩

theorem contours_translate (w : Site d) {Λ : Finset (Site d)} {Γ : Finset (Bond d)}
    (h : Γ ∈ contours Λ) : Γ.image (Compare.translate w) ∈ contours (Λ.image fun x ↦ x + w) := by
  obtain ⟨⟨V, hV, e⟩, hne, hl⟩ := mem_contours.1 h
  refine mem_contours.2 ⟨⟨V.image fun x ↦ x + w, image_subset_image hV, ?_⟩,
    hne.image _, linked_translate w hl⟩
  rw [bdry_translate, e]

theorem shiftC_subset_contours (w : Site d) {Λ : Finset (Site d)}
    {K : Finset (Finset (Bond d))} (h : K ⊆ contours Λ) :
    shiftC w K ⊆ contours (Λ.image fun x ↦ x + w) := by
  intro Γ hΓ
  obtain ⟨Γ₀, h₀, rfl⟩ := mem_image.1 hΓ
  exact contours_translate w (h h₀)

theorem image_add_neg (w : Site d) (Λ : Finset (Site d)) :
    (Λ.image fun x ↦ x + w).image (fun x ↦ x + -w) = Λ := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := Λ)]
  exact image_congr fun x _ ↦ add_neg_cancel_right x w

theorem size_shiftC (w : Site d) (K : Finset (Finset (Bond d))) : size (shiftC w K) = size K := by
  unfold size shiftC
  rw [sum_image fun _ _ _ _ e ↦ image_injective (translate_injective w) e]
  exact sum_congr rfl fun Γ _ ↦ card_image_of_injective _ (translate_injective w)

theorem bd_translate (w : Site d) (τ : Site d → ZMod 2) (b : Bond d) :
    bd (fun x ↦ τ (x - w)) (Compare.translate w b) = bd τ b := by
  have e : b.1 + w + (Pi.single b.2 1 : Site d) - w = b.1 + (Pi.single b.2 1 : Site d) := by
    abel
  change τ (b.1 + w - w) + τ (b.1 + w + (Pi.single b.2 1 : Site d) - w) =
    τ b.1 + τ (b.1 + (Pi.single b.2 1 : Site d))
  rw [e, add_sub_cancel_right]

theorem sees_shiftC (w : Site d) {τ : Site d → ZMod 2} {K : Finset (Finset (Bond d))}
    (h : Sees τ K) : Sees (fun x ↦ τ (x - w)) (shiftC w K) := by
  obtain ⟨Γ, hΓ, a, ha, b, hb, h0⟩ := h
  refine ⟨_, mem_image_of_mem _ hΓ, _, mem_image_of_mem _ ha, Compare.translate w b,
    translate_near w hb, ?_⟩
  rwa [bd_translate]

theorem sees_shiftC_iff (w : Site d) (τ : Site d → ZMod 2) (K : Finset (Finset (Bond d))) :
    Sees (fun x ↦ τ (x - w)) (shiftC w K) ↔ Sees τ K := by
  refine ⟨fun h ↦ ?_, sees_shiftC w⟩
  have h' := sees_shiftC (-w) h
  rw [shiftC_neg] at h'
  have e : (fun x ↦ τ (x - -w - w)) = τ := by
    funext x
    rw [sub_neg_eq_add, add_sub_cancel_right]
  rwa [e] at h'

/-- **The sums over the small clusters move with the region and the spins.** -/
theorem cutSum_translate {D : ℕ} (w : Site (D + 1)) (β : ℝ) (Λ : Finset (Site (D + 1))) (n : ℕ)
    (τ : Site (D + 1) → ZMod 2) (p : Finset (Finset (Bond (D + 1))) → Prop) :
    cutSum β (contours (Λ.image fun x ↦ x + w)) n (fun x ↦ τ (x - w)) p =
      cutSum β (contours Λ) n τ (fun K ↦ p (shiftC w K)) := by
  unfold cutSum
  symm
  refine sum_bij' (fun K _ ↦ shiftC w K) (fun K _ ↦ shiftC (-w) K) (fun K hK ↦ ?_)
    (fun K hK ↦ ?_) (fun K _ ↦ shiftC_neg w K) (fun K _ ↦ shiftC_neg' w K) (fun K _ ↦ ?_)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_cut.1 hK
    refine mem_cut.2 ⟨mem_powerset.2 (shiftC_subset_contours w (mem_powerset.1 h₁)), ?_,
      (sees_shiftC_iff w τ K).2 h₃, h₄⟩
    rwa [size_shiftC]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_cut.1 hK
    have s := shiftC_subset_contours (-w) (mem_powerset.1 h₁)
    rw [image_add_neg] at s
    refine mem_cut.2 ⟨mem_powerset.2 s, ?_, ?_, ?_⟩
    · rwa [size_shiftC]
    · rw [← sees_shiftC_iff w, shiftC_neg']
      exact h₃
    · rw [shiftC_neg']
      exact h₄
  · exact (cluster_translate β w K).symm

/-! ## The feet -/

theorem foot_shiftC (w : Site (k + 1)) (K : Finset (Finset (Bond (k + 1)))) :
    foot (shiftC w K) = (foot K).image fun x ↦ x + (Fin.tail w : Site k) := by
  have e : (shiftC w K).biUnion id = (K.biUnion id).image (Compare.translate w) := by
    ext b
    simp only [shiftC, mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨Γ', ⟨Γ, hΓ, rfl⟩, h⟩
      obtain ⟨c, hc, rfl⟩ := mem_image.1 h
      exact ⟨c, ⟨Γ, hΓ, hc⟩, rfl⟩
    · rintro ⟨c, ⟨Γ, hΓ, hc⟩, rfl⟩
      exact ⟨_, ⟨Γ, hΓ, rfl⟩, mem_image_of_mem _ hc⟩
  unfold foot
  rw [e, image_image, image_image]
  rfl

theorem cylinder_translate (a : Site k) (B : Finset (Site k)) (p q : ℕ) :
    cylinder (B.image fun x ↦ x + a) p q =
      (cylinder B p q).image fun x ↦ x + (Fin.cons 0 a : Site (k + 1)) := by
  ext y
  rw [mem_cylinder_iff, mem_image (s := cylinder B p q)]
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨b, hb, e⟩ := mem_image.1 h
    refine ⟨y - (Fin.cons 0 a : Site (k + 1)), mem_cylinder_iff.2 ⟨?_, ?_⟩, sub_add_cancel _ _⟩
    · rwa [Pi.sub_apply, Fin.cons_zero, sub_zero]
    · have e' : (Fin.tail (y - (Fin.cons 0 a : Site (k + 1))) : Site k) = b := by
        funext i
        have := congrFun e i
        simp only [Pi.add_apply, Fin.tail] at this
        simp only [Fin.tail, Pi.sub_apply, Fin.cons_succ]
        omega
      rwa [e']
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h⟩ := mem_cylinder_iff.1 hx
    refine ⟨?_, mem_image.2 ⟨_, h, ?_⟩⟩
    · rwa [Pi.add_apply, Fin.cons_zero, add_zero]
    · funext i
      simp only [Pi.add_apply, Fin.tail, Fin.cons_succ]

/-- **The sum for one foot moves with the foot, the region and the spins.** -/
theorem fval_translate (a : Site k) (β : ℝ) (B : Finset (Site k)) (p q n : ℕ)
    (τ : Site (k + 1) → ZMod 2) (F : Finset (Site k)) :
    fval β (cylinder (B.image fun x ↦ x + a) p q) n
        (fun x ↦ τ (x - (Fin.cons 0 a : Site (k + 1)))) (F.image fun x ↦ x + a) =
      fval β (cylinder B p q) n τ F := by
  unfold fval
  rw [cylinder_translate, cutSum_translate]
  refine congrArg _ (funext fun K ↦ propext ?_)
  rw [foot_shiftC, Fin.tail_cons]
  exact (image_injective (add_left_injective a)).eq_iff

/-- A set of cells lies over the columns of its boundary. -/
theorem subset_cylinder_of_bdry {B F : Finset (Site k)} {p q : ℕ} {V : Finset (Site (k + 1))}
    (hV : V ⊆ cylinder B p q) (hF : ∀ b ∈ bdry V, (Fin.tail b.1 : Site k) ∈ F) :
    V ⊆ cylinder F p q := by
  intro y hy
  obtain ⟨z, hz, hmax⟩ := exists_max_image
    (V.filter fun x ↦ (Fin.tail x : Site k) = Fin.tail y) (fun x ↦ x 0)
    ⟨y, mem_filter.2 ⟨hy, rfl⟩⟩
  obtain ⟨hzV, hzt⟩ := mem_filter.1 hz
  have up : z + (Pi.single 0 1 : Site (k + 1)) ∉ V := by
    intro h
    have t : (Fin.tail (z + (Pi.single 0 1 : Site (k + 1))) : Site k) = Fin.tail y := by
      rw [← hzt]
      funext i
      simp [Fin.tail, Pi.single_apply, Fin.succ_ne_zero]
    have := hmax _ (mem_filter.2 ⟨h, t⟩)
    simp at this
  have mem : ((z, 0) : Bond (k + 1)) ∈ bdry V := by
    refine mem_bdry.2 ?_
    change ind V z + ind V (z + (Pi.single 0 1 : Site (k + 1))) ≠ 0
    rw [Contours.ind_of_mem hzV, Contours.ind_of_notMem up, add_zero]
    exact Contours.one_ne
  have h := hF _ mem
  change (Fin.tail z : Site k) ∈ F at h
  rw [hzt] at h
  exact mem_cylinder_iff.2 ⟨(mem_cylinder_iff.1 (hV hy)).1, h⟩

theorem contours_mono {Λ Λ' : Finset (Site d)} (h : Λ ⊆ Λ') : contours Λ ⊆ contours Λ' := by
  intro Γ hΓ
  obtain ⟨⟨V, hV, e⟩, h'⟩ := mem_contours.1 hΓ
  exact mem_contours.2 ⟨⟨V, hV.trans h, e⟩, h'⟩

/-- The clusters with the foot `F` that touch the spins, on the whole plane. -/
noncomputable def fvalPlane (β : ℝ) (p q n : ℕ) (τ : Site (k + 1) → ZMod 2)
    (F : Finset (Site k)) : ℝ :=
  fval β (cylinder F p q) n τ F

/-- **The region does not matter**, as long as it contains the foot. -/
theorem fval_eq_plane {β : ℝ} {B F : Finset (Site k)} (hF : F ⊆ B) (p q n : ℕ)
    (τ : Site (k + 1) → ZMod 2) :
    fval β (cylinder B p q) n τ F = fvalPlane β p q n τ F := by
  have sub : cylinder F p q ⊆ cylinder B p q := fun x hx ↦
    mem_cylinder_iff.2 ⟨(mem_cylinder_iff.1 hx).1, hF (mem_cylinder_iff.1 hx).2⟩
  unfold fvalPlane fval cutSum
  symm
  refine sum_subset (fun K hK ↦ ?_) fun K hK hK' ↦ absurd ?_ hK'
  · obtain ⟨h₁, h₂⟩ := mem_cut.1 hK
    exact mem_cut.2 ⟨mem_powerset.2 ((mem_powerset.1 h₁).trans (contours_mono sub)), h₂⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_cut.1 hK
    refine mem_cut.2 ⟨mem_powerset.2 fun Γ hΓ ↦ ?_, h₂, h₃, h₄⟩
    obtain ⟨⟨V, hV, e⟩, h'⟩ := mem_contours.1 (mem_powerset.1 h₁ hΓ)
    refine mem_contours.2 ⟨⟨V, subset_cylinder_of_bdry hV fun b hb ↦ ?_, e⟩, h'⟩
    rw [← h₄]
    exact mem_image_of_mem _ (mem_biUnion.2 ⟨Γ, hΓ, e ▸ hb⟩)

/-- **Translation invariance on the whole plane.** -/
theorem fvalPlane_translate (a : Site k) (β : ℝ) (p q n : ℕ) (τ : Site (k + 1) → ZMod 2)
    (F : Finset (Site k)) :
    fvalPlane β p q n (fun x ↦ τ (x - (Fin.cons 0 a : Site (k + 1)))) (F.image fun x ↦ x + a) =
      fvalPlane β p q n τ F := by
  unfold fvalPlane
  exact fval_translate a β F p q n τ F

end ColdIsing.Stepped
