/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Plane

/-!
# The sum over the small clusters under a reversal of the lattice

A map of the sites which turns each unit vector `e_i` into `-e_{s i}` moves bonds to bonds,
contours to contours and keeps the weights of the clusters.  So `nearSum` is invariant under it.
Used for the mirror symmetry of `Θ` (lemma L5 of `DESIGN-P7.md`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset LinkedSets
open Contours (Site Bond bd ind bdry mem_bdry near contours mem_contours square mem_square
  mem_near Touch touching mem_touching)
open ColdIsing.GroupGas
open ColdIsing.Compare
open TrueLaw

variable {d : ℕ}

/-- A map of the sites which turns `e_i` into `-e_{s i}`. -/
structure Reversal (d : ℕ) where
  r : Site d ≃ Site d
  s : Fin d ≃ Fin d
  step : ∀ y i, r (y + Pi.single i 1) = r y - Pi.single (s i) 1

namespace Reversal

variable (ρ : Reversal d)

theorem step_neg (y : Site d) (i : Fin d) :
    ρ.r (y - Pi.single i 1) = ρ.r y + Pi.single (ρ.s i) 1 := by
  have h := ρ.step (y - Pi.single i 1) i
  rw [sub_add_cancel] at h
  rw [h, sub_add_cancel]

/-- The image of a bond. -/
def bondFun (b : Bond d) : Bond d := (ρ.r b.1 - Pi.single (ρ.s b.2) 1, ρ.s b.2)

theorem bondFun_injective : Function.Injective ρ.bondFun := by
  intro a b h
  have h₂ : a.2 = b.2 := ρ.s.injective (congrArg Prod.snd h)
  have h₁ : ρ.r a.1 - Pi.single (ρ.s a.2) 1 = ρ.r b.1 - Pi.single (ρ.s b.2) 1 :=
    congrArg Prod.fst h
  rw [h₂] at h₁
  exact Prod.ext (ρ.r.injective (sub_left_injective h₁)) h₂

theorem bondFun_surjective : Function.Surjective ρ.bondFun := by
  intro c
  refine ⟨(ρ.r.symm (c.1 + Pi.single c.2 1), ρ.s.symm c.2), ?_⟩
  unfold bondFun
  simp only [Equiv.apply_symm_apply, add_sub_cancel_right]

/-- The map of the bonds. -/
noncomputable def bond : Bond d ≃ Bond d :=
  Equiv.ofBijective ρ.bondFun ⟨ρ.bondFun_injective, ρ.bondFun_surjective⟩

theorem bond_apply (b : Bond d) :
    ρ.bond b = (ρ.r b.1 - Pi.single (ρ.s b.2) 1, ρ.s b.2) := rfl

/-- The inverse map. -/
def symm : Reversal d where
  r := ρ.r.symm
  s := ρ.s.symm
  step y i := by
    apply ρ.r.injective
    rw [Equiv.apply_symm_apply]
    have h := ρ.step_neg (ρ.r.symm y) (ρ.s.symm i)
    rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem symm_bond (b : Bond d) : ρ.symm.bond (ρ.bond b) = b := by
  obtain ⟨y, i⟩ := b
  have e : ρ.r y - Pi.single (ρ.s i) 1 = ρ.r (y + Pi.single i 1) := (ρ.step y i).symm
  rw [bond_apply, bond_apply]
  change (ρ.r.symm (ρ.r y - Pi.single (ρ.s i) 1) - Pi.single (ρ.s.symm (ρ.s i)) 1,
    ρ.s.symm (ρ.s i)) = (y, i)
  rw [e, Equiv.symm_apply_apply, Equiv.symm_apply_apply, add_sub_cancel_right]

theorem square_bond {u : Site d} {i j : Fin d} {b : Bond d} (h : b ∈ square u i j) :
    ρ.bond b ∈ square (ρ.r u - Pi.single (ρ.s i) 1 - Pi.single (ρ.s j) 1) (ρ.s i) (ρ.s j) := by
  rw [Contours.mem_square]
  rcases Contours.mem_square.1 h with e | e | e | e <;> rw [e, bond_apply]
  · refine Or.inr (Or.inr (Or.inr (Prod.ext ?_ rfl)))
    change ρ.r u - Pi.single (ρ.s i) 1 = _
    abel
  · refine Or.inr (Or.inr (Or.inl (Prod.ext ?_ rfl)))
    change ρ.r (u + Pi.single i 1) - Pi.single (ρ.s j) 1 = _
    rw [ρ.step]
  · refine Or.inr (Or.inl (Prod.ext ?_ rfl))
    change ρ.r u - Pi.single (ρ.s j) 1 = _
    abel
  · refine Or.inl (Prod.ext ?_ rfl)
    change ρ.r (u + Pi.single j 1) - Pi.single (ρ.s i) 1 = _
    rw [ρ.step]
    abel

theorem near_bond {a b : Bond d} (h : b ∈ near a) : ρ.bond b ∈ near (ρ.bond a) := by
  obtain ⟨u, i, j, hij, h₁, h₂⟩ := mem_near.1 h
  exact mem_near.2 ⟨_, _, _, ρ.s.injective.ne hij, ρ.square_bond h₁, ρ.square_bond h₂⟩

theorem near_bond_iff {a b : Bond d} : ρ.bond b ∈ near (ρ.bond a) ↔ b ∈ near a := by
  refine ⟨fun h ↦ ?_, ρ.near_bond⟩
  have := ρ.symm.near_bond h
  rwa [ρ.symm_bond, ρ.symm_bond] at this

/-- The image of a contour. -/
noncomputable def contour (Γ : Finset (Bond d)) : Finset (Bond d) := Γ.image ρ.bond

theorem contour_injective : Function.Injective ρ.contour := image_injective ρ.bond.injective

theorem touch (A B : Finset (Bond d)) : Touch (ρ.contour A) (ρ.contour B) ↔ Touch A B := by
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    obtain ⟨a, ha, ea⟩ := mem_image.1 ha'
    obtain ⟨b, hb, eb⟩ := mem_image.1 hb'
    rw [← ea, ← eb, ρ.near_bond_iff] at h
    exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨_, mem_image_of_mem _ ha, _, mem_image_of_mem _ hb, ρ.near_bond h⟩

/-- The image of a cluster. -/
noncomputable def cl (K : Finset (Finset (Bond d))) : Finset (Finset (Bond d)) :=
  K.image ρ.contour

theorem cluster_cl (β : ℝ) (K : Finset (Finset (Bond d))) :
    PolymerGas.cluster Touch (contourWeight β) (ρ.cl K) =
      PolymerGas.cluster Touch (contourWeight β) K := by
  have hw : ∀ Γ : Finset (Bond d), contourWeight β (ρ.contour Γ) = contourWeight β Γ := by
    intro Γ
    change Real.exp (-β * ((Γ.image ρ.bond).card : ℝ)) = Real.exp (-β * (Γ.card : ℝ))
    rw [card_image_of_injective _ ρ.bond.injective]
  have h := PolymerGas.cluster_map (inc := Touch) (inc' := Touch) (w := contourWeight β)
    (w' := contourWeight β) ⟨_, ρ.contour_injective⟩ (fun A B ↦ ρ.touch A B) hw K
  rw [map_eq_image] at h
  exact h

theorem ind_image (V : Finset (Site d)) (x : Site d) : ind (V.image ρ.r) (ρ.r x) = ind V x := by
  unfold ind
  exact if_congr ρ.r.injective.mem_finset_image rfl rfl

/-- The spins `τ'` on the image have the same differences as `τ`. -/
theorem bd_bond {τ τ' : Site d → ZMod 2} {c : ZMod 2} (h : ∀ y, τ' (ρ.r y) = τ y + c)
    (b : Bond d) : bd τ' (ρ.bond b) = bd τ b := by
  have two : c + c = 0 := CharTwo.add_self_eq_zero c
  change τ' (ρ.r b.1 - Pi.single (ρ.s b.2) 1) +
      τ' (ρ.r b.1 - Pi.single (ρ.s b.2) 1 + Pi.single (ρ.s b.2) 1) =
    τ b.1 + τ (b.1 + Pi.single b.2 1)
  rw [sub_add_cancel, ← ρ.step, h, h]
  linear_combination two

theorem bdry_image (V : Finset (Site d)) : bdry (V.image ρ.r) = (bdry V).image ρ.bond := by
  ext c
  obtain ⟨b, rfl⟩ := ρ.bond.surjective c
  rw [ρ.bond.injective.mem_finset_image, mem_bdry, mem_bdry,
    ρ.bd_bond (τ := ind V) (τ' := ind (V.image ρ.r)) (c := 0)
      fun y ↦ by rw [ρ.ind_image, add_zero]]

theorem linked_image' {A : Finset (Bond d)} (h : Linked near A) :
    Linked near (A.image ρ.bond) := by
  intro B hB hne hne'
  have m : ∀ x ∈ B, ∃ a ∈ A, ρ.bond a = x := fun x hx ↦ mem_image.1 (hB hx)
  have h₁ : (A.filter fun a ↦ ρ.bond a ∈ B).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a, ha, e⟩ := m x hx
    exact ⟨a, mem_filter.2 ⟨ha, e.symm ▸ hx⟩⟩
  have h₂ : (A \ A.filter fun a ↦ ρ.bond a ∈ B).Nonempty := by
    obtain ⟨x, hx⟩ := hne'
    obtain ⟨hxA, hxB⟩ := mem_sdiff.1 hx
    obtain ⟨a, ha, e⟩ := mem_image.1 hxA
    exact ⟨a, mem_sdiff.2 ⟨ha, fun c ↦ hxB (e ▸ (mem_filter.1 c).2)⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h _ (filter_subset _ _) h₁ h₂
  obtain ⟨haA, haB⟩ := mem_sdiff.1 ha
  refine ⟨ρ.bond a, mem_sdiff.2 ⟨mem_image_of_mem _ haA, fun c ↦
    haB (mem_filter.2 ⟨haA, c⟩)⟩, ρ.bond b, (mem_filter.1 hb).2, ρ.near_bond hab⟩

theorem contour_mem {Λ : Finset (Site d)} {Γ : Finset (Bond d)} (h : Γ ∈ contours Λ) :
    ρ.contour Γ ∈ contours (Λ.image ρ.r) := by
  obtain ⟨⟨V, hV, e⟩, hne, hl⟩ := mem_contours.1 h
  refine mem_contours.2 ⟨⟨V.image ρ.r, image_subset_image hV, ?_⟩, hne.image _, ρ.linked_image' hl⟩
  rw [ρ.bdry_image, e]
  rfl

theorem symm_cl (K : Finset (Finset (Bond d))) : ρ.symm.cl (ρ.cl K) = K := by
  unfold cl
  rw [image_image]
  conv_rhs => rw [← image_id (s := K)]
  refine image_congr fun Γ _ ↦ ?_
  change (Γ.image ρ.bond).image ρ.symm.bond = Γ
  rw [image_image]
  conv_rhs => rw [← image_id (s := Γ)]
  exact image_congr fun b _ ↦ ρ.symm_bond b

theorem symm_image (Λ : Finset (Site d)) : (Λ.image ρ.r).image ρ.symm.r = Λ := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := Λ)]
  exact image_congr fun x _ ↦ ρ.r.symm_apply_apply x

theorem cl_symm (K : Finset (Finset (Bond d))) : ρ.cl (ρ.symm.cl K) = K := by
  have h := ρ.symm.symm_cl K
  have e : ρ.symm.symm = ρ := rfl
  rwa [e] at h

theorem cl_subset {Λ : Finset (Site d)} {K : Finset (Finset (Bond d))} (h : K ⊆ contours Λ) :
    ρ.cl K ⊆ contours (Λ.image ρ.r) := by
  intro Γ hΓ
  obtain ⟨Γ₀, h₀, rfl⟩ := mem_image.1 hΓ
  exact ρ.contour_mem (h h₀)

theorem size_cl (K : Finset (Finset (Bond d))) : TrueLaw.size (ρ.cl K) = TrueLaw.size K := by
  unfold TrueLaw.size cl
  rw [sum_image fun _ _ _ _ e ↦ ρ.contour_injective e]
  exact sum_congr rfl fun Γ _ ↦ card_image_of_injective _ ρ.bond.injective

theorem sees_cl {τ τ' : Site d → ZMod 2} {c : ZMod 2} (h : ∀ y, τ' (ρ.r y) = τ y + c)
    {K : Finset (Finset (Bond d))} (hs : Sees τ K) : Sees τ' (ρ.cl K) := by
  obtain ⟨Γ, hΓ, a, ha, b, hb, h0⟩ := hs
  refine ⟨_, mem_image_of_mem _ hΓ, _, mem_image_of_mem _ ha, ρ.bond b, ρ.near_bond hb, ?_⟩
  rwa [ρ.bd_bond h]

theorem sees_cl_iff {τ τ' : Site d → ZMod 2} {c : ZMod 2} (h : ∀ y, τ' (ρ.r y) = τ y + c)
    (K : Finset (Finset (Bond d))) : Sees τ' (ρ.cl K) ↔ Sees τ K := by
  refine ⟨fun hs ↦ ?_, ρ.sees_cl h⟩
  have back : ∀ y, τ (ρ.symm.r y) = τ' y + -c := by
    intro y
    have := h (ρ.r.symm y)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    change τ (ρ.r.symm y) = τ (ρ.r.symm y) + c + -c
    rw [add_neg_cancel_right]
  have := ρ.symm.sees_cl back hs
  rwa [ρ.symm_cl] at this

theorem touching_image (Λ : Finset (Site d)) :
    touching (Λ.image ρ.r) = (touching Λ).image ρ.bond := by
  ext c
  obtain ⟨b, rfl⟩ := ρ.bond.surjective c
  rw [ρ.bond.injective.mem_finset_image, mem_touching, mem_touching]
  have e₁ : (ρ.bond b).1 + Pi.single (ρ.bond b).2 1 = ρ.r b.1 := by
    rw [bond_apply]
    exact sub_add_cancel _ _
  have e₂ : (ρ.bond b).1 = ρ.r (b.1 + Pi.single b.2 1) := by
    rw [bond_apply, ρ.step]
  rw [e₁, e₂, ρ.r.injective.mem_finset_image, ρ.r.injective.mem_finset_image, or_comm]

end Reversal

/-- **The sum over the small clusters is invariant under a reversal.** -/
theorem cutSum_reverse {D : ℕ} (ρ : Reversal (D + 1)) (β : ℝ) (Λ : Finset (Site (D + 1))) (n : ℕ)
    {τ τ' : Site (D + 1) → ZMod 2} {c : ZMod 2} (h : ∀ y, τ' (ρ.r y) = τ y + c) :
    cutSum β (contours (Λ.image ρ.r)) n τ' (fun _ ↦ True) =
      cutSum β (contours Λ) n τ (fun _ ↦ True) := by
  unfold cutSum
  symm
  refine sum_bij' (fun K _ ↦ ρ.cl K) (fun K _ ↦ ρ.symm.cl K) (fun K hK ↦ ?_)
    (fun K hK ↦ ?_) (fun K _ ↦ ρ.symm_cl K) (fun K _ ↦ ρ.cl_symm K) (fun K _ ↦ ?_)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_cut.1 hK
    refine mem_cut.2 ⟨mem_powerset.2 (ρ.cl_subset (mem_powerset.1 h₁)), ?_,
      (ρ.sees_cl_iff h K).2 h₃, h₄⟩
    rwa [ρ.size_cl]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_cut.1 hK
    have s := ρ.symm.cl_subset (mem_powerset.1 h₁)
    rw [ρ.symm_image] at s
    refine mem_cut.2 ⟨mem_powerset.2 s, ?_, ?_, h₄⟩
    · have e := ρ.size_cl (ρ.symm.cl K)
      rw [ρ.cl_symm] at e
      exact e ▸ h₂
    · rw [← ρ.sees_cl_iff h, ρ.cl_symm]
      exact h₃
  · exact (ρ.cluster_cl β K).symm

end ColdIsing.Stepped
