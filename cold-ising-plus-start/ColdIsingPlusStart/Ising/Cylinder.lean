/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Frame.Region
public import ColdIsingPlusStart.Ising.Gain
public import ColdIsingPlusStart.Ising.Peel
public import ColdIsingPlusStart.Ising.RareInterfaces

/-!
# In a long cylinder a flat interface seldom goes far from its level

The statement is `Heights` of `Ising/Frame/Surface`.  The bounds do not grow with the height `H` of
the cylinder.

1. An interface with a gain of more than `H / 2` is very unlikely: there are too few interfaces for
   their energy (`Ising/RareInterfaces`).
2. From any other interface a group of walls can be removed.  The result is again such an interface,
   and the groups that were removed can be put back in only one way.  So the probability that given
   groups are present is exponentially small in their excess (`Ising/Peel`).
3. If the interface leaves a slab over the cell `u`, the groups around `u` have a large excess
   together; and a group with a large excess is around some cell.  There are at most exponentially
   many groups with a given excess around a cell (`Ising/GroupHeights`).

* `low`, `remove_low`: the interfaces with a gain of at most `H / 2`, and the removal of a group.
* `heights`: the statement, for every base of dimension at least two.  The hypotheses are `MassForm`
  and `SlabRemoval`: the law is nearly given by weights, and removing a group with excess `m`
  multiplies the weight by at least `exp ((β - 1) * m)`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours (Site bd spins cost NoBubble)

variable {k L H M : ℕ} {Q : Finset (Site k)} {U : Finset (Site (k + 1))}
  {G : Finset (Walls.Cell k → Walls.Col)}

/-! ## 1. Interfaces with a small gain -/

section Low

open scoped Classical in
/-- The interfaces in the long cylinder whose gain is at most `H / 2`. -/
noncomputable def low (Q : Finset (Site k)) (H : ℕ) : Finset (Finset (Site (k + 1))) :=
  (flatInterfaces (cylinder Q H H)).filter fun U ↦
    2 * ∑ G ∈ groupsOf U, groupExcess G ≤ (H : ℤ)

theorem mem_low : U ∈ low Q H ↔ U ∈ flatInterfaces (cylinder Q H H) ∧
    2 * ∑ G ∈ groupsOf U, groupExcess G ≤ (H : ℤ) := by
  unfold low
  exact Finset.mem_filter

theorem over_base (hU : U ∈ flatInterfaces (cylinder Q H H)) :
    ∀ x ∈ U, (Fin.tail x : Site k) ∈ Q := by
  rw [TrueLaw.flatInterfaces_eq] at hU
  exact fun x hx ↦ (TrueLaw.mem_cylinder.1 ((TrueLaw.mem_interfaces.1 hU).1 hx)).2.2

theorem inSlab_low (hk : 2 ≤ k) (hU : U ∈ low Q H) : InSlab ((H : ℝ) / 2 + 1) U := by
  obtain ⟨h₁, h₂⟩ := mem_low.1 hU
  refine inSlab_of_sum hk h₁ ?_
  have h₃ : ((2 * ∑ G ∈ groupsOf U, groupExcess G : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := Int.cast_le.2 h₂
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h₃
  linarith

/-- A group can be removed from an interface with a small gain, and the gain stays small. -/
theorem remove_low (hk : 2 ≤ k) (hS : Sizes k L H M Q) (hU : U ∈ low Q H) (hG : G ∈ groupsOf U) :
    remove U G ∈ low Q H := by
  classical
  obtain ⟨hU₁, hU₂⟩ := mem_low.1 hU
  have hint := isInterface_remove hk hU₁ G
  have hgr := groupsOf_remove hk hU₁ hG
  obtain ⟨V, hV⟩ : ∃ V, V = remove U G := ⟨_, rfl⟩
  rw [← hV] at hint hgr ⊢
  have hVV : V ∈ flatInterfaces V := (mem_flatInterfaces hk).2 ⟨Finset.Subset.refl V, hint⟩
  have hsum : ∑ A ∈ groupsOf V, groupExcess A ≤ ∑ A ∈ groupsOf U, groupExcess A := by
    rw [hgr]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun A hA _ ↦ groupExcess_nonneg hk hU₁ hA
  have hwalls : ∀ b ∈ wallsOf V, ∀ x, x ∉ Q → b x = Walls.flat 0 := by
    intro b hb
    obtain ⟨A, hA, hbA⟩ := mem_wallsOf.1 hb
    rw [hgr] at hA
    exact walls_outside hk hU₁ (over_base hU₁) hS.outside b
      (mem_wallsOf.2 ⟨A, Finset.mem_of_mem_erase hA, hbA⟩)
  refine mem_low.2 ⟨(mem_flatInterfaces hk).2 ⟨fun y hy ↦ ?_, hint⟩, by linarith⟩
  obtain ⟨h₁, h₂⟩ := heights_around hk hVV hy
  have h₃ := excessAround_le hk hVV (Fin.tail y)
  exact TrueLaw.mem_cylinder.2 ⟨by omega, by omega, tail_mem hk hwalls hy⟩

open scoped Classical in
/-- So the results of `Ising/Peel` apply. -/
theorem peels_low (hk : 2 ≤ k) (hS : Sizes k L H M Q) {β : ℝ}
    (hr : ∀ U ∈ flatInterfaces (cylinder Q H H), ∀ G ∈ groupsOf U,
      InSlab ((H : ℝ) / 2 + 1) U → InSlab ((H : ℝ) / 2 + 1) (remove U G) →
        surfaceWeight β Q H U ≤
          Real.exp (-((β - 1) * groupExcess G)) * surfaceWeight β Q H (remove U G)) :
    Peel.Peels (low Q H) (surfaceWeight β Q H) groupsOf (fun G ↦ (groupExcess G : ℝ)) (β - 1) where
  nonneg _ _ := (Real.exp_pos _).le
  inj _ hU _ hV h := eq_of_groupsOf_eq hk (mem_low.1 hU).1 (mem_low.1 hV).1 h
  step U hU G hG := by
    have h := remove_low hk hS hU hG
    exact ⟨remove U G, h, groupsOf_remove hk (mem_low.1 hU).1 hG,
      hr U (mem_low.1 hU).1 G hG (inSlab_low hk hU) (inSlab_low hk h)⟩

end Low

/-! ## 2. Interfaces with a large gain -/

section High

theorem base_card_le (hS : Sizes k L H M Q) : Q.card ≤ L ^ k := by
  have h : (cube k L).card = L ^ k := by
    unfold cube
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]
  rw [← h]
  exact Finset.card_le_card hS.base

/-- **Interfaces with a gain of more than `H / 2` are very unlikely.** -/
theorem lawOf_high (hk : 2 ≤ k) (hS : Sizes k L H M Q) {β : ℝ}
    (hβ : 192 * ((k + 1 : ℕ) : ℝ) ^ 2 + 60 * ((k + 1 : ℕ) : ℝ) ≤ β) :
    TrueLaw.lawOf (ground k) (cylinder Q H H) (cylinder Q H H) β
        (fun U ↦ cost (ground k) (cylinder Q H H) ∅ + (H / 2 + 1) ≤
          cost (ground k) (cylinder Q H H) U) ≤ Real.exp (-(β * H / 8)) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hd₀ : 0 ≤ d := by
    rw [hd]
    exact Nat.cast_nonneg _
  have hdd : 0 ≤ d ^ 2 := sq_nonneg d
  rw [← hd] at hβ
  have hβ' : 8 * d ≤ β := by linarith
  have h₁ := TrueLaw.lawOf_high_le (β := β) (show 2 ≤ k + 1 by omega)
    (TrueLaw.escapes_cylinder Q H) (noBubble_ground hk) (by rw [← hd]; exact hβ') (H / 2 + 1)
  refine h₁.trans (Real.exp_le_exp.2 ?_)
  rw [← hd]
  -- the rim is small, since the base is not larger than the height
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = (TrueLaw.rim (ground k) (cylinder Q H H)).card := ⟨_, rfl⟩
  have hR₁ : R ≤ 8 * (k + 1) * H := by
    have h₂ : R ≤ 8 * (k + 1) * Q.card := by
      rw [hR, ground_eq]
      refine TrueLaw.card_rim_le fun x z hx ↦ ?_
      have h₃ := (TrueLaw.mem_cylinder.1 hx).2.2
      have e : (Fin.tail (Columns.site x z) : Site k) = x := Fin.tail_cons (α := fun _ ↦ ℤ) z x
      rw [e] at h₃
      exact h₃
    exact h₂.trans (Nat.mul_le_mul_left _ ((base_card_le hS).trans hS.long))
  have hR₂ : (R : ℝ) ≤ 8 * d * H := by
    have h₃ : (R : ℝ) ≤ ((8 * (k + 1) * H : ℕ) : ℝ) := Nat.cast_le.2 hR₁
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← hd] at h₃
    exact h₃
  have hn : (H : ℝ) / 2 ≤ ((H / 2 + 1 : ℕ) : ℝ) := by
    have h₃ : H ≤ 2 * (H / 2 + 1) := by omega
    have h₄ : (H : ℝ) ≤ ((2 * (H / 2 + 1) : ℕ) : ℝ) := Nat.cast_le.2 h₃
    rw [Nat.cast_mul, Nat.cast_ofNat] at h₄
    linarith
  rw [← hR]
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have a₁ := mul_le_mul_of_nonneg_left hR₂ (show 0 ≤ 8 * d + 2 by linarith)
  have a₂ := mul_le_mul_of_nonneg_left hn (sub_nonneg.2 hβ')
  have a₃ : 0 ≤ (3 * β / 8 - 64 * d ^ 2 - 20 * d) * H := mul_nonneg (by linarith) hH
  have e₁ : (8 * d + 2) * (8 * d * H) = 64 * (d ^ 2 * H) + 16 * (d * H) := by ring
  have e₂ : (β - 8 * d) * ((H : ℝ) / 2) = β * H / 2 - 4 * (d * H) := by ring
  have e₃ : (3 * β / 8 - 64 * d ^ 2 - 20 * d) * H =
      3 / 8 * (β * H) - 64 * (d ^ 2 * H) - 20 * (d * H) := by ring
  rw [e₁] at a₁
  rw [e₂] at a₂
  rw [e₃] at a₃
  linarith

/-- So only the interfaces with a small gain have to be considered. -/
theorem chance_le (hk : 2 ≤ k) (hS : Sizes k L H M Q) {β : ℝ}
    (hβ : 192 * ((k + 1 : ℕ) : ℝ) ^ 2 + 60 * ((k + 1 : ℕ) : ℝ) ≤ β)
    (p : Finset (Site (k + 1)) → Prop) [DecidablePred p] :
    chance (flatInterfaces (cylinder Q H H)) (Bubbles.massOf β (ground k) (cylinder Q H H)) p ≤
      ∑ U ∈ (low Q H).filter p, Bubbles.massOf β (ground k) (cylinder Q H H) U +
        Real.exp (-(β * H / 8)) := by
  obtain ⟨C, hC⟩ : ∃ C, C = cylinder Q H H := ⟨_, rfl⟩
  have hhigh := lawOf_high hk hS hβ
  have hesc := TrueLaw.escapes_cylinder Q H
  rw [← hC] at hhigh hesc ⊢
  have hlow : ∀ U, U ∈ low Q H ↔ U ∈ TrueLaw.interfaces (ground k) C ∧
      2 * ∑ G ∈ groupsOf U, groupExcess G ≤ (H : ℤ) := fun U ↦ by
    rw [← TrueLaw.flatInterfaces_eq, hC]
    exact mem_low
  rw [TrueLaw.chance_eq (show 2 ≤ k + 1 by omega) hesc (Finset.Subset.refl C) β p]
  have h₁ : TrueLaw.lawOf (ground k) C C β p ≤ TrueLaw.lawOf (ground k) C C β fun U ↦
      cost (ground k) C ∅ + (H / 2 + 1) ≤ cost (ground k) C U ∨ (U ∈ low Q H ∧ p U) := by
    refine TrueLaw.lawOf_mono fun U hU hp ↦ ?_
    by_cases hs : 2 * ∑ G ∈ groupsOf U, groupExcess G ≤ (H : ℤ)
    · exact Or.inr ⟨(hlow U).2 ⟨hU, hs⟩, hp⟩
    · refine Or.inl ?_
      have h₂ := gain_eq_groups hk (TrueLaw.mem_interfaces.1 hU).1
      unfold gain at h₂
      omega
  have h₂ : TrueLaw.lawOf (ground k) C C β (fun U ↦ U ∈ low Q H ∧ p U) =
      ∑ U ∈ (low Q H).filter p, Bubbles.massOf β (ground k) C U := by
    obtain ⟨S, -, hS, e⟩ := TrueLaw.exists_lawOf (ground k) C C β fun U ↦ U ∈ low Q H ∧ p U
    rw [e]
    refine Finset.sum_congr (Finset.ext fun U ↦ ?_) fun U hU ↦ ?_
    · rw [hS, Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨((hlow U).1 h.1).1, h⟩⟩
    · have h₃ := ((hlow U).1 (Finset.mem_filter.1 hU).1).1
      exact (TrueLaw.massOf_eq_law (Finset.Subset.refl C) (TrueLaw.mem_interfaces.1 h₃).1).symm
  have h₃ := h₁.trans (TrueLaw.lawOf_or_le _ _)
  rw [h₂] at h₃
  linarith

/-- The probabilities of these interfaces have a sum of at most one. -/
theorem sum_low_le_one (hk : 2 ≤ k) (Q : Finset (Site k)) (H : ℕ) (β : ℝ) :
    ∑ U ∈ low Q H, Bubbles.massOf β (ground k) (cylinder Q H H) U ≤ 1 := by
  rw [← TrueLaw.sum_law (show 2 ≤ k + 1 by omega) (TrueLaw.escapes_cylinder Q H)
    (cylinder Q H H) β, ← TrueLaw.flatInterfaces_eq]
  have hsub : low Q H ⊆ flatInterfaces (cylinder Q H H) := fun U hU ↦ (mem_low.1 hU).1
  have e : ∀ U ∈ low Q H, Bubbles.massOf β (ground k) (cylinder Q H H) U =
      TrueLaw.law (ground k) (cylinder Q H H) (cylinder Q H H) β U := by
    intro U hU
    have h := hsub hU
    rw [TrueLaw.flatInterfaces_eq] at h
    exact TrueLaw.massOf_eq_law (Finset.Subset.refl _) (TrueLaw.mem_interfaces.1 h).1
  rw [Finset.sum_congr rfl e]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ ↦ TrueLaw.law_nonneg _ _ _ _ U

/-- **From the weights to the probabilities.**  Up to a constant factor, the probability of an
interface with a small gain is its `surfaceWeight`. -/
theorem sum_mass_le (hk : 2 ≤ k) {β A E : ℝ} (hβ : 0 ≤ β) (hA : 0 < A) (hE : 0 ≤ E)
    (hm : ∀ U ∈ flatInterfaces (cylinder Q H H), InSlab ((H : ℝ) / 2 + 1) U →
      A * surfaceWeight β Q H U * Real.exp (-Real.exp (-(β * H / 8))) ≤
          Bubbles.massOf β (ground k) (cylinder Q H H) U ∧
        Bubbles.massOf β (ground k) (cylinder Q H H) U ≤
          A * surfaceWeight β Q H U * Real.exp (Real.exp (-(β * H / 8))))
    {S : Finset (Finset (Site (k + 1)))} (hS : S ⊆ low Q H)
    (h : ∑ U ∈ S, surfaceWeight β Q H U ≤ E * ∑ U ∈ low Q H, surfaceWeight β Q H U) :
    ∑ U ∈ S, Bubbles.massOf β (ground k) (cylinder Q H H) U ≤ Real.exp 2 * E := by
  obtain ⟨w, hw⟩ : ∃ w, w = Bubbles.massOf β (ground k) (cylinder Q H H) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = surfaceWeight β Q H := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (-(β * H / 8)) := ⟨_, rfl⟩
  have hone := sum_low_le_one hk Q H β
  rw [← hw] at hm hone ⊢
  rw [← hv] at hm h
  rw [← hy] at hm
  have hy₁ : y ≤ 1 := by
    rw [hy]
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
    have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have hp := mul_nonneg hβ hH
    linarith
  have hK₀ : 0 ≤ Real.exp y := (Real.exp_pos y).le
  have h₁ : ∀ U ∈ low Q H, w U ≤ A * v U * Real.exp y := fun U hU ↦
    (hm U (mem_low.1 hU).1 (inSlab_low hk hU)).2
  have h₂ : ∀ U ∈ low Q H, A * v U ≤ Real.exp y * w U := by
    intro U hU
    have h₃ := mul_le_mul_of_nonneg_left (hm U (mem_low.1 hU).1 (inSlab_low hk hU)).1 hK₀
    have e : Real.exp y * (A * v U * Real.exp (-y)) = A * v U := by
      have e₁ : Real.exp y * Real.exp (-y) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp y * (A * v U * Real.exp (-y)) = A * v U * (Real.exp y * Real.exp (-y)) := by
            ring
        _ = A * v U := by rw [e₁, mul_one]
    rw [e] at h₃
    exact h₃
  have hEK : 0 ≤ Real.exp y * E := mul_nonneg hK₀ hE
  calc ∑ U ∈ S, w U ≤ ∑ U ∈ S, A * v U * Real.exp y := Finset.sum_le_sum fun U hU ↦ h₁ U (hS hU)
    _ = Real.exp y * A * ∑ U ∈ S, v U := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun U _ ↦ by ring
    _ ≤ Real.exp y * A * (E * ∑ U ∈ low Q H, v U) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hK₀ hA.le)
    _ = Real.exp y * E * ∑ U ∈ low Q H, A * v U := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ Real.exp y * E * ∑ U ∈ low Q H, Real.exp y * w U :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h₂) hEK
    _ = Real.exp y * E * (Real.exp y * ∑ U ∈ low Q H, w U) := by rw [← Finset.mul_sum]
    _ ≤ Real.exp y * E * (Real.exp y * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hone hK₀) hEK
    _ = Real.exp (y + y) * E := by
        rw [Real.exp_add]
        ring
    _ ≤ Real.exp 2 * E :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hE

end High

/-! ## 3. The statement -/

section Main

/-- The constants. -/
theorem exp_two_mul_le {q N c₁ β s t E : ℝ} (hqN : q ≤ N) (hN : 0 ≤ N)
    (hβ : 1 + |c₁| + Real.exp 3 ≤ β) (ht : t ≤ s) (hs : 0 ≤ s)
    (hE : E ≤ q * (Real.exp (-((β - 1 - c₁) * s)) * Real.exp 1)) :
    Real.exp 2 * E ≤
      (1 + |c₁| + Real.exp 3) * N * Real.exp (-((β - (1 + |c₁| + Real.exp 3)) * t)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + |c₁| + Real.exp 3 := ⟨_, rfl⟩
  rw [← hc] at hβ ⊢
  have hexp : 0 < Real.exp 3 := Real.exp_pos 3
  have hc₁ : 1 + c₁ ≤ c := by
    have h := le_abs_self c₁
    linarith
  have hc₃ : Real.exp 3 ≤ c := by
    have h := abs_nonneg c₁
    linarith
  have h₁ : (β - c) * t ≤ (β - 1 - c₁) * s :=
    (mul_le_mul_of_nonneg_left ht (sub_nonneg.2 hβ)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hs)
  have h₂ : Real.exp (-((β - 1 - c₁) * s)) ≤ Real.exp (-((β - c) * t)) :=
    Real.exp_le_exp.2 (neg_le_neg h₁)
  have h₃ : 0 ≤ Real.exp (-((β - 1 - c₁) * s)) * Real.exp 1 :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have e : Real.exp 2 * Real.exp 1 = Real.exp 3 := by
    rw [← Real.exp_add]
    norm_num
  calc Real.exp 2 * E
      ≤ Real.exp 2 * (N * (Real.exp (-((β - 1 - c₁) * s)) * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_right hqN h₃))
          (Real.exp_pos _).le
    _ = Real.exp 3 * N * Real.exp (-((β - 1 - c₁) * s)) := by
        rw [← e]
        ring
    _ ≤ c * N * Real.exp (-((β - c) * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc₃ hN) h₂ (Real.exp_pos _).le
          (mul_nonneg (hexp.le.trans hc₃) hN)

/-- **In a long cylinder the interface seldom goes far from its level, and seldom has a large
group.** -/
theorem heights (hk : 2 ≤ k) (hmass : MassForm k) (hremoval : SlabRemoval k) : Heights k := by
  classical
  obtain ⟨c₁, hcount⟩ := Groups.exists_sum_around_le hk
  obtain ⟨β₁, hmass⟩ := hmass
  obtain ⟨β₂, hremoval⟩ := hremoval
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 192 * ((k + 1 : ℕ) : ℝ) ^ 2 + 60 * ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  refine ⟨1 + |c₁| + Real.exp 3, max (max β₁ β₂) (max (1 + |c₁| + Real.exp 3) D),
    fun β hβ L H M Q hS ↦ ?_⟩
  have hβ₁ : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₂ : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₃ : 1 + |c₁| + Real.exp 3 ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ₄ : D ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  rw [hD] at hβ₄
  have hc₁ : c₁ ≤ β - 1 := by
    have h₁ := le_abs_self c₁
    have h₂ := Real.exp_pos 3
    linarith
  have hβ₀ : 0 ≤ β := by
    have h₁ := abs_nonneg c₁
    have h₂ := Real.exp_pos 3
    linarith
  obtain ⟨A, hA, hm⟩ := hmass β hβ₁ L H M Q hS
  have hP := peels_low hk hS fun U hU G hG h h' ↦ (hremoval β hβ₂ L H M Q hS U hU G hG h h').2
  have hQN : (Q.card : ℝ) ≤ (L : ℝ) ^ k := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.2 (base_card_le hS)
  have hN : (0 : ℝ) ≤ (L : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg L) k
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ U ∈ low Q H, surfaceWeight β Q H U := ⟨_, rfl⟩
  have hZ₀ : 0 ≤ Z := by
    rw [hZ]
    exact Finset.sum_nonneg fun U hU ↦ hP.nonneg U hU
  -- all groups that occur, and those around a cell
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢, 𝒢 = (low Q H).biUnion groupsOf := ⟨_, rfl⟩
  have hmem : ∀ U ∈ low Q H, ∀ G ∈ groupsOf U, G ∈ 𝒢 := fun U hU G hG ↦ by
    rw [h𝒢]
    exact Finset.mem_biUnion.2 ⟨U, hU, hG⟩
  have hsum : ∀ u : Site k, ∑ G ∈ 𝒢.filter (fun G ↦ Groups.GroupAround G u),
      Real.exp (-(c₁ * (groupExcess G : ℝ))) ≤ 1 := by
    intro u
    have h := hcount c₁ le_rfl u (𝒢.filter fun G ↦ Groups.GroupAround G u) fun G hG ↦ by
      obtain ⟨hG₁, hG₂⟩ := Finset.mem_filter.1 hG
      rw [h𝒢] at hG₁
      obtain ⟨U, hU, hGU⟩ := Finset.mem_biUnion.1 hG₁
      have hG' := mem_groupsOf.1 hGU
      exact ⟨hG'.isStd (Groups.one_le_root hk),
        fun b hb ↦ (walls_of_interface hk (mem_low.1 hU).1).2.2 b (hG'.subset hb), hG₂⟩
    rw [sub_self, neg_zero, Real.exp_zero] at h
    exact h
  constructor
  · -- the interface leaves the slab
    intro r hr
    refine (chance_le hk hS hβ₄ _).trans (add_le_add ?_ le_rfl)
    have hcover : ∀ U ∈ low Q H, ¬ InSlab r U → ∃ u ∈ Q,
        r < ∑ G ∈ (groupsOf U).filter (fun G ↦ Groups.GroupAround G u), (groupExcess G : ℝ) := by
      intro U hU h
      have hU₁ := (mem_low.1 hU).1
      obtain ⟨x, hx, hlt⟩ := exists_excessAround hk hU₁ h
      refine ⟨Fin.tail x, over_base hU₁ x hx, ?_⟩
      unfold excessAround at hlt
      rw [Int.cast_sum] at hlt
      exact hlt
    have hE : ∑ U ∈ (low Q H).filter (fun U ↦ ¬ InSlab r U), surfaceWeight β Q H U ≤
        (Q.card : ℝ) * (Real.exp (-((β - 1 - c₁) * r)) * Real.exp 1) * Z := by
      refine (Peel.sum_filter_le_of_cover hP.nonneg Q (fun U ↦ ¬ InSlab r U)
        (fun u U ↦ r < ∑ G ∈ (groupsOf U).filter (fun G ↦ Groups.GroupAround G u),
          (groupExcess G : ℝ)) hcover).trans ?_
      have hu : ∀ u ∈ Q, ∑ U ∈ (low Q H).filter (fun U ↦ r <
          ∑ G ∈ (groupsOf U).filter (fun G ↦ Groups.GroupAround G u), (groupExcess G : ℝ)),
            surfaceWeight β Q H U ≤ Real.exp (-((β - 1 - c₁) * r)) * Real.exp 1 * Z := by
        intro u _
        have h := hP.sum_high_le 𝒢 (p := fun G ↦ Groups.GroupAround G u)
          (fun U hU G hG _ ↦ hmem U hU G hG) (r := r) hc₁
        rw [← hZ] at h
        exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (hsum u)) (Real.exp_pos _).le) hZ₀)
      refine (Finset.sum_le_sum hu).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hZ] at hE
    have h₁ : 0 ≤ (Q.card : ℝ) * (Real.exp (-((β - 1 - c₁) * r)) * Real.exp 1) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    exact (sum_mass_le hk hβ₀ hA h₁ hm (Finset.filter_subset _ _) hE).trans
      (exp_two_mul_le hQN hN hβ₃ (by linarith) (by linarith) le_rfl)
  · -- the interface has a large group
    refine (chance_le hk hS hβ₄ _).trans (add_le_add ?_ le_rfl)
    have hcover : ∀ U ∈ low Q H, U ∉ capped M (cylinder Q H H) → ∃ u ∈ Q,
        ∃ G ∈ groupsOf U, (M : ℝ) < (groupExcess G : ℝ) ∧ Groups.GroupAround G u := by
      intro U hU h
      have hU₁ := (mem_low.1 hU).1
      obtain ⟨G, hG, hlt⟩ : ∃ G ∈ groupsOf U, (M : ℤ) < groupExcess G := by
        by_contra hcon
        refine h ?_
        unfold capped
        exact Finset.mem_filter.2 ⟨hU₁, fun G hG ↦ not_lt.1 fun h' ↦ hcon ⟨G, hG, h'⟩⟩
      obtain ⟨u, hu, hGu⟩ := exists_around hk hU₁ (over_base hU₁) hS.outside hG
      have hlt' : ((M : ℤ) : ℝ) < (groupExcess G : ℝ) := Int.cast_lt.2 hlt
      rw [Int.cast_natCast] at hlt'
      exact ⟨u, hu, G, hG, hlt', hGu⟩
    have hE : ∑ U ∈ (low Q H).filter (fun U ↦ U ∉ capped M (cylinder Q H H)),
        surfaceWeight β Q H U ≤
          (Q.card : ℝ) * (Real.exp (-((β - 1 - c₁) * (M : ℝ))) * Real.exp 1) * Z := by
      refine (Peel.sum_filter_le_of_cover hP.nonneg Q
        (fun U ↦ U ∉ capped M (cylinder Q H H)) (fun u U ↦ ∃ G ∈ groupsOf U,
          (M : ℝ) < (groupExcess G : ℝ) ∧ Groups.GroupAround G u) hcover).trans ?_
      have hu : ∀ u ∈ Q, ∑ U ∈ (low Q H).filter (fun U ↦ ∃ G ∈ groupsOf U,
          (M : ℝ) < (groupExcess G : ℝ) ∧ Groups.GroupAround G u), surfaceWeight β Q H U ≤
            Real.exp (-((β - 1 - c₁) * (M : ℝ))) * Real.exp 1 * Z := by
        intro u _
        have h := hP.sum_big_le 𝒢
          (p := fun G ↦ (M : ℝ) < (groupExcess G : ℝ) ∧ Groups.GroupAround G u)
          fun U hU G hG _ ↦ hmem U hU G hG
        rw [← hZ] at h
        refine h.trans (mul_le_mul_of_nonneg_right ?_ hZ₀)
        have h₁ : ∀ G ∈ 𝒢.filter (fun G ↦ (M : ℝ) < (groupExcess G : ℝ) ∧
            Groups.GroupAround G u), Real.exp (-((β - 1) * (groupExcess G : ℝ))) ≤
              Real.exp (-((β - 1 - c₁) * (M : ℝ))) *
                Real.exp (-(c₁ * (groupExcess G : ℝ))) := by
          intro G hG
          have hlt := (Finset.mem_filter.1 hG).2.1
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h₂ := mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hc₁)
          linarith
        have h₂ : ∑ G ∈ 𝒢.filter (fun G ↦ (M : ℝ) < (groupExcess G : ℝ) ∧
            Groups.GroupAround G u), Real.exp (-(c₁ * (groupExcess G : ℝ))) ≤ 1 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun G hG ↦ ?_)
            fun _ _ _ ↦ (Real.exp_pos _).le).trans (hsum u)
          obtain ⟨hG₁, hG₂⟩ := Finset.mem_filter.1 hG
          exact Finset.mem_filter.2 ⟨hG₁, hG₂.2⟩
        refine (Finset.sum_le_sum h₁).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h₂.trans (Real.one_le_exp zero_le_one))
          (Real.exp_pos _).le
      refine (Finset.sum_le_sum hu).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hZ] at hE
    have h₁ : 0 ≤ (Q.card : ℝ) * (Real.exp (-((β - 1 - c₁) * (M : ℝ))) * Real.exp 1) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    exact (sum_mass_le hk hβ₀ hA h₁ hm (Finset.filter_subset _ _) hE).trans
      (exp_two_mul_le hQN hN hβ₃ le_rfl (Nat.cast_nonneg M) le_rfl)

end Main

end ColdIsing.Frame
