/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Columns
public import ColdIsingPlusStart.Ising.InterfaceLaw

/-!
# Interfaces with a very large excess are rare

The spins outside a finite set `C` of sites are those of a ground state `η`, which has no bubbles.
An interface in `C` is compared with the ground state, whose number of plaquettes that touch `C` is
`cost η C ∅`.

* `rim η C`: the plaquettes that touch `C` near a plaquette of the ground state.
* `sum_own_le`: a bound for the number of interfaces.  The plaquettes of an interface that touch `C`
  can be explored from the rim, since an interface has no bubbles.
* `law_le`: the probability of one interface.  All contour weights are positive, so no cluster
  expansion is needed here.
* `lawOf_high_le`: **an interface has `n` plaquettes more than the ground state with probability at
  most `exp (c * #(rim η C) - (β - c) * n)`**, where `c` depends on the dimension only.
* `card_rim_le`: for the flat ground state the rim has at most `8 * (k + 1)` plaquettes for each
  cell of the base.  So the bound does not depend on the height of `C`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.TrueLaw

open Contours LinkedSets

variable {d : ℕ} {η : Site d → ZMod 2} {C U V : Finset (Site d)} {β : ℝ}

/-! ## 1. The plaquettes of an interface can be explored from the rim -/

section Rim

/-- The plaquettes of the configuration that touch `C`; their number is `cost η C U`. -/
def own (η : Site d → ZMod 2) (C U : Finset (Site d)) : Finset (Bond d) :=
  (touching C).filter fun b ↦ bd (spins η U) b ≠ 0

theorem mem_own {b : Bond d} : b ∈ own η C U ↔ b ∈ touching C ∧ bd (spins η U) b ≠ 0 :=
  Finset.mem_filter

open scoped Classical in
/-- The plaquettes that touch `C` near a plaquette of the ground state. -/
noncomputable def rim (η : Site d → ZMod 2) (C : Finset (Site d)) : Finset (Bond d) :=
  (touching C).filter fun b ↦ ∃ b' ∈ near b, bd η b' ≠ 0

theorem mem_rim {b : Bond d} : b ∈ rim η C ↔ b ∈ touching C ∧ ∃ b' ∈ near b, bd η b' ≠ 0 :=
  Finset.mem_filter

theorem spins_empty (η : Site d → ZMod 2) : spins η ∅ = η := by
  funext x
  unfold spins
  rw [ind_of_notMem (Finset.notMem_empty x), add_zero]

theorem bd_spins_outside (hU : U ⊆ C) {b : Bond d} (hb : b ∉ touching C) :
    bd (spins η U) b = bd η b := by
  have h : b ∉ bdry U := fun h ↦
    hb (mem_touching.2 ((mem_or_mem h).imp (fun h' ↦ hU h') fun h' ↦ hU h'))
  rw [bd_spins, ind_of_notMem h, add_zero]

/-- **An interface can be explored from the rim.** -/
theorem reached_own (hU : U ⊆ C) (h : NoBubble (bd (spins η U))) :
    Reached near (rim η C) (own η C U) := by
  intro B hB hne
  by_contra hcon
  rw [not_or] at hcon
  refine hne.ne_empty (h B fun a ha ↦ ⟨(mem_own.1 (hB ha)).2, fun b hb hbB ↦ ?_⟩)
  by_contra hb'
  by_cases hbC : b ∈ touching C
  · exact hcon.2 ⟨b, Finset.mem_sdiff.2 ⟨mem_own.2 ⟨hbC, hb'⟩, hbB⟩, a, ha, near_symm a b hb⟩
  · rw [bd_spins_outside hU hbC] at hb'
    exact hcon.1 ⟨a, ha, mem_rim.2 ⟨(mem_own.1 (hB ha)).1, b, hb, hb'⟩⟩

theorem eq_of_ne_zero_iff : ∀ s t : ZMod 2, (s ≠ 0 ↔ t ≠ 0) → s = t := by decide

/-- The plaquettes that touch `C` determine the configuration. -/
theorem own_injective (hd : 1 ≤ d) (hU : U ⊆ C) (hV : V ⊆ C) (h : own η C U = own η C V) :
    U = V := by
  refine bdry_injective hd (ext_ind fun b ↦ ?_)
  have h₁ : bd (spins η U) b = bd (spins η V) b := by
    by_cases hb : b ∈ touching C
    · have h₂ : b ∈ own η C U ↔ b ∈ own η C V := by rw [h]
      rw [mem_own, mem_own] at h₂
      exact eq_of_ne_zero_iff _ _
        ⟨fun h' ↦ (h₂.1 ⟨hb, h'⟩).2, fun h' ↦ (h₂.2 ⟨hb, h'⟩).2⟩
    · rw [bd_spins_outside hU hb, bd_spins_outside hV hb]
  rw [bd_spins, bd_spins] at h₁
  exact add_left_cancel h₁

/-- **The number of interfaces**, as a sum with the weight `exp (-(8 * d))` for each plaquette. -/
theorem sum_own_le (hd : 2 ≤ d) :
    ∑ U ∈ interfaces η C, Real.exp (-(8 * (d : ℝ))) ^ cost η C U ≤ 2 ^ (rim η C).card := by
  classical
  have hx : 0 ≤ Real.exp (-(8 * (d : ℝ))) := (Real.exp_pos _).le
  have h := sum_reached_le (nb := near) (x := Real.exp (-(8 * (d : ℝ)))) (y := 1) (Δ := 8 * d) hx
    zero_le_one (by rw [one_add_one_eq_two]; exact exp_entropy_le d) card_near_le (touching C)
    (rim η C)
  rw [one_add_one_eq_two] at h
  refine le_trans ?_ h
  have hinj : Set.InjOn (own η C) (interfaces η C) := fun U hU V hV e ↦
    own_injective (one_le_two.trans hd) (mem_interfaces.1 (Finset.mem_coe.1 hU)).1
      (mem_interfaces.1 (Finset.mem_coe.1 hV)).1 e
  have h₁ : ∑ U ∈ interfaces η C, Real.exp (-(8 * (d : ℝ))) ^ cost η C U =
      ∑ A ∈ (interfaces η C).image (own η C), Real.exp (-(8 * (d : ℝ))) ^ A.card :=
    (Finset.sum_image (f := fun A : Finset (Bond d) ↦ Real.exp (-(8 * (d : ℝ))) ^ A.card)
      hinj).symm
  rw [h₁]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦ pow_nonneg hx _
  obtain ⟨U, hU, e⟩ := Finset.mem_image.1 hA
  have hU' := mem_interfaces.1 hU
  rw [← e]
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
    reached_own hU'.1 hU'.2⟩

/-- The plaquettes of the ground state that touch `C` belong to the rim. -/
theorem cost_empty_le (hd : 2 ≤ d) : cost η C ∅ ≤ (rim η C).card := by
  refine Finset.card_le_card fun b hb ↦ ?_
  have hb' := Finset.mem_filter.1 hb
  rw [spins_empty] at hb'
  exact mem_rim.2 ⟨hb'.1, b, near_refl hd b, hb'.2⟩

end Rim

/-! ## 2. The probability of one interface -/

section One

open scoped Classical in
/-- Leaving out the contours near the ground state changes the partition function of the contours by
a factor of at most `exp #(rim η C)`. -/
theorem Z_le_exp_rim (η : Site d → ZMod 2) (C : Finset (Site d)) (hβ : 8 * (d : ℝ) ≤ β) :
    PolymerGas.Z Touch (fun Γ : Finset (Bond d) ↦ Real.exp (-β * Γ.card)) (contours C) ≤
      PolymerGas.Z Touch (fun Γ : Finset (Bond d) ↦ Real.exp (-β * Γ.card))
        ((contours C).filter fun Γ ↦ Far (bd η) Γ) * Real.exp ((rim η C).card : ℝ) := by
  obtain ⟨w, hw⟩ : ∃ w : Finset (Bond d) → ℝ, w = fun Γ ↦ Real.exp (-β * Γ.card) := ⟨_, rfl⟩
  have hw₀ : ∀ Γ, 0 ≤ w Γ := fun Γ ↦ by
    rw [hw]
    exact (Real.exp_pos _).le
  obtain ⟨R, hR⟩ : ∃ R, R = (contours C).filter fun Γ ↦ ¬ Far (bd η) Γ := ⟨_, rfl⟩
  have hR' : ∀ Γ, Γ ∈ R ↔ Γ ∈ contours C ∧ ¬ Far (bd η) Γ := fun Γ ↦ by
    rw [hR, Finset.mem_filter]
  rw [← hw]
  have h₁ := PolymerGas.Z_le (inc := Touch) (w := w) touch_symm hw₀ (contours C) R
  have h₂ : contours C \ R = (contours C).filter fun Γ ↦ Far (bd η) Γ := by
    refine Finset.ext fun Γ ↦ ?_
    rw [Finset.mem_sdiff, hR', Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1, not_not.1 fun h' ↦ h.2 ⟨h.1, h'⟩⟩, fun h ↦ ⟨h.1, fun h' ↦ h'.2 h.2⟩⟩
  have h₃ : ∏ Γ ∈ R, (1 + w Γ) ≤ Real.exp (∑ Γ ∈ R, w Γ) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun Γ _ ↦ add_nonneg zero_le_one (hw₀ Γ)) fun Γ _ ↦ ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h₄ : ∑ Γ ∈ R, w Γ ≤ (rim η C).card := by
    refine le_trans (Finset.sum_le_sum fun Γ _ ↦ ?_)
      (sum_meeting_le (Λ := C) (rim η C) (S := R) (fun Γ h ↦ ((hR' Γ).1 h).1) fun Γ h ↦ ?_)
    · rw [hw, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have h₅ := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg Γ.card : (0 : ℝ) ≤ Γ.card)
      linarith
    · obtain ⟨hΓ, hnot⟩ := (hR' Γ).1 h
      by_contra hcon
      refine hnot fun a ha b hb ↦ ?_
      by_contra hb'
      exact hcon ⟨a, mem_rim.2
        ⟨contour_subset_touching (Finset.Subset.refl C) hΓ ha, b, hb, hb'⟩, ha⟩
  rw [h₂] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left (h₃.trans (Real.exp_le_exp.2 h₄)) ?_)
  exact zero_le_one.trans (PolymerGas.one_le_Z hw₀ _)

/-- **The probability of one interface**, compared with the ground state. -/
theorem law_le (hd : 2 ≤ d) (hC : Escapes η C) (hη : NoBubble (bd η)) (hβ : 8 * (d : ℝ) ≤ β)
    (U : Finset (Site d)) :
    law η C C β U ≤
      Real.exp ((rim η C).card - β * ((cost η C U : ℝ) - (cost η C ∅ : ℝ))) := by
  classical
  have h₀ : (∅ : Finset (Site d)) ∈ interfaces η C := by
    refine mem_interfaces.2 ⟨Finset.empty_subset C, ?_⟩
    rw [spins_empty]
    exact hη
  have h₁ : mass η C C β ∅ ≤ total η C C β := by
    rw [total_eq hd hC C β]
    exact Finset.single_le_sum (f := mass η C C β) (fun V _ ↦ mass_nonneg η C C β V) h₀
  have hw₀ : ∀ Γ : Finset (Bond d), 0 ≤ Real.exp (-β * Γ.card) := fun Γ ↦ (Real.exp_pos _).le
  have h₂ : mass η C C β U ≤
      Real.exp ((rim η C).card - β * ((cost η C U : ℝ) - (cost η C ∅ : ℝ))) *
        mass η C C β ∅ := by
    rw [mass_eq hd hC (Finset.Subset.refl C), mass_eq hd hC (Finset.Subset.refl C), spins_empty]
    have h₃ := (PolymerGas.Z_mono (inc := Touch) hw₀ (Finset.filter_subset
      (fun Γ ↦ Far (bd (spins η U)) Γ) (contours C))).trans (Z_le_exp_rim η C hβ)
    have h₄ : weight η C β U =
        Real.exp (-β * ((cost η C U : ℝ) - (cost η C ∅ : ℝ))) * weight η C β ∅ := by
      unfold weight
      rw [← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    have h₅ : Real.exp ((rim η C).card - β * ((cost η C U : ℝ) - (cost η C ∅ : ℝ))) =
        Real.exp (-β * ((cost η C U : ℝ) - (cost η C ∅ : ℝ))) *
          Real.exp ((rim η C).card : ℝ) := by
      rw [← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    refine (mul_le_mul_of_nonneg_left h₃ (weight_pos η C β U).le).trans (le_of_eq ?_)
    rw [h₄, h₅]
    ring
  unfold law
  rw [div_le_iff₀ (total_pos η C C β)]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)

end One

/-! ## 3. A large excess is rare -/

section High

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h₁ : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ zero_le_two h₁ n
    _ = Real.exp n := by rw [← Real.exp_natCast_mul, mul_one]

/-- The interfaces in the class `B`, as a finite set. -/
theorem exists_lawOf (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ)
    (B : Finset (Site d) → Prop) : ∃ S ⊆ interfaces η Λ,
      (∀ U, U ∈ S ↔ U ∈ interfaces η Λ ∧ B U) ∧ lawOf η C Λ β B = ∑ U ∈ S, law η C Λ β U := by
  classical
  exact ⟨(interfaces η Λ).filter B, Finset.filter_subset _ _, fun _ ↦ Finset.mem_filter, rfl⟩

/-- **Interfaces with a very large excess are rare.** -/
theorem lawOf_high_le (hd : 2 ≤ d) (hC : Escapes η C) (hη : NoBubble (bd η))
    (hβ : 8 * (d : ℝ) ≤ β) (n : ℕ) :
    lawOf η C C β (fun U ↦ cost η C ∅ + n ≤ cost η C U) ≤
      Real.exp ((8 * (d : ℝ) + 2) * (rim η C).card - (β - 8 * (d : ℝ)) * n) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K =
      Real.exp ((8 * (d : ℝ) + 1) * (rim η C).card - (β - 8 * (d : ℝ)) * n) := ⟨_, rfl⟩
  have hK₀ : 0 ≤ K := by
    rw [hK]
    exact (Real.exp_pos _).le
  have hx : 0 ≤ Real.exp (-(8 * (d : ℝ))) := (Real.exp_pos _).le
  have h₂ : (cost η C ∅ : ℝ) ≤ (rim η C).card := by
    exact_mod_cast cost_empty_le (η := η) (C := C) hd
  have h₄ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (by norm_num) (Nat.cast_nonneg d) : (0 : ℝ) ≤ 8 * (d : ℝ))
  have key : ∀ U : Finset (Site d), cost η C ∅ + n ≤ cost η C U →
      law η C C β U ≤ K * Real.exp (-(8 * (d : ℝ))) ^ cost η C U := by
    intro U hU
    have h₁ : (cost η C ∅ : ℝ) + n ≤ cost η C U := by exact_mod_cast hU
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hβ)
    refine (law_le hd hC hη hβ U).trans ?_
    rw [hK, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith
  have h₅ : ∀ S ⊆ interfaces η C, ∑ U ∈ S, Real.exp (-(8 * (d : ℝ))) ^ cost η C U ≤
      Real.exp ((rim η C).card : ℝ) := fun S hS ↦
    (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ pow_nonneg hx _).trans
      ((sum_own_le hd).trans (two_pow_le_exp _))
  obtain ⟨S, hS, hmem, e⟩ := exists_lawOf η C C β fun U ↦ cost η C ∅ + n ≤ cost η C U
  rw [e]
  refine (Finset.sum_le_sum fun U hU ↦ key U ((hmem U).1 hU).2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h₅ S hS) hK₀).trans (le_of_eq ?_)
  rw [hK, ← Real.exp_add]
  refine congrArg Real.exp ?_
  ring

end High

/-! ## 4. The rim of the flat ground state -/

section Flat

open ColdIsing.Walls

variable {k : ℕ}

theorem card_touching_le (V : Finset (Site d)) : (touching V).card ≤ V.card * (d * 2) := by
  unfold touching
  refine Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ ?_
  refine (Finset.card_biUnion_le_card_mul _ _ 2 fun i _ ↦ Finset.card_le_two).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin]

/-- The plaquettes of the flat ground state are the horizontal ones at the level. -/
theorem height_of_flat {b : Bond (k + 1)}
    (hb : bd (Columns.ground (0 : Cell k → ℤ)) b ≠ 0) : b.1 0 = -1 := by
  have h01 : ∀ (x : Cell k) (z : ℤ), flat ((0 : Cell k → ℤ) x) z = 0 ∨
      flat ((0 : Cell k → ℤ) x) z = 1 := fun x ↦ (Columns.isColumn_flat _).zero_or_one
  have h₁ : Columns.plaq b ∈ surface fun x : Cell k ↦ flat ((0 : Cell k → ℤ) x) :=
    (Columns.mem_surface_iff (a := fun x : Cell k ↦ flat ((0 : Cell k → ℤ) x)) h01 b).2 hb
  obtain ⟨p, hp⟩ : ∃ p, p = Columns.plaq b := ⟨_, rfl⟩
  have h₂ : b = Columns.bond p := by rw [hp, Columns.bond_plaq]
  rw [← hp] at h₁
  rw [h₂]
  cases p with
  | hor x z =>
    have h₃ : z = 0 := Columns.eq_of_hor_mem
      (a := fun x : Cell k ↦ flat ((0 : Cell k → ℤ) x)) (h := 0) rfl h₁
    rw [h₃]
    rfl
  | ver x i z =>
    have h₃ : flat ((0 : Cell k → ℤ) x) z ≠ flat ((0 : Cell k → ℤ) (x + dir i)) z := h₁
    exact absurd rfl h₃

/-- **The rim of the flat ground state** has a bounded number of plaquettes for each cell of the
base `B`, whatever the height of `C` is. -/
theorem card_rim_le {C : Finset (Site (k + 1))} {B : Finset (Cell k)}
    (hB : ∀ x z, Columns.site x z ∈ C → x ∈ B) :
    (rim (Columns.ground (0 : Cell k → ℤ)) C).card ≤ 8 * (k + 1) * B.card := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Finset (Site (k + 1)),
      V = (B ×ˢ Finset.Icc (-2 : ℤ) 1).image fun p ↦ Columns.site p.1 p.2 := ⟨_, rfl⟩
  have hcard : V.card ≤ B.card * 4 := by
    rw [hV]
    have h₄ : (Finset.Icc (-2 : ℤ) 1).card = 4 := (Int.card_Icc _ _).trans rfl
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, h₄]
  have hmem : ∀ y : Site (k + 1), y ∈ C → -2 ≤ y 0 → y 0 ≤ 1 → y ∈ V := by
    intro y hy h₁ h₂
    obtain ⟨x, z, e⟩ := Columns.exists_site y
    rw [e] at hy h₁ h₂ ⊢
    rw [hV]
    exact Finset.mem_image.2
      ⟨(x, z), Finset.mem_product.2 ⟨hB x z hy, Finset.mem_Icc.2 ⟨h₁, h₂⟩⟩, rfl⟩
  have hsub : rim (Columns.ground (0 : Cell k → ℤ)) C ⊆ touching V := by
    intro b hb
    obtain ⟨hbC, b', hb', hne⟩ := mem_rim.1 hb
    have h₁ := height_of_flat hne
    have h₂ := height_near 0 hb'
    have h₃ := height_near 0 (near_symm b b' hb')
    have h₄ := single_bounds b.2 (0 : Fin (k + 1))
    refine mem_touching.2 ((mem_touching.1 hbC).imp (fun h ↦ ?_) fun h ↦ ?_)
    · exact hmem _ h (by omega) (by omega)
    · have h₅ : (b.1 + (Pi.single b.2 1 : Site (k + 1))) 0 =
          b.1 0 + (Pi.single b.2 1 : Site (k + 1)) 0 := rfl
      exact hmem _ h (by omega) (by omega)
  calc (rim (Columns.ground (0 : Cell k → ℤ)) C).card ≤ (touching V).card :=
        Finset.card_le_card hsub
    _ ≤ V.card * ((k + 1) * 2) := card_touching_le V
    _ ≤ B.card * 4 * ((k + 1) * 2) := Nat.mul_le_mul_right _ hcard
    _ = 8 * (k + 1) * B.card := by ring

end Flat

end ColdIsing.TrueLaw
