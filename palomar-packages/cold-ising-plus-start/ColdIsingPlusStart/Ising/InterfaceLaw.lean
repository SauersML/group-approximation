/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Crossing

/-!
# The law of the interface, and long contours

The spins outside a finite set `Λ` of sites are those of the boundary condition `η`, and `Λ` lies in
a finite set `C`, for instance a long cylinder.  A configuration is an interface `U` together with
contours `∂V` far from it.

* `mass η C Λ β U`: the weight of all configurations with the interface `U`; `law` is its share.
* `lawOf η C Λ β B`: the probability that the interface is in the class `B`.
* `prob η C Λ β E`: the probability of the event `E` for the whole configuration.
* `sum_law_le_prob`, `prob_le_sum_law`: from events of the interface to events of the configuration
  and back, up to configurations with a long contour through a given height.
* `sum_long_le`: these are rare, uniformly in the interface and, if the heights are measured along
  the axis of the cylinder, in the height of the cylinder.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.TrueLaw

open Contours LinkedSets

variable {d : ℕ}

/-! ## 1. The laws -/

section Laws

/-- The weight of the configuration that differs from `η` in `W`. -/
noncomputable def weight (η : Site d → ZMod 2) (C : Finset (Site d)) (β : ℝ)
    (W : Finset (Site d)) : ℝ :=
  Real.exp (-β * cost η C W)

open scoped Classical in
/-- The interfaces in `Λ`: the configurations without bubbles. -/
noncomputable def interfaces (η : Site d → ZMod 2) (Λ : Finset (Site d)) :
    Finset (Finset (Site d)) :=
  Λ.powerset.filter fun U ↦ NoBubble (bd (spins η U))

open scoped Classical in
/-- The sets of sites in `Λ` whose boundary is far from the interface `U`. -/
noncomputable def bubbles (η : Site d → ZMod 2) (Λ U : Finset (Site d)) :
    Finset (Finset (Site d)) :=
  Λ.powerset.filter fun V ↦ Far (bd (spins η U)) (bdry V)

/-- The weight of all configurations in `Λ` with the interface `U`. -/
noncomputable def mass (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ)
    (U : Finset (Site d)) : ℝ :=
  ∑ V ∈ bubbles η Λ U, weight η C β (symmDiff U V)

/-- The weight of all configurations in `Λ`. -/
noncomputable def total (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ) : ℝ :=
  ∑ W ∈ Λ.powerset, weight η C β W

/-- The probability of the interface `U`. -/
noncomputable def law (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ)
    (U : Finset (Site d)) : ℝ :=
  mass η C Λ β U / total η C Λ β

open scoped Classical in
/-- The probability that the interface is in the class `B`. -/
noncomputable def lawOf (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ)
    (B : Finset (Site d) → Prop) : ℝ :=
  ∑ U ∈ (interfaces η Λ).filter B, law η C Λ β U

open scoped Classical in
/-- The probability of the event `E`. -/
noncomputable def prob (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ)
    (E : Finset (Site d) → Prop) : ℝ :=
  (∑ W ∈ Λ.powerset.filter E, weight η C β W) / total η C Λ β

variable {η : Site d → ZMod 2} {C Λ U V : Finset (Site d)} {β : ℝ}

open scoped Classical in
theorem mem_interfaces : U ∈ interfaces η Λ ↔ U ⊆ Λ ∧ NoBubble (bd (spins η U)) := by
  unfold interfaces
  rw [Finset.mem_filter, Finset.mem_powerset]

open scoped Classical in
theorem mem_bubbles : V ∈ bubbles η Λ U ↔ V ⊆ Λ ∧ Far (bd (spins η U)) (bdry V) := by
  unfold bubbles
  rw [Finset.mem_filter, Finset.mem_powerset]

theorem weight_pos (η : Site d → ZMod 2) (C : Finset (Site d)) (β : ℝ) (W : Finset (Site d)) :
    0 < weight η C β W :=
  Real.exp_pos _

theorem total_pos (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ) : 0 < total η C Λ β :=
  Finset.sum_pos (fun W _ ↦ weight_pos η C β W) ⟨∅, Finset.empty_mem_powerset Λ⟩

theorem mass_nonneg (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ) (U : Finset (Site d)) :
    0 ≤ mass η C Λ β U :=
  Finset.sum_nonneg fun _ _ ↦ (weight_pos η C β _).le

theorem law_nonneg (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ) (U : Finset (Site d)) :
    0 ≤ law η C Λ β U :=
  div_nonneg (mass_nonneg η C Λ β U) (total_pos η C Λ β).le

theorem lawOf_mono {B B' : Finset (Site d) → Prop} (h : ∀ U ∈ interfaces η Λ, B U → B' U) :
    lawOf η C Λ β B ≤ lawOf η C Λ β B' := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun U hU ↦ ?_) fun U _ _ ↦ law_nonneg η C Λ β U
  have hU' := Finset.mem_filter.1 hU
  exact Finset.mem_filter.2 ⟨hU'.1, h U hU'.1 hU'.2⟩

theorem lawOf_or_le (B B' : Finset (Site d) → Prop) :
    lawOf η C Λ β (fun U ↦ B U ∨ B' U) ≤ lawOf η C Λ β B + lawOf η C Λ β B' := by
  classical
  unfold lawOf
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun U _ ↦ ?_
  have h := law_nonneg η C Λ β U
  by_cases h₁ : B U <;> by_cases h₂ : B' U <;> simp [h₁, h₂, h]

/-- A sum over all configurations is a sum over the interfaces and the contours far from them. -/
theorem sum_configurations (hd : 2 ≤ d) (hΛ : Escapes η Λ) (F : Finset (Site d) → ℝ) :
    ∑ W ∈ Λ.powerset, F W =
      ∑ U ∈ interfaces η Λ, ∑ V ∈ bubbles η Λ U, F (symmDiff U V) :=
  sum_split hd hΛ F

theorem total_eq (hd : 2 ≤ d) (hΛ : Escapes η Λ) (C : Finset (Site d)) (β : ℝ) :
    total η C Λ β = ∑ U ∈ interfaces η Λ, mass η C Λ β U :=
  sum_configurations hd hΛ (weight η C β)

/-- The probabilities of the interfaces add up to one. -/
theorem sum_law (hd : 2 ≤ d) (hΛ : Escapes η Λ) (C : Finset (Site d)) (β : ℝ) :
    ∑ U ∈ interfaces η Λ, law η C Λ β U = 1 := by
  unfold law
  rw [← Finset.sum_div, ← total_eq hd hΛ C β, div_self (total_pos η C Λ β).ne']

theorem weight_symmDiff (hd : 2 ≤ d) (hV : V ⊆ C) (h : Far (bd (spins η U)) (bdry V)) (β : ℝ) :
    weight η C β (symmDiff U V) = weight η C β U * Real.exp (-β * (bdry V).card) := by
  unfold weight
  rw [cost_symmDiff hd hV h, Nat.cast_add, mul_add, Real.exp_add]

open scoped Classical in
/-- The weight of an interface is its own weight times the partition function of the contours far
from it. -/
theorem mass_eq (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛC : Λ ⊆ C) (β : ℝ) (U : Finset (Site d)) :
    mass η C Λ β U = weight η C β U *
      PolymerGas.Z Touch (fun Γ : Finset (Bond d) ↦ Real.exp (-β * Γ.card))
        ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ) := by
  unfold mass
  rw [← sum_far hd hΛ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  have hV' := mem_bubbles.1 hV
  exact weight_symmDiff hd (hV'.1.trans hΛC) hV'.2 β

open scoped Classical in
/-- If all configurations whose interface is in the class `B` belong to the event `E`, then `B` is
at most as likely as `E`. -/
theorem sum_law_le_prob (hd : 2 ≤ d) (hΛ : Escapes η Λ) (C : Finset (Site d)) (β : ℝ)
    {B E : Finset (Site d) → Prop}
    (h : ∀ U ∈ interfaces η Λ, B U → ∀ V ∈ bubbles η Λ U, E (symmDiff U V)) :
    lawOf η C Λ β B ≤ prob η C Λ β E := by
  unfold lawOf law prob
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (total_pos η C Λ β).le
  rw [Finset.sum_filter, Finset.sum_filter,
    sum_configurations hd hΛ fun W ↦ if E W then weight η C β W else 0]
  refine Finset.sum_le_sum fun U hU ↦ ?_
  by_cases hB : B U
  · rw [ite_eq_left hB]
    exact Finset.sum_le_sum fun V hV ↦ (ite_eq_left (h U hU hB V hV)).ge
  · rw [ite_eq_right hB]
    refine Finset.sum_nonneg fun V _ ↦ ?_
    split_ifs
    · exact (weight_pos η C β _).le
    · exact le_rfl

end Laws

/-! ## 2. Long contours are rare -/

section Long

/-- The plaquettes of height `s` that touch `C`. -/
def layer (k : Fin d) (C : Finset (Site d)) (s : ℤ) : Finset (Bond d) :=
  (touching C).filter fun b ↦ b.1 k = s

variable {η : Site d → ZMod 2} {C Λ U : Finset (Site d)} {β : ℝ}

open scoped Classical in
/-- **A given contour is present with probability at most `exp (-β * #Γ)`**, for each interface. -/
theorem sum_with_contour (hd : 2 ≤ d) (hΛC : Λ ⊆ C) (β : ℝ) (U : Finset (Site d))
    {Γ : Finset (Bond d)} (hΓ : Γ ∈ contours Λ) :
    ∑ V ∈ (bubbles η Λ U).filter (fun V ↦ Γ ∈ parts near (bdry V)), weight η C β (symmDiff U V) ≤
      Real.exp (-β * Γ.card) * mass η C Λ β U := by
  obtain ⟨⟨W, hWΛ, hW⟩, _⟩ := mem_contours.1 hΓ
  have key : ∀ V ∈ (bubbles η Λ U).filter (fun V ↦ Γ ∈ parts near (bdry V)),
      symmDiff V W ∈ bubbles η Λ U ∧ weight η C β (symmDiff U V) =
        Real.exp (-β * Γ.card) * weight η C β (symmDiff U (symmDiff V W)) := by
    intro V hV
    have hV₁ := Finset.mem_filter.1 hV
    have hV₂ := mem_bubbles.1 hV₁.1
    have hsub : Γ ⊆ bdry V := (mem_parts.1 hV₁.2).1
    have hb : bdry (symmDiff V W) = bdry V \ Γ := by
      rw [bdry_symmDiff, hW]
      refine Finset.ext fun b ↦ ?_
      rw [Finset.mem_symmDiff, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim id fun h' ↦ absurd (hsub h'.1) h'.2, Or.inl⟩
    have hVW : symmDiff V W ⊆ Λ := by
      intro x hx
      rcases Finset.mem_symmDiff.1 hx with h | h
      · exact hV₂.1 h.1
      · exact hWΛ h.1
    have hfar : Far (bd (spins η U)) (bdry (symmDiff V W)) := by
      intro a ha
      rw [hb] at ha
      exact hV₂.2 a (Finset.mem_sdiff.1 ha).1
    refine ⟨mem_bubbles.2 ⟨hVW, hfar⟩, ?_⟩
    have hcard : (bdry V).card = (bdry V \ Γ).card + Γ.card :=
      (Finset.card_sdiff_add_card_eq_card hsub).symm
    rw [weight_symmDiff hd (hV₂.1.trans hΛC) hV₂.2, weight_symmDiff hd (hVW.trans hΛC) hfar, hb,
      hcard, Nat.cast_add, mul_add, Real.exp_add]
    ring
  have hinj : Set.InjOn (fun V : Finset (Site d) ↦ symmDiff V W)
      ((bubbles η Λ U).filter (fun V ↦ Γ ∈ parts near (bdry V))) := by
    intro V _ V' _ e
    have e' : symmDiff V W = symmDiff V' W := e
    rw [← symmDiff_twice V W, e', symmDiff_twice]
  unfold mass
  rw [Finset.mul_sum, Finset.sum_congr rfl fun V hV ↦ (key V hV).2,
    ← Finset.sum_image (f := fun V ↦ Real.exp (-β * Γ.card) * weight η C β (symmDiff U V)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun V' hV' ↦ ?_) fun _ _ _ ↦
    mul_nonneg (Real.exp_pos _).le (weight_pos η C β _).le
  obtain ⟨V, hV, e⟩ := Finset.mem_image.1 hV'
  rw [← e]
  exact (key V hV).1

theorem contour_subset_touching (hΛC : Λ ⊆ C) {Γ : Finset (Bond d)} (hΓ : Γ ∈ contours Λ) :
    Γ ⊆ touching C := by
  intro b hb
  obtain ⟨⟨W, hWΛ, hW⟩, _⟩ := mem_contours.1 hΓ
  rw [← hW] at hb
  exact mem_touching.2 ((mem_or_mem hb).imp (fun h ↦ hΛC (hWΛ h)) fun h ↦ hΛC (hWΛ h))

/-- A weight of `exp (-(8 * d))` for each plaquette pays for the number of linked sets. -/
theorem exp_entropy_le (d : ℕ) : Real.exp (-(8 * (d : ℝ))) * 2 ^ (8 * d) ≤ 1 := by
  have h₁ : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h₂ : (2 : ℝ) ^ (8 * d) ≤ Real.exp (8 * (d : ℝ)) := by
    calc (2 : ℝ) ^ (8 * d) ≤ Real.exp 1 ^ (8 * d) := pow_le_pow_left₀ zero_le_two h₁ _
      _ = Real.exp (8 * (d : ℝ)) := by
        rw [← Real.exp_natCast_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  calc Real.exp (-(8 * (d : ℝ))) * 2 ^ (8 * d)
      ≤ Real.exp (-(8 * (d : ℝ))) * Real.exp (8 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **Contours that meet a set `N` of plaquettes.**  The sum of `exp (-(8 * d) * #Γ)` over them is
at most the number of elements of `N`. -/
theorem sum_meeting_le (N : Finset (Bond d))
    {S : Finset (Finset (Bond d))} (hS : ∀ Γ ∈ S, Γ ∈ contours Λ) (hN : ∀ Γ ∈ S, ∃ b ∈ N, b ∈ Γ) :
    ∑ Γ ∈ S, Real.exp (-(8 * (d : ℝ))) ^ Γ.card ≤ N.card := by
  classical
  have hx : 0 ≤ Real.exp (-(8 * (d : ℝ))) := (Real.exp_pos _).le
  have hite : ∀ (Γ : Finset (Bond d)) (b : Bond d),
      0 ≤ if b ∈ Γ then Real.exp (-(8 * (d : ℝ))) ^ Γ.card else 0 := by
    intro Γ b
    split_ifs
    · exact pow_nonneg hx _
    · exact le_rfl
  have h₁ : ∀ Γ ∈ S, Real.exp (-(8 * (d : ℝ))) ^ Γ.card ≤
      ∑ b ∈ N, if b ∈ Γ then Real.exp (-(8 * (d : ℝ))) ^ Γ.card else 0 := by
    intro Γ hΓ
    obtain ⟨b, hbN, hb⟩ := hN Γ hΓ
    exact (ite_eq_left hb).ge.trans (Finset.single_le_sum
      (f := fun b ↦ if b ∈ Γ then Real.exp (-(8 * (d : ℝ))) ^ Γ.card else 0)
      (fun b _ ↦ hite Γ b) hbN)
  have h₂ : ∀ b ∈ N, (∑ Γ ∈ S, if b ∈ Γ then Real.exp (-(8 * (d : ℝ))) ^ Γ.card else 0) ≤ 1 := by
    intro b _
    rw [← Finset.sum_filter]
    have h₃ := sum_linked_le (nb := near) (x := Real.exp (-(8 * (d : ℝ)))) (y := 1) (Δ := 8 * d) hx
      zero_le_one (by rw [one_add_one_eq_two]; exact exp_entropy_le d) card_near_le (touching Λ) b
    refine le_trans ?_ h₃
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun Γ hΓ ↦ ?_) fun _ _ _ ↦ pow_nonneg hx _
    have h₄ := Finset.mem_filter.1 hΓ
    have h₅ := hS Γ h₄.1
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (contour_subset_touching (Finset.Subset.refl Λ) h₅), h₄.2, (mem_contours.1 h₅).2.2⟩
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum h₂).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

open scoped Classical in
/-- **The contours with at least `n` plaquettes that pass through the height `s`** have together a
weight of at most `exp (-(β - 8 * d) * n)` for each plaquette of this height. -/
theorem sum_crossing_le (hΛC : Λ ⊆ C) (hβ : 8 * (d : ℝ) ≤ β) (k : Fin d) (s : ℤ) (n : ℕ) :
    ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ (∃ b ∈ Γ, b.1 k = s) ∧ n ≤ Γ.card),
        Real.exp (-β * Γ.card) ≤ (layer k C s).card * Real.exp (-(β - 8 * d) * n) := by
  have h₁ : ∀ Γ ∈ (contours Λ).filter (fun Γ ↦ (∃ b ∈ Γ, b.1 k = s) ∧ n ≤ Γ.card),
      Real.exp (-β * Γ.card) ≤
        Real.exp (-(β - 8 * d) * n) * Real.exp (-(8 * (d : ℝ))) ^ Γ.card := by
    intro Γ hΓ
    have hn : (β - 8 * d) * (n : ℝ) ≤ (β - 8 * d) * (Γ.card : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.mem_filter.1 hΓ).2.2) (sub_nonneg.2 hβ)
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine sum_meeting_le (layer k C s) (fun _ hΓ ↦ (Finset.mem_filter.1 hΓ).1) fun Γ hΓ ↦ ?_
  obtain ⟨hΓ₁, ⟨b, hb, hbs⟩, _⟩ := Finset.mem_filter.1 hΓ
  exact ⟨b, Finset.mem_filter.2 ⟨contour_subset_touching hΛC hΓ₁ hb, hbs⟩, hb⟩

/-- The set of contours of `V` has a contour with at least `n` plaquettes that passes through the
height `s`. -/
def HasLong (k : Fin d) (s : ℤ) (n : ℕ) (V : Finset (Site d)) : Prop :=
  ∃ Γ ∈ parts near (bdry V), (∃ b ∈ Γ, b.1 k = s) ∧ n ≤ Γ.card

open scoped Classical in
/-- **Long contours through a given height are rare**, uniformly in the interface.  If `C` is a
cylinder with the axis `k`, the bound does not depend on its height, either: `C` enters only through
the number of plaquettes at the height `s`. -/
theorem sum_long_le (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛC : Λ ⊆ C) (hβ : 8 * (d : ℝ) ≤ β)
    (k : Fin d) (s : ℤ) (n : ℕ)
    (U : Finset (Site d)) :
    ∑ V ∈ (bubbles η Λ U).filter (HasLong k s n), weight η C β (symmDiff U V) ≤
      (layer k C s).card * Real.exp (-(β - 8 * d) * n) * mass η C Λ β U := by
  have hw : ∀ V, 0 ≤ weight η C β (symmDiff U V) := fun V ↦ (weight_pos η C β _).le
  have hite : ∀ (Γ : Finset (Bond d)) (V : Finset (Site d)),
      0 ≤ if Γ ∈ parts near (bdry V) then weight η C β (symmDiff U V) else 0 := by
    intro Γ V
    split_ifs
    · exact hw V
    · exact le_rfl
  calc ∑ V ∈ (bubbles η Λ U).filter (HasLong k s n), weight η C β (symmDiff U V)
      ≤ ∑ V ∈ (bubbles η Λ U).filter (HasLong k s n),
          ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ (∃ b ∈ Γ, b.1 k = s) ∧ n ≤ Γ.card),
            if Γ ∈ parts near (bdry V) then weight η C β (symmDiff U V) else 0 := by
        refine Finset.sum_le_sum fun V hV ↦ ?_
        have hV₁ := Finset.mem_filter.1 hV
        obtain ⟨Γ, hΓ, hΓ'⟩ := hV₁.2
        have hmem : Γ ∈ (contours Λ).filter (fun Γ ↦ (∃ b ∈ Γ, b.1 k = s) ∧ n ≤ Γ.card) :=
          Finset.mem_filter.2
            ⟨parts_subset_contours hd hΛ (mem_bubbles.1 hV₁.1).1 hΓ, hΓ'⟩
        refine le_trans (ite_eq_left hΓ).ge (Finset.single_le_sum
          (f := fun Γ ↦ if Γ ∈ parts near (bdry V) then weight η C β (symmDiff U V) else 0)
          (fun Γ _ ↦ hite Γ V) hmem)
    _ ≤ ∑ V ∈ bubbles η Λ U,
          ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ (∃ b ∈ Γ, b.1 k = s) ∧ n ≤ Γ.card),
            if Γ ∈ parts near (bdry V) then weight η C β (symmDiff U V) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun V _ _ ↦
          Finset.sum_nonneg fun Γ _ ↦ hite Γ V
    _ = ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ (∃ b ∈ Γ, b.1 k = s) ∧ n ≤ Γ.card),
          ∑ V ∈ (bubbles η Λ U).filter (fun V ↦ Γ ∈ parts near (bdry V)),
            weight η C β (symmDiff U V) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Γ _ ↦ (Finset.sum_filter _ _).symm
    _ ≤ ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ (∃ b ∈ Γ, b.1 k = s) ∧ n ≤ Γ.card),
          Real.exp (-β * Γ.card) * mass η C Λ β U :=
        Finset.sum_le_sum fun _ hΓ ↦
          sum_with_contour hd hΛC β U (Finset.mem_filter.1 hΓ).1
    _ ≤ (layer k C s).card * Real.exp (-(β - 8 * d) * n) * mass η C Λ β U := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_crossing_le hΛC hβ k s n)
          (mass_nonneg η C Λ β U)

open scoped Classical in
/-- If each configuration of the event `E` has a long contour through the height `s`, unless its
interface is in the class `B`, then `E` is hardly more likely than `B`. -/
theorem prob_le_sum_law (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛC : Λ ⊆ C) (hβ : 8 * (d : ℝ) ≤ β)
    (k : Fin d) (s : ℤ) (n : ℕ)
    {B E : Finset (Site d) → Prop}
    (h : ∀ U ∈ interfaces η Λ, ¬ B U → ∀ V ∈ bubbles η Λ U, E (symmDiff U V) → HasLong k s n V) :
    prob η C Λ β E ≤ lawOf η C Λ β B + (layer k C s).card * Real.exp (-(β - 8 * d) * n) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (layer k C s).card * Real.exp (-(β - 8 * d) * n) := ⟨_, rfl⟩
  have hR₀ : 0 ≤ R := by
    rw [hR]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hT := total_pos η C Λ β
  have hw : ∀ W, 0 ≤ weight η C β W := fun W ↦ (weight_pos η C β W).le
  rw [← hR]
  unfold lawOf law prob
  rw [← Finset.sum_div, div_le_iff₀ hT, add_mul, div_mul_cancel₀ _ hT.ne', Finset.sum_filter,
    Finset.sum_filter, sum_configurations hd hΛ fun W ↦ if E W then weight η C β W else 0,
    total_eq hd hΛ C β, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun U hU ↦ ?_
  have hm := mass_nonneg η C Λ β U
  by_cases hB : B U
  · rw [ite_eq_left hB]
    have h₁ : ∑ V ∈ bubbles η Λ U,
        (if E (symmDiff U V) then weight η C β (symmDiff U V) else 0) ≤ mass η C Λ β U := by
      refine Finset.sum_le_sum fun V _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hw _
    exact h₁.trans (le_add_of_nonneg_right (mul_nonneg hR₀ hm))
  · rw [ite_eq_right hB, zero_add, ← Finset.sum_filter, hR]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun V hV ↦ ?_) fun _ _ _ ↦ hw _)
      (sum_long_le hd hΛ hΛC hβ k s n U)
    have hV' := Finset.mem_filter.1 hV
    exact Finset.mem_filter.2 ⟨hV'.1, h U hU hB V hV'.1 hV'.2⟩

end Long

end ColdIsing.TrueLaw
