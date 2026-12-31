/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.PlusStart
public import ColdIsingBox.Mixing.Chain

/-!
# Warm steps, and stages without an interface

* `warm_flip`: a change of the frozen spins that changes the number of unequal pairs by at most one.
* `warm_erase`: one site is frozen to plus.
* `relaxes_const`: if all frozen spins agree, and lines lead away, the stage relaxes.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Bond touching Escapes)
open Bubbles (coldFrom)
open ColdIsing.Stages ColdIsing.Spins

namespace ColdIsing.Mixing

noncomputable section

variable {d : ℕ}

/-- **All frozen spins equal.** -/
theorem relaxes_const (hd : 2 ≤ d) {b : ℝ} (hb : coldFrom d ≤ b) {A : Finset (Site d)}
    (c : Bool) (hA : Escapes (fun _ : Site d ↦ (if c then 0 else 1 : ZMod 2)) A) (n : ℕ) :
    Relaxes b ((A.card : ℝ) ^ 2 * Real.exp (3 * b * n))
      (A.card * Real.exp (-(b - coldFrom d) * n)) ⟨A, fun _ ↦ c⟩ := by
  have h2z : ∀ z : ZMod 2, z + z = 0 := by decide
  have hη : ∀ e : Bond d, Contours.bd (fun _ : Site d ↦ (if c then 0 else 1 : ZMod 2)) e = 0 :=
    fun _ ↦ h2z _
  have h : ColdIsing.Frame.Relaxes b (fun _ : Site d ↦ (if c then 0 else 1 : ZMod 2)) A
      ((A.card : ℝ) ^ 2 * Real.exp (3 * b * n)) (A.card * Real.exp (-(b - coldFrom d) * n)) := by
    intro f x y hf
    have h1 := Bubbles.variance_le_of_no_interface hd hb hA hη (fun W _ ↦ hf W) n
    have h2 : ∀ g : Finset (Site d) → ℝ,
        ColdIsing.Frame.avg A.powerset
            (Bubbles.prob b (fun _ : Site d ↦ (if c then 0 else 1 : ZMod 2)) A) g =
          ∑ W ∈ A.powerset,
            Bubbles.prob b (fun _ : Site d ↦ (if c then 0 else 1 : ZMod 2)) A W * g W := by
      intro g
      unfold ColdIsing.Frame.avg
      rw [Bubbles.sum_prob, div_one]
    have h3 : ColdIsing.Frame.vari A.powerset
          (Bubbles.prob b (fun _ : Site d ↦ (if c then 0 else 1 : ZMod 2)) A) f =
        ColdIsing.Frame.avg A.powerset
          (Bubbles.prob b (fun _ : Site d ↦ (if c then 0 else 1 : ZMod 2)) A) (fun W ↦
          (f W - ColdIsing.Frame.avg A.powerset
            (Bubbles.prob b (fun _ : Site d ↦ (if c then 0 else 1 : ZMod 2)) A) f) ^ 2) :=
      rfl
    rw [h3, h2 f, h2]
    exact h1
  have h4 := Spins.spinsAgree d b (fun _ ↦ c) A _ _ h
  rw [Spins.gibbs_eq, Spins.glauber_eq] at h4
  exact h4

/-- **The frozen spins change a little.** -/
theorem warm_flip {b B : ℝ} (hb : 0 ≤ b) (hB : Real.exp (2 * b) ≤ B) {A : Finset (Site d)}
    {η η' : Site d → Bool}
    (h : ∀ σ : A → Bool, |unequal A (glue η A σ) - unequal A (glue η' A σ)| ≤ 1) :
    Warm b B ⟨A, η⟩ ⟨A, η'⟩ := by
  obtain ⟨s, hs⟩ : ∃ s : Stage d, s = ⟨A, η⟩ := ⟨_, rfl⟩
  have hmove : move (⟨A, η⟩ : Stage d) ⟨A, η'⟩ = fun σ ↦ σ := by
    funext σ v
    exact fill_coe (s := ⟨A, η⟩) σ v
  have hw : ∀ σ : A → Bool,
      weight b ⟨A, η⟩ σ ≤ Real.exp b * weight b ⟨A, η'⟩ σ ∧
        weight b ⟨A, η'⟩ σ ≤ Real.exp b * weight b ⟨A, η⟩ σ := by
    intro σ
    have h1 := abs_le.1 (h σ)
    change Real.exp (-b * unequal A (glue η A σ)) ≤
          Real.exp b * Real.exp (-b * unequal A (glue η' A σ)) ∧
        Real.exp (-b * unequal A (glue η' A σ)) ≤
          Real.exp b * Real.exp (-b * unequal A (glue η A σ))
    have h2 := mul_le_mul_of_nonneg_left h1.1 hb
    have h3 := mul_le_mul_of_nonneg_left h1.2 hb
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> linarith
  intro τ
  have ht : transport (move (⟨A, η⟩ : Stage d) ⟨A, η'⟩) (law b ⟨A, η⟩) τ = law b ⟨A, η⟩ τ := by
    rw [hmove]
    unfold transport
    exact (sum_ite_eq' univ τ _).trans (ite_eq_left (mem_univ _))
  have hZ := part_pos b (⟨A, η⟩ : Stage d)
  have hZ' := part_pos b (⟨A, η'⟩ : Stage d)
  have hZZ : part b ⟨A, η'⟩ ≤ Real.exp b * part b ⟨A, η⟩ := by
    rw [part_eq, part_eq, mul_sum]
    exact sum_le_sum fun σ _ ↦ (hw σ).2
  rw [ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (law_pos b _ τ).le)
  rw [law_eq, law_eq, mul_div_assoc', div_le_div_iff₀ hZ hZ']
  have e : Real.exp (2 * b) = Real.exp b * Real.exp b := by
    rw [← Real.exp_add, two_mul]
  rw [e]
  refine (mul_le_mul (hw τ).1 hZZ hZ'.le (mul_nonneg (Real.exp_pos _).le
    (weight_pos b _ τ).le)).trans (le_of_eq ?_)
  ring

/-- **One site is frozen to plus.** -/
theorem warm_erase {b B : ℝ} (hb : 0 ≤ b) (hB : 1 + Real.exp (2 * d * b) ≤ B)
    {A : Finset (Site d)} {w : Site d} (hw : w ∈ A) :
    Warm b B ⟨A, fun _ ↦ true⟩ ⟨A.erase w, fun _ ↦ true⟩ := by
  obtain ⟨s, hs⟩ : ∃ s : Stage d, s = ⟨A, fun _ ↦ true⟩ := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : Stage d, s' = ⟨A.erase w, fun _ ↦ true⟩ := ⟨_, rfl⟩
  rw [← hs, ← hs']
  have hsub : s'.free ⊆ s.free := by
    rw [hs, hs']
    exact erase_subset _ _
  have ho : s.out = s'.out := by rw [hs, hs']
  have hwA : w ∈ s.free := by
    rw [hs]
    exact hw
  have hw' : w ∉ s'.free := by
    rw [hs']
    exact notMem_erase _ _
  have hout : s'.out w = true := by rw [hs']
  obtain ⟨k, hk, hweight⟩ := weight_move b hsub ho
  have hZ := part_pos b s
  have hZ' := part_pos b s'
  have hkZ : k * part b s' ≤ part b s := by
    rw [part_eq, part_eq, mul_sum]
    calc ∑ τ, k * weight b s' τ = ∑ τ, weight b s (move s' s τ) :=
          sum_congr rfl fun τ _ ↦ (hweight τ).symm
      _ = ∑ σ ∈ univ.image (move s' s), weight b s σ :=
          (sum_image fun x _ y _ e ↦ move_injective hsub e).symm
      _ ≤ ∑ σ, weight b s σ :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ ↦ (weight_pos b s σ).le
  intro τ
  have hback : ∀ σ : s.Config, move s s' σ = τ → σ ⟨w, hwA⟩ = true → σ = move s' s τ := by
    intro σ hσ hσw
    funext v
    change σ v = s'.fill τ v
    by_cases hv : (v : Site d) ∈ s'.free
    · rw [fill_of_mem τ hv, ← hσ]
      exact (fill_coe σ v).symm
    · have hvw : v = ⟨w, hwA⟩ := by
        refine Subtype.ext ?_
        by_contra hne
        refine hv ?_
        rw [hs']
        exact mem_erase.2 ⟨hne, by simpa [hs] using v.2⟩
      rw [fill_of_notMem τ hv, hvw, hσw, hout]
  have htr : transport (move s s') (law b s) τ ≤
      (1 + Real.exp (2 * d * b)) * law b s (move s' s τ) := by
    unfold transport
    rw [← sum_filter]
    have hsubset : univ.filter (fun σ ↦ move s s' σ = τ) ⊆
        {move s' s τ, Function.update (move s' s τ) ⟨w, hwA⟩ false} := by
      intro σ hσ
      have h1 := (mem_filter.1 hσ).2
      rw [mem_insert, mem_singleton]
      cases hc : σ ⟨w, hwA⟩
      · refine Or.inr ?_
        have h2 : move s s' (Function.update σ ⟨w, hwA⟩ true) = τ := by
          rw [← h1]
          funext v
          change s.fill (Function.update σ ⟨w, hwA⟩ true) v = s.fill σ v
          rw [fill_update, Function.update_of_ne]
          intro e
          have h4 := v.2
          rw [e] at h4
          exact hw' h4
        have h3 := hback _ h2 (Function.update_self _ _ _)
        rw [← h3, Function.update_idem, ← hc, Function.update_eq_self]
      · exact Or.inl (hback σ h1 hc)
    refine (sum_le_sum_of_subset_of_nonneg hsubset fun σ _ _ ↦ (law_pos b s σ).le).trans ?_
    have h1 : move s' s τ ≠ Function.update (move s' s τ) ⟨w, hwA⟩ false := by
      intro e
      have h2 := congrFun e ⟨w, hwA⟩
      rw [Function.update_self] at h2
      change s'.fill τ w = false at h2
      rw [fill_of_notMem τ hw', hout] at h2
      exact Bool.noConfusion h2
    rw [sum_pair h1, add_mul, one_mul]
    exact add_le_add le_rfl (law_update_le hb s _ _ _)
  refine htr.trans (mul_le_mul hB ?_ (law_pos b s _).le
    ((add_pos one_pos (Real.exp_pos _)).le.trans hB))
  rw [law_eq, law_eq, hweight τ, div_le_div_iff₀ hZ hZ']
  have h2 := mul_le_mul_of_nonneg_left hkZ (weight_pos b s' τ).le
  linarith

/-- A site outside `A` with one coordinate in which it is next to the box, while all sites of `A`
are in the box in this coordinate: it has at most one neighbour in `A`, so its spin changes the
number of unequal pairs by at most one. -/
theorem unequal_flip_le {A : Finset (Site d)} {s : Site d → Bool} {v : Site d} (hv : v ∉ A)
    (L : ℕ) (j : Fin d) (hj : v j = 0 ∨ v j = (L : ℤ) + 1)
    (hA : ∀ u ∈ A, 1 ≤ u j ∧ u j ≤ (L : ℤ))
    (c : Bool) : |unequal A s - unequal A (Function.update s v c)| ≤ 1 := by
  have hcard : (touching A ∩ touching {v}).card ≤ 1 := by
    refine card_le_one.2 fun e he e' he' ↦ ?_
    have key : ∀ e : Bond d, e ∈ touching A ∩ touching {v} →
        (v j = 0 ∧ e.1 = v ∧ e.2 = j) ∨
          (v j = (L : ℤ) + 1 ∧ tip e = v ∧ e.2 = j) := by
      intro e he
      obtain ⟨h1, h2⟩ := mem_inter.1 he
      have ht : tip e = e.1 + (Pi.single e.2 1 : Site d) := rfl
      rcases ends_of_mem h2 with h3 | h3
      · have h4 : tip e ∈ A := (mem_touching_iff.1 h1).resolve_left (h3 ▸ hv)
        have h5 := hA _ h4
        have h6 : tip e j = v j + (Pi.single e.2 1 : Site d) j := by
          rw [ht, h3]
          rfl
        rw [Pi.single_apply] at h6
        split_ifs at h6 with h7
        · exact Or.inl ⟨by omega, h3, h7.symm⟩
        · omega
      · have h4 : e.1 ∈ A := (mem_touching_iff.1 h1).resolve_right (h3 ▸ hv)
        have h5 := hA _ h4
        have h6 : v j = e.1 j + (Pi.single e.2 1 : Site d) j := by
          rw [← h3, ht]
          rfl
        rw [Pi.single_apply] at h6
        split_ifs at h6 with h7
        · exact Or.inr ⟨by omega, h3, h7.symm⟩
        · omega
    rcases key e he with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases key e' he' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · exact Prod.ext (a2.trans b2.symm) (a3.trans b3.symm)
    · omega
    · omega
    · have h1 : e.2 = e'.2 := a3.trans b3.symm
      have h2 : e.1 + (Pi.single e.2 1 : Site d) = e'.1 + (Pi.single e'.2 1 : Site d) :=
        a2.trans b2.symm
      rw [h1] at h2
      exact Prod.ext (add_right_cancel h2) h1
  have h1 : unequal A s - unequal A (Function.update s v c) =
      ∑ e ∈ touching A ∩ touching {v}, (bad s e - bad (Function.update s v c) e) := by
    unfold unequal
    rw [← sum_sub_distrib]
    symm
    refine sum_subset inter_subset_left fun e he h ↦ ?_
    have h2 : e ∉ touching {v} := fun h' ↦ h (mem_inter.2 ⟨he, h'⟩)
    rw [bad_update_of_notMem h2, sub_self]
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ e ∈ touching A ∩ touching {v},
      |bad s e - bad (Function.update s v c) e| ≤ 1 := by
    intro e _
    have := bad_nonneg s e
    have := bad_le_one s e
    have := bad_nonneg (Function.update s v c) e
    have := bad_le_one (Function.update s v c) e
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (sum_le_card_nsmul _ _ 1 h2).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast hcard

end

end ColdIsing.Mixing
