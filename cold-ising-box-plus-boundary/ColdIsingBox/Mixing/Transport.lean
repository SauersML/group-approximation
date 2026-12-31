/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Mixing.Resets

/-!
# Moving a weak Poincaré inequality

* `relaxes_agree`: boundary conditions that agree next to the free sites give the same inequality.
* `relaxes_shift`: the inequality for a translated stage.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Bond touching)
open ColdIsing.Stages ColdIsing.Spins

namespace ColdIsing.Mixing

noncomputable section

variable {d : ℕ}

/-- A weak Poincaré inequality for chains that are the same up to the names of the states. -/
theorem weakPoincare_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω')
    {μ : Ω → ℝ} {Q : Matrix Ω Ω ℝ} {μ' : Ω' → ℝ} {Q' : Matrix Ω' Ω' ℝ} {α δ : ℝ}
    (hμ : ∀ x, μ' (e x) = μ x) (hQ : ∀ x y, Q' (e x) (e y) = Q x y)
    (h : WeakPoincare μ Q α δ) : WeakPoincare μ' Q' α δ := by
  intro f a b hf
  have hmean : mean μ' f = mean μ fun x ↦ f (e x) := by
    unfold mean
    rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun x _ ↦ by rw [hμ]
  have hvar : variance μ' f = variance μ fun x ↦ f (e x) := by
    unfold variance
    rw [hmean, ← Equiv.sum_comp e]
    exact sum_congr rfl fun x _ ↦ by rw [hμ]
  have hen : energy μ' Q' f = energy μ Q fun x ↦ f (e x) := by
    unfold energy
    congr 1
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun y _ ↦ by rw [hμ, hQ]
  rw [hvar, hen]
  exact h _ a b fun x ↦ hf (e x)

/-- **Boundary conditions that agree next to the free sites** give proportional weights. -/
theorem weight_agree (b : ℝ) {A : Finset (Site d)} {η η' : Site d → Bool}
    (h : ∀ u ∈ A, ∀ w ∉ A, Adj u w → η w = η' w) :
    ∃ r : ℝ, 0 < r ∧ ∀ σ : A → Bool, weight b ⟨A, η'⟩ σ = r * weight b ⟨A, η⟩ σ := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ∑ e ∈ touching A,
      (bad (glue η' A fun _ ↦ false) e - bad (glue η A fun _ ↦ false) e) := ⟨_, rfl⟩
  have htip : ∀ e : Bond d, tip e = e.1 + (Pi.single e.2 1 : Site d) := fun _ ↦ rfl
  have key : ∀ σ : A → Bool,
      unequal A (glue η' A σ) = unequal A (glue η A σ) + k := by
    intro σ
    rw [hk]
    unfold unequal
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    by_cases h1 : e.1 ∈ A
    · by_cases h2 : tip e ∈ A
      · have hz : ∀ (ζ : Site d → Bool) (τ : A → Bool),
            bad (glue ζ A τ) e = bad (glue (fun _ ↦ false) A τ) e := fun ζ τ ↦
          bad_congr (by rw [glue_of_mem _ h1, glue_of_mem _ h1])
            (by rw [glue_of_mem _ h2, glue_of_mem _ h2])
        rw [hz η', hz η, hz η' (fun _ ↦ false), hz η (fun _ ↦ false), sub_self, sub_self]
      · have h3 := h e.1 h1 _ h2 ⟨e.2, Or.inl (htip e)⟩
        have hz : ∀ τ : A → Bool, bad (glue η' A τ) e = bad (glue η A τ) e := fun τ ↦
          bad_congr (by rw [glue_of_mem _ h1, glue_of_mem _ h1])
            (by rw [glue_of_notMem _ h2, glue_of_notMem _ h2, h3])
        rw [hz, hz, sub_self, sub_self]
    · have h2 : tip e ∈ A := (mem_touching_iff.1 he).resolve_left h1
      have h3 := h _ h2 e.1 h1 ⟨e.2, Or.inr (htip e)⟩
      have hz : ∀ τ : A → Bool, bad (glue η' A τ) e = bad (glue η A τ) e := fun τ ↦
        bad_congr (by rw [glue_of_notMem _ h1, glue_of_notMem _ h1, h3])
          (by rw [glue_of_mem _ h2, glue_of_mem _ h2])
      rw [hz, hz, sub_self, sub_self]
  refine ⟨Real.exp (-b * k), Real.exp_pos _, fun σ ↦ ?_⟩
  change Real.exp (-b * unequal A (glue η' A σ)) =
    Real.exp (-b * k) * Real.exp (-b * unequal A (glue η A σ))
  rw [key, ← Real.exp_add, mul_add, add_comm]

theorem law_agree (b : ℝ) {A : Finset (Site d)} {η η' : Site d → Bool}
    (h : ∀ u ∈ A, ∀ w ∉ A, Adj u w → η w = η' w) : law b ⟨A, η'⟩ = law b ⟨A, η⟩ := by
  obtain ⟨r, hr, hw⟩ := weight_agree b h
  funext σ
  have hpart : part b ⟨A, η'⟩ = r * part b ⟨A, η⟩ := by
    rw [part_eq, part_eq, mul_sum]
    exact sum_congr rfl fun τ _ ↦ hw τ
  rw [law_eq, law_eq, hw, hpart, mul_div_mul_left _ _ hr.ne']

theorem relaxes_agree {b α δ : ℝ} {A : Finset (Site d)} {η η' : Site d → Bool}
    (h : ∀ u ∈ A, ∀ w ∉ A, Adj u w → η w = η' w) (hr : Relaxes b α δ ⟨A, η⟩) :
    Relaxes b α δ ⟨A, η'⟩ := by
  obtain ⟨r, hr0, hw⟩ := weight_agree b h
  have hdyn : dyn b ⟨A, η'⟩ = dyn b ⟨A, η⟩ :=
    congrArg heatBath (rule_const_mul hr0 hw)
  unfold Relaxes
  rw [law_agree b h, hdyn]
  exact hr

/-- **The inequality for a translated stage.** -/
theorem relaxes_shift {b α δ : ℝ} (D : Finset (Site d)) (s : Site d) (η : Site d → Bool)
    (h : Relaxes b α δ ⟨D, η⟩) :
    Relaxes b α δ ⟨D.map (addRightEmbedding s), fun y ↦ η (y - s)⟩ := by
  have hpart : part b ⟨D.map (addRightEmbedding s), fun y ↦ η (y - s)⟩ = part b ⟨D, η⟩ := by
    rw [part_eq, part_eq, ← Equiv.sum_comp (shiftConfig D s)]
    exact sum_congr rfl fun σ _ ↦ weight_shift b D s η σ
  -- the sites of the translated set
  obtain ⟨es, hes⟩ : ∃ es : D ≃ D.map (addRightEmbedding s),
      ∀ x : D, ((es x : D.map (addRightEmbedding s)) : Site d) = (x : Site d) + s :=
    ⟨{ toFun := fun x ↦ ⟨(x : Site d) + s,
          mem_shift.2 (by rw [add_sub_cancel_right]; exact x.2)⟩
       invFun := fun w ↦ ⟨(w : Site d) - s, mem_shift.1 w.2⟩
       left_inv := fun x ↦ Subtype.ext (add_sub_cancel_right (x : Site d) s)
       right_inv := fun w ↦ Subtype.ext (sub_add_cancel (w : Site d) s) }, fun _ ↦ rfl⟩
  have hval : ∀ (σ : D → Bool) (v : D), shiftConfig D s σ (es v) = σ v := by
    intro σ v
    refine congrArg σ (Subtype.ext ?_)
    change ((es v : D.map (addRightEmbedding s)) : Site d) - s = v
    rw [hes, add_sub_cancel_right]
  have hupd : ∀ (σ : D → Bool) (v : D) (c : Bool),
      Function.update (shiftConfig D s σ) (es v) c =
        shiftConfig D s (Function.update σ v c) := by
    intro σ v c
    funext w
    obtain ⟨u, rfl⟩ := es.surjective w
    by_cases huv : u = v
    · rw [huv, Function.update_self, hval, Function.update_self]
    · rw [Function.update_of_ne (es.injective.ne huv), hval, hval, Function.update_of_ne huv]
  refine weakPoincare_equiv (shiftConfig D s) (μ := law b ⟨D, η⟩) (Q := dyn b ⟨D, η⟩)
    (fun σ ↦ ?_) (fun σ τ ↦ ?_) h
  · rw [law_eq, law_eq, hpart, weight_shift]
  · have hrule : ∀ v : D, rule (weight b ⟨D.map (addRightEmbedding s), fun y ↦ η (y - s)⟩)
        (shiftConfig D s σ) (es v) = rule (weight b ⟨D, η⟩) σ v := by
      intro v
      unfold rule
      rw [hupd, hupd, weight_shift, weight_shift]
    change heatBath (rule (weight b ⟨D.map (addRightEmbedding s), fun y ↦ η (y - s)⟩))
        (shiftConfig D s σ) (shiftConfig D s τ) = heatBath (rule (weight b ⟨D, η⟩)) σ τ
    unfold heatBath
    rw [ofMoves_apply, ofMoves_apply, ← Equiv.sum_comp es]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [hval, hrule, hupd]
    simp only [(shiftConfig D s).apply_eq_iff_eq]

end

end ColdIsing.Mixing
