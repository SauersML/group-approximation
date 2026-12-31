/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Mixing.Transport

/-!
# The point reflection with plus and minus exchanged

The reflection `x ↦ c - x` of the lattice, together with the exchange of plus and minus, keeps the
weights.  So it keeps the weak Poincaré inequality of a stage.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Bond touching)
open ColdIsing.Stages ColdIsing.Spins

namespace ColdIsing.Mixing

noncomputable section

variable {d : ℕ}

/-- The reflection `x ↦ c - x`. -/
def mirror (c : Site d) : Site d ↪ Site d :=
  (Equiv.subLeft c).toEmbedding

theorem mem_mirror {D : Finset (Site d)} {c x : Site d} : x ∈ D.map (mirror c) ↔ c - x ∈ D := by
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change c - (c - y) ∈ D
    rwa [sub_sub_cancel]
  · exact fun h ↦ ⟨c - x, h, sub_sub_cancel c x⟩

/-- The configuration of the reflected set, with plus and minus exchanged. -/
def mirrorConfig (D : Finset (Site d)) (c : Site d) : (D → Bool) ≃ (D.map (mirror c) → Bool) where
  toFun σ w := !σ ⟨c - (w : Site d), mem_mirror.1 w.2⟩
  invFun τ x := !τ ⟨c - (x : Site d), mem_mirror.2 (by rw [sub_sub_cancel]; exact x.2)⟩
  left_inv σ := funext fun x ↦
    (Bool.not_not _).trans (congrArg σ (Subtype.ext (sub_sub_cancel c (x : Site d))))
  right_inv τ := funext fun w ↦
    (Bool.not_not _).trans (congrArg τ (Subtype.ext (sub_sub_cancel c (w : Site d))))

theorem glue_mirror (D : Finset (Site d)) (c : Site d) (η : Site d → Bool) (σ : D → Bool)
    (x : Site d) :
    glue (fun y ↦ !η (c - y)) (D.map (mirror c)) (mirrorConfig D c σ) x =
      !glue η D σ (c - x) := by
  by_cases h : c - x ∈ D
  · rw [glue_of_mem _ (mem_mirror.2 h), glue_of_mem _ h]
    rfl
  · rw [glue_of_notMem _ (mt mem_mirror.1 h), glue_of_notMem _ h]

theorem unequal_mirror (D : Finset (Site d)) (c : Site d) (f : Site d → Bool) :
    unequal (D.map (mirror c)) f = unequal D fun x ↦ f (c - x) := by
  have htip : ∀ e : Bond d, tip e = e.1 + (Pi.single e.2 1 : Site d) := fun _ ↦ rfl
  obtain ⟨r, hr⟩ : ∃ r : Bond d → Bond d,
      ∀ e, r e = (c - e.1 - (Pi.single e.2 1 : Site d), e.2) := ⟨_, fun _ ↦ rfl⟩
  have hrr : ∀ e, r (r e) = e := by
    intro e
    rw [hr, hr]
    exact Prod.ext (by dsimp only; abel) rfl
  have h1 : ∀ e, (r e).1 = c - tip e := by
    intro e
    rw [hr, htip]
    exact sub_sub _ _ _
  have h2 : ∀ e, tip (r e) = c - e.1 := by
    intro e
    rw [htip, hr]
    exact sub_add_cancel _ _
  unfold unequal
  refine sum_bij' (fun e _ ↦ r e) (fun e _ ↦ r e) (fun e he ↦ ?_) (fun e he ↦ ?_)
    (fun e _ ↦ hrr e) (fun e _ ↦ hrr e) fun e _ ↦ ?_
  · rw [mem_touching_iff, mem_mirror, mem_mirror] at he
    rw [mem_touching_iff, h1, h2]
    exact he.symm
  · rw [mem_touching_iff] at he
    rw [mem_touching_iff, mem_mirror, mem_mirror, h1, h2, sub_sub_cancel, sub_sub_cancel]
    exact he.symm
  · unfold bad
    rw [h1, h2]
    beta_reduce
    rw [sub_sub_cancel, sub_sub_cancel]
    exact if_congr eq_comm rfl rfl

theorem weight_mirror (b : ℝ) (D : Finset (Site d)) (c : Site d) (η : Site d → Bool)
    (σ : D → Bool) :
    weight b ⟨D.map (mirror c), fun y ↦ !η (c - y)⟩ (mirrorConfig D c σ) =
      weight b ⟨D, η⟩ σ := by
  have h : unequal (D.map (mirror c))
      (glue (fun y ↦ !η (c - y)) (D.map (mirror c)) (mirrorConfig D c σ)) =
      unequal D (glue η D σ) := by
    rw [unequal_mirror]
    unfold unequal
    refine sum_congr rfl fun e _ ↦ ?_
    unfold bad
    simp only [glue_mirror, sub_sub_cancel]
    cases glue η D σ e.1 <;> cases glue η D σ (tip e) <;> simp
  change Real.exp (-b * unequal (D.map (mirror c))
    (glue (fun y ↦ !η (c - y)) (D.map (mirror c)) (mirrorConfig D c σ))) =
    Real.exp (-b * unequal D (glue η D σ))
  rw [h]

/-- **The inequality for the reflected stage.** -/
theorem relaxes_mirror {b α δ : ℝ} (D : Finset (Site d)) (c : Site d) (η : Site d → Bool)
    (h : Relaxes b α δ ⟨D, η⟩) :
    Relaxes b α δ ⟨D.map (mirror c), fun y ↦ !η (c - y)⟩ := by
  have hpart : part b ⟨D.map (mirror c), fun y ↦ !η (c - y)⟩ = part b ⟨D, η⟩ := by
    rw [part_eq, part_eq, ← Equiv.sum_comp (mirrorConfig D c)]
    exact sum_congr rfl fun σ _ ↦ weight_mirror b D c η σ
  obtain ⟨es, hes⟩ : ∃ es : D ≃ D.map (mirror c),
      ∀ x : D, ((es x : D.map (mirror c)) : Site d) = c - (x : Site d) :=
    ⟨{ toFun := fun x ↦ ⟨c - (x : Site d), mem_mirror.2 (by rw [sub_sub_cancel]; exact x.2)⟩
       invFun := fun w ↦ ⟨c - (w : Site d), mem_mirror.1 w.2⟩
       left_inv := fun x ↦ Subtype.ext (sub_sub_cancel c (x : Site d))
       right_inv := fun w ↦ Subtype.ext (sub_sub_cancel c (w : Site d)) }, fun _ ↦ rfl⟩
  have hval : ∀ (σ : D → Bool) (v : D), mirrorConfig D c σ (es v) = !σ v := by
    intro σ v
    refine congrArg (fun u ↦ !σ u) (Subtype.ext ?_)
    change c - ((es v : D.map (mirror c)) : Site d) = v
    rw [hes, sub_sub_cancel]
  have hupd : ∀ (σ : D → Bool) (v : D) (x : Bool),
      Function.update (mirrorConfig D c σ) (es v) x =
        mirrorConfig D c (Function.update σ v (!x)) := by
    intro σ v x
    funext w
    obtain ⟨u, rfl⟩ := es.surjective w
    by_cases huv : u = v
    · rw [huv, Function.update_self, hval, Function.update_self, Bool.not_not]
    · rw [Function.update_of_ne (es.injective.ne huv), hval, hval, Function.update_of_ne huv]
  refine weakPoincare_equiv (mirrorConfig D c) (μ := law b ⟨D, η⟩) (Q := dyn b ⟨D, η⟩)
    (fun σ ↦ ?_) (fun σ τ ↦ ?_) h
  · rw [law_eq, law_eq, hpart, weight_mirror]
  · have hrule : ∀ v : D, rule (weight b ⟨D.map (mirror c), fun y ↦ !η (c - y)⟩)
        (mirrorConfig D c σ) (es v) = 1 - rule (weight b ⟨D, η⟩) σ v := by
      intro v
      unfold rule
      rw [hupd, hupd, weight_mirror, weight_mirror, Bool.not_true, Bool.not_false]
      have h1 := weight_pos b ⟨D, η⟩ (Function.update σ v true)
      have h2 := weight_pos b ⟨D, η⟩ (Function.update σ v false)
      rw [eq_sub_iff_add_eq,
        add_comm (weight b ⟨D, η⟩ (Function.update σ v false))]
      rw [← add_div, add_comm (weight b ⟨D, η⟩ (Function.update σ v false))]
      exact div_self (add_pos h1 h2).ne'
    change heatBath (rule (weight b ⟨D.map (mirror c), fun y ↦ !η (c - y)⟩))
        (mirrorConfig D c σ) (mirrorConfig D c τ) = heatBath (rule (weight b ⟨D, η⟩)) σ τ
    unfold heatBath
    rw [ofMoves_apply, ofMoves_apply, ← Equiv.sum_comp es]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [hval, hrule, hupd, Bool.not_not]
    simp only [(mirrorConfig D c).apply_eq_iff_eq]
    cases σ v <;> simp

end

end ColdIsing.Mixing
