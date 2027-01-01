/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Tails
public import ColdIsingBox.Stepped.SymEnv

/-!
# Translating a field in time and position

A translation of the cells by `w` moves the time by `w 0 - w 1` and the position by
`w 0 + w 1`.  The excess, clear times, the group and interfaces move with it.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ : ℕ} {w : Cell 2}

/-- The translation by `w`. -/
noncomputable abbrev tr (w : Cell 2) : CellSym 2 := CellSym.shiftBy w

theorem tr_apply (x : Cell 2) : (tr w).map a x = a (x - w) := by
  have e : (tr w).ρ (x - w) = x := by
    change x - w + w = x
    exact sub_add_cancel x w
  conv_lhs => rw [← e]
  rw [CellSym.map_apply]
  rfl

theorem tm_sub (x : Cell 2) : tm s (x - w) = tm s x - (w 0 - w 1) := by
  simp only [tm, Pi.sub_apply]
  ring

theorem sm_sub (x : Cell 2) : sm (x - w) = sm x - (w 0 + w 1) := by
  simp only [sm, Pi.sub_apply]
  ring

theorem ptime_shift (p : Piece 2) : ptime s (shiftPiece w p) = ptime s p + (w 0 - w 1) := by
  have e : ∀ x : Cell 2, tm s (x + w) = tm s x + (w 0 - w 1) := fun x ↦ by
    simp only [tm, Pi.add_apply]
    ring
  cases p with
  | cell x => exact e x
  | face x i =>
    change tm s (x + w) - _ = tm s x - _ + _
    rw [e]
    ring

theorem atTime_tr {t u : ℤ} (h : AtTime s a t u) :
    AtTime s ((tr w).map a) (t + (w 0 - w 1)) (u + (w 0 + w 1)) := by
  refine ⟨by have := h.1; omega, fun x hx ↦ ?_⟩
  rw [tr_apply, h.2 (x - w) (by rw [tm_sub]; omega), sm_sub]
  congr 1
  refine if_congr ?_ rfl rfl
  omega

theorem nearPath_tr (h : NearPath s σ a) :
    NearPath s (fun t ↦ σ (t - (w 0 - w 1)) + (w 0 + w 1)) ((tr w).map a) := by
  constructor
  · intro x
    rw [tr_apply]
    exact h.column _
  · refine (h.finite.image (· + w)).subset fun x hx ↦ ⟨x - w, fun e ↦ hx ?_, sub_add_cancel x w⟩
    rw [tr_apply, e]
    change flat (diagH s σ (x - w)) = flat (diagH s _ x)
    unfold diagH
    rw [tm_sub, sm_sub]
    congr 1
    refine if_congr ?_ rfl rfl
    dsimp only
    omega

theorem plates_tr (p : Piece 2) : platesOver ((tr w).map a) (shiftPiece w p) = platesOver a p := by
  unfold platesOver
  have e : {q ∈ surface ((tr w).map a) | q.under = shiftPiece w p} =
      (tr w).μ '' {q ∈ surface a | q.under = p} := by
    ext q
    obtain ⟨q', rfl⟩ := (tr w).μ.surjective q
    rw [(tr w).μ.injective.mem_set_image]
    change ((tr w).μ q' ∈ surface ((tr w).map a) ∧ ((tr w).μ q').under = (tr w).π p) ↔
      (q' ∈ surface a ∧ q'.under = p)
    rw [(tr w).surface_map, (tr w).under, (tr w).μ.injective.mem_set_image,
      (tr w).π.injective.eq_iff]
  rw [e, Set.ncard_image_of_injective _ (tr w).μ.injective]

theorem pexc_tr (p : Piece 2) : pexc ((tr w).map a) (shiftPiece w p) = pexc a p := by
  unfold pexc
  rw [plates_tr]
  cases p <;> rfl

theorem texc_tr (t : ℤ) : texc s ((tr w).map a) (t + (w 0 - w 1)) = texc s a t := by
  have set : tpieces s ((tr w).map a) (t + (w 0 - w 1)) = shiftPiece w '' tpieces s a t := by
    ext q
    obtain ⟨p, rfl⟩ := (shiftPiece w).surjective q
    rw [(shiftPiece w).injective.mem_set_image]
    change (shiftPiece w p ∈ bad ((tr w).map a) ∧ ptime s (shiftPiece w p) = _) ↔
      (p ∈ bad a ∧ ptime s p = t)
    rw [(tr w).bad_map, ptime_shift]
    change ((tr w).π p ∈ (tr w).π '' bad a ∧ _) ↔ _
    rw [(tr w).π.injective.mem_set_image, add_left_inj]
  unfold texc
  rw [set, finsum_mem_image (shiftPiece w).injective.injOn]
  congr 1
  exact finsum_mem_congr rfl fun p _ ↦ pexc_tr p

theorem texc_tr' (t : ℤ) : texc s ((tr w).map a) t = texc s a (t - (w 0 - w 1)) := by
  rw [← texc_tr (w := w) (t - (w 0 - w 1)), sub_add_cancel]

theorem clear_tr (h : Clear r N₀ s a ∅ j) :
    Clear r N₀ s ((tr w).map a) ∅ (j + (w 0 - w 1)) := by
  refine ⟨fun t h1 h2 ↦ ?_, fun u v hu hv g ↦ ?_, fun R hR ↦ absurd hR (notMem_empty R)⟩
  · rw [texc_tr']
    exact h.straight _ (by omega) (by omega)
  · have eu : (tr w).ρ (u - w) = u := sub_add_cancel u w
    have ev : (tr w).ρ (v - w) = v := sub_add_cancel v w
    have pu : Groups.plaqs ((tr w).map a) u = Groups.plaqs a (u - w) := by
      conv_lhs => rw [← eu]
      exact (tr w).plaqs_map a (u - w)
    have gp : Groups.gap u v = Groups.gap (u - w) (v - w) := by
      conv_lhs => rw [← eu, ← ev]
      exact (tr w).gap _ _
    rw [pu] at hu g
    rw [gp] at g
    refine h.quiet (u - w) (v - w) hu ?_ g
    rw [tm_sub]
    rw [abs_le] at hv ⊢
    omega

theorem tail_tr (h : Tail s a) : Tail s ((tr w).map a) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T + (w 0 - w 1).natAbs, fun t ht ↦ ?_⟩
  rw [texc_tr']
  refine hT _ ?_
  push_cast at ht
  have := abs_sub_abs_le_abs_sub t (w 0 - w 1)
  omega

/-- The base and the standard walls of a translated field. -/
theorem family_tr (h : NearPath s σ a) (fw : FewWalls a) :
    rest ((tr w).map a) = (tr w).map (rest a) ∧
      family ((tr w).map a) = (family a).image (tr w).map := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have ha : IsConfig (diagH s σ) a := ⟨h.column, h.finite⟩
  have fam := isFamily_family P ha fw
  obtain ⟨Ψ, hσ, hτ⟩ : ∃ Ψ : BaseSym 2, Ψ.σ = tr w ∧ Ψ.τ = tr w := by
    refine ⟨⟨tr w, tr w, AddMonoidHom.id ℤ, 0, rfl, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, fun c ↦ ?_⟩, rfl, rfl⟩
    funext z
    change c z = c (z - 0)
    rw [sub_zero]
  have fam' := Ψ.isFamily_map (g' := fun x ↦ diagH s σ (x - w)) (fun x ↦ by
    rw [hσ, hτ]
    change flat (diagH s σ x) = flat (diagH s σ (x + w - w))
    rw [add_sub_cancel_right]) fam
  have comp : compose (Ψ.τ.map (rest a)) ((family a).image Ψ.σ.map) = Ψ.τ.map a := by
    funext x
    obtain ⟨y, rfl⟩ := Ψ.σ.ρ.surjective x
    rw [Ψ.compose_map le_rfl fam, compose_family P ha fw, Ψ.base_map_apply]
  rw [hσ, hτ] at comp fam'
  have back := config_of_family P fam'
  rw [comp] at back
  exact ⟨back.2.2.1, back.2.2.2⟩

theorem few_tr (h : NearPath s σ a) (ht : Tail s a) : FewWalls ((tr w).map a) :=
  few_of_tail (nearPath_tr h) (tail_tr ht)

theorem oneGroup_tr (h : NearPath s σ a) (fw : FewWalls a) (g : OneGroup a) :
    OneGroup ((tr w).map a) := by
  unfold OneGroup at g ⊢
  obtain ⟨e1, e2⟩ := family_tr (w := w) h fw
  rw [e1, e2, ← image_insert]
  exact (tr w).isStd_map g

end ColdIsing.Stepped
