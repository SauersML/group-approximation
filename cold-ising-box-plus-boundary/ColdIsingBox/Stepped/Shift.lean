/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Plane
public import ColdIsingBox.Stepped.Relevance
public import ColdIsingBox.Stepped.SymEnv
public import ColdIsingBox.Stepped.Transport

/-!
# `Θ_R` is invariant under translations

Lemma L5 (i) of `DESIGN-P7.md`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site)
open ColdIsing.Columns (spinsOf)
open ColdIsing.Frame (cylinder IsAllowed)

variable {k : ℕ} (w : Cell k)

/-- The translation as a symmetry of the walls and of the base. -/
def shiftBase : BaseSym k where
  σ := CellSym.shiftBy w
  τ := CellSym.shiftBy w
  ε := AddMonoidHom.id ℤ
  d := 0
  ρ_eq := rfl
  π_eq := rfl
  ν_eq := rfl
  flat_eq _ := rfl
  shift_eq _ _ := rfl
  height_eq _ _ := rfl
  base_eq a := by
    funext z
    change a z = a (z - 0)
    rw [sub_zero]

theorem shiftBy_map_apply (a : Cell k → Col) (x : Cell k) :
    (CellSym.shiftBy w).map a x = a (x - w) := by
  change a ((Equiv.addRight w).symm x) = _
  rw [Equiv.addRight_symm, Equiv.coe_addRight, sub_eq_add_neg]

theorem shiftBy_flatB : (CellSym.shiftBy w).map (flatB : Cell k → Col) = flatB := by
  funext x
  rw [shiftBy_map_apply]
  rfl

theorem shiftBy_neg_map (a : Cell k → Col) :
    (CellSym.shiftBy (-w)).map ((CellSym.shiftBy w).map a) = a := by
  funext x
  rw [shiftBy_map_apply, shiftBy_map_apply, sub_neg_eq_add, add_sub_cancel_right]

theorem image_shiftBy_neg (G : Finset (Cell k → Col)) :
    (G.image (CellSym.shiftBy w).map).image (CellSym.shiftBy (-w)).map = G := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := G)]
  exact image_congr fun a _ ↦ shiftBy_neg_map w a

theorem image_cell_neg (Q : Finset (Site k)) :
    (Q.image (CellSym.shiftBy w).ρ).image (CellSym.shiftBy (-w)).ρ = Q :=
  image_add_neg w Q

theorem shiftBy_allowed (Q : Finset (Site k)) (M : ℕ) (G : Finset (Cell k → Col)) :
    IsAllowed (Q.image (CellSym.shiftBy w).ρ) M (G.image (CellSym.shiftBy w).map) ↔
      IsAllowed Q M G := by
  refine ⟨fun h ↦ ?_, (CellSym.shiftBy w).isAllowed_map rfl⟩
  have := (CellSym.shiftBy (-w)).isAllowed_map rfl h
  rwa [image_cell_neg, image_shiftBy_neg] at this

/-! ## The feet -/

theorem footLinked_shift {F : Finset (Site k)} (h : FootLinked F) :
    FootLinked (F.image fun x ↦ x + w) := by
  intro B hB hne hne'
  have back : (B.image fun x ↦ x + -w) ⊆ F := by
    have := image_subset_image (f := fun x ↦ x + -w) hB
    rwa [image_add_neg] at this
  have e : (F.image fun x ↦ x + w) \ B = (F \ B.image fun x ↦ x + -w).image fun x ↦ x + w := by
    have e' : (B.image fun x ↦ x + -w).image (fun x ↦ x + w) = B := by
      have := image_add_neg (-w) B
      rwa [neg_neg] at this
    conv_lhs => rw [← e']
    rw [image_sdiff _ _ (add_left_injective w)]
  obtain ⟨a, ha, b, hb, hab⟩ := h _ back (hne.image _) (by
    rw [e] at hne'
    exact image_nonempty.1 hne')
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
  refine ⟨a + w, e ▸ mem_image_of_mem _ ha, c, hc, ?_⟩
  have h₁ := Groups.mem_cube.1 hab
  refine Groups.mem_cube.2 (le_trans (le_of_eq ?_) h₁)
  have := (CellSym.shiftBy w).gap a (c + -w)
  change Groups.gap (a + w) (c + -w + w) = Groups.gap a (c + -w) at this
  rwa [neg_add_cancel_right] at this

theorem feet_shift {Q : Finset (Site k)} {H : ℕ} {F : Finset (Site k)}
    (h : F ∈ Phi Q H) : (F.image fun x ↦ x + w) ∈ Phi (Q.image fun x ↦ x + w) H := by
  obtain ⟨hF, hne, hl⟩ := mem_filter.1 h
  obtain ⟨K, hK, rfl⟩ := mem_image.1 hF
  refine mem_filter.2 ⟨mem_image.2 ⟨shiftC (Fin.cons 0 w) K, mem_powerset.2 ?_, ?_⟩,
    hne.image _, footLinked_shift w hl⟩
  · rw [cylinder_translate]
    exact shiftC_subset_contours _ (mem_powerset.1 hK)
  · rw [foot_shiftC, Fin.tail_cons]

theorem phi_shift (Q : Finset (Site k)) (H : ℕ) :
    Phi (Q.image (CellSym.shiftBy w).ρ) H = (Phi Q H).image (image (CellSym.shiftBy w).ρ) := by
  change Phi (Q.image fun x ↦ x + w) H = (Phi Q H).image (image fun x ↦ x + w)
  ext F
  rw [mem_image]
  constructor
  · intro h
    refine ⟨F.image fun x ↦ x + -w, ?_, ?_⟩
    · have := feet_shift (-w) h
      rwa [image_add_neg] at this
    · have := image_add_neg (-w) F
      rwa [neg_neg] at this
  · rintro ⟨G, hG, rfl⟩
    exact feet_shift w hG

/-! ## The factors of the feet -/

section Factors

variable {H L M Rm : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} {β : ℝ}

theorem image_biUnion_shift (S : Finset (Cell k → Col)) (T : Finset (Finset (Cell k → Col))) :
    S.image (CellSym.shiftBy w).map ∪ (T.image (image (CellSym.shiftBy w).map)).biUnion id =
      (S ∪ T.biUnion id).image (CellSym.shiftBy w).map := by
  rw [image_union, image_biUnion, biUnion_image]
  rfl

theorem fC_shift (hk : 2 ≤ k) {g₀ : Cell k → ℤ} {T : Finset (Finset (Cell k → Col))}
    (h : IsFamily g₀ b₀ (S ∪ T.biUnion id)) (F : Finset (Site k)) :
    fC H (Q.image (CellSym.shiftBy w).ρ) β ((CellSym.shiftBy w).map b₀)
        (S.image (CellSym.shiftBy w).map) (F.image (CellSym.shiftBy w).ρ)
        (T.image (image (CellSym.shiftBy w).map)) = fC H Q β b₀ S F T := by
  have e : spinC ((CellSym.shiftBy w).map b₀) (S.image (CellSym.shiftBy w).map)
      (T.image (image (CellSym.shiftBy w).map)) =
      fun y ↦ spinC b₀ S T (y - (Fin.cons 0 w : Site (k + 1))) := by
    funext y
    have t : (Fin.tail (y - (Fin.cons 0 w : Site (k + 1))) : Site k) = Fin.tail y - w := by
      funext i
      simp only [Fin.tail, Pi.sub_apply, Fin.cons_succ]
    have z : (y - (Fin.cons 0 w : Site (k + 1))) 0 = y 0 := by
      rw [Pi.sub_apply, Fin.cons_zero, sub_zero]
    have c := (shiftBase w).compose_map hk h (Fin.tail y - w)
    change compose ((CellSym.shiftBy w).map b₀) ((S ∪ T.biUnion id).image (CellSym.shiftBy w).map)
      (Fin.tail y - w + w) = compose b₀ (S ∪ T.biUnion id) (Fin.tail y - w) at c
    rw [sub_add_cancel] at c
    unfold spinC spinsOf
    rw [image_biUnion_shift, c, t, z]
  unfold fC
  rw [e]
  exact fval_translate w β Q H H (H / 4) (spinC b₀ S T) F

/-- The translation is a symmetry of the gas. -/
noncomputable def shiftSym (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) :
    WallSym H M β Q b₀ ((CellSym.shiftBy w).map b₀) S where
  ρ := (CellSym.shiftBy w).ρ
  τ := (CellSym.shiftBy w).map
  flat := shiftBy_flatB w
  plaqs := (CellSym.shiftBy w).plaqs_map
  plaqs_base := (CellSym.shiftBy w).plaqs_map b₀
  gap := (CellSym.shiftBy w).gap
  dist := (CellSym.shiftBy w).dist
  support b _ u := (CellSym.shiftBy w).support_map b u
  allowed := shiftBy_allowed w Q M
  excess := (CellSym.shiftBy w).groupExcess_map
  phi := phi_shift w Q H
  fval T hT F _ := by
    obtain ⟨-, -, -, -, -, -, hf, -⟩ := exists_interface hk h hT
    exact fC_shift w hk hf F
  fval_flat T hT F _ := by
    obtain ⟨-, -, -, -, -, -, hf, -⟩ := exists_interface hk (flat_env_room hk h) hT
    have e := fC_shift (Q := Q) (H := H) (β := β) (S := ∅) w hk hf F
    rw [shiftBy_flatB, image_empty] at e
    exact e

/-- **L5 (i).**  `Θ_R` is invariant under translations. -/
theorem theta_shift (hk : 2 ≤ k) {g' : Cell k → ℤ} (h : Env g Q H L M Rm b₀ S)
    (h' : Env g' (Q.image fun x ↦ x + w) H L M Rm ((CellSym.shiftBy w).map b₀)
      (S.image (CellSym.shiftBy w).map)) (R : Finset (Site k)) :
    Theta g' (Q.image fun x ↦ x + w) H M β ((CellSym.shiftBy w).map b₀)
        (S.image (CellSym.shiftBy w).map) (R.image fun x ↦ x + w) =
      Theta g Q H M β b₀ S R := by
  have f := flat_env_room hk h
  have f' := flat_env_room hk h'
  have e₁ : (flatB : Cell k → Col) = (CellSym.shiftBy w).map flatB := (shiftBy_flatB w).symm
  refine (shiftSym (β := β) w hk h).theta_map h h' hk R ?_
  have := (shiftSym (β := β) w hk f).clC_map (g' := fun _ ↦ 0) f
    (show Env (fun _ ↦ 0) (Q.image (CellSym.shiftBy w).ρ) H L M Rm
        ((CellSym.shiftBy w).map flatB) ((∅ : Finset (Cell k → Col)).image (CellSym.shiftBy w).map)
      by
        rw [shiftBy_flatB, image_empty]
        exact f') hk R
  change clC (fun _ ↦ 0) (Q.image (CellSym.shiftBy w).ρ) H M β ((CellSym.shiftBy w).map flatB)
      ((∅ : Finset (Cell k → Col)).image (CellSym.shiftBy w).map)
      (R.image (CellSym.shiftBy w).ρ) = clC (fun _ ↦ 0) Q H M β flatB ∅ R at this
  rwa [shiftBy_flatB, image_empty] at this

end Factors

end ColdIsing.Stepped
