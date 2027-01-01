/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Mirror
public import ColdIsingBox.Stepped.Translate
public import ColdIsingBox.Stepped.ThetaJunction
public import ColdIsingBox.Stepped.Sym

/-!
# The symmetric `Θ` before and after a junction

The flipped field of a glued field is the glued field of the flipped fields, because the flip
keeps the time.  So the symmetric `Θ` is local at junctions as well.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site)

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b c : Cell 2 → Col} {r N₀ : ℕ} {R : Finset (Cell 2)}

/-- The flipped field. -/
noncomputable abbrev flipField (n : ℤ) (a : Cell 2 → Col) : Cell 2 → Col := (flipB n).τ.map a

theorem flip_tm (n : ℤ) (x : Cell 2) : tm s ((flipB n).σ.ρ x) = tm s x := by
  simp only [tm, flip_rho_apply, show (0 : Fin 2).rev = 1 from rfl,
    show (1 : Fin 2).rev = 0 from rfl]
  ring

theorem flipField_apply (n : ℤ) (x : Cell 2) :
    flipField n a x = mirrorCol 1 (a ((flipB n).σ.ρ x)) := by
  change (flipB (k := 2) n).τ.κ (a ((flipB (k := 2) n).τ.ρ.symm x)) = _
  rw [flip_base_kappa, (flipB (k := 2) n).ρ_eq, flip_rho_symm]

theorem flipField_glue (n : ℤ) : flipField n (glue s j a b) = glue s j (flipField n a) (flipField n b) := by
  funext x
  unfold glue
  rw [flipField_apply, flipField_apply, flipField_apply, flip_tm]
  split_ifs <;> rfl

theorem flipField_eq (n : ℤ) : flipField n a = (tr ![n, n]).map (mir.map a) := by
  funext x
  rw [flipField_apply, tr_apply, mir_apply]
  congr 2
  funext i
  rw [flip_rho_apply, mirrorCell_apply]
  simp only [Pi.sub_apply]
  have : (![n, n] : Cell 2) i.rev = n := by
    fin_cases i <;> rfl
  rw [this]
  ring

theorem good_flipField (n : ℤ) (h : Good s σ a) : ∃ σ', Good s σ' (flipField n a) := by
  rw [flipField_eq]
  exact ⟨_, (good_mir h).tr ![n, n]⟩

theorem clear_flipField (n : ℤ) (h : Clear r N₀ s a ∅ j) : Clear r N₀ s (flipField n a) ∅ j := by
  rw [flipField_eq]
  have c := clear_tr (w := ![n, n]) (clear_mir h)
  have e : (![n, n] : Cell 2) 0 - (![n, n] : Cell 2) 1 = 0 := by simp
  rwa [e, add_zero] at c

/-- The base and the walls of the flipped field. -/
theorem family_flipField (n : ℤ) (h : NearPath s σ a) (fw : FewWalls a) :
    rest (flipField n a) = (flipB n).τ.map (rest a) ∧
      family (flipField n a) = (family a).image (flipB n).σ.map := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have ha : IsConfig (diagH s σ) a := ⟨h.column, h.finite⟩
  have fam := isFamily_family P ha fw
  have fam' := (flipB (k := 2) n).isFamily_map (g' := flipG n (diagH s σ))
    (fun x ↦ flip_base_flat (g := diagH s σ) n x) fam
  have comp : compose ((flipB n).τ.map (rest a)) ((family a).image (flipB n).σ.map) =
      flipField n a := by
    funext x
    obtain ⟨y, rfl⟩ := (flipB (k := 2) n).σ.ρ.surjective x
    rw [(flipB (k := 2) n).compose_map le_rfl fam, compose_family P ha fw]
    exact ((flipB (k := 2) n).base_map_apply a y).symm
  have back := config_of_family P fam'
  rw [comp] at back
  exact ⟨back.2.2.1, back.2.2.2⟩

/-- A junction of two good fields flips to a joint. -/
theorem joint_flipField (n : ℤ) (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a)
    (gb : Good s τ b) : ∃ σ' τ', Joint r N₀ s j σ' τ' (flipField n a) (flipField n b) := by
  obtain ⟨σ', ha⟩ := good_flipField n ga
  obtain ⟨τ', hb⟩ := good_flipField n gb
  have K : Junction r N₀ s j σ' τ' (flipField n a) (flipField n b) := by
    refine ⟨J.room, J.load, ha.near, hb.near, fun x hx ↦ ?_,
      clear_flipField n J.clear_left, clear_flipField n J.clear_right⟩
    rw [flipField_apply, flipField_apply, J.agree _ (by rw [flip_tm]; exact hx)]
  exact ⟨σ', τ', K.joint ha.tail hb.tail⟩

variable {g g' : Cell 2 → ℤ} {Q : Finset (Site 2)} {H L M Rm : ℕ} {β : ℝ}

/-- **The symmetric `Θ_R` before a junction.** -/
theorem thetas_left (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b)
    (h : Env g Q H L M Rm (rest (glue s j a b)) (family (glue s j a b)))
    (h' : Env g' Q H L M Rm (rest a) (family a)) (rm : Room H (Rm + 1))
    (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r) (left : ∀ w ∈ R, tm s w < j - r)
    (card : R.card ≤ N₀) :
    Thetas g Q H L M β (rest (glue s j a b)) (family (glue s j a b)) R =
      Thetas g' Q H L M β (rest a) (family a) R := by
  have K := J.joint ga.tail gb.tail
  have first := theta_left (β := β) K h h' big room left card
  obtain ⟨σ', τ', F⟩ := joint_flipField ((L : ℤ) + 2) J ga gb
  have e := family_flipField ((L : ℤ) + 2) K.toJunction.near K.few
  have ea := family_flipField ((L : ℤ) + 2) ga.near ga.few
  rw [flipField_glue] at e
  have f := flip_env le_rfl h rm
  have f' := flip_env le_rfl h' rm
  rw [← e.1, ← e.2] at f
  rw [← ea.1, ← ea.2] at f'
  have second := theta_left (β := β) F f f' big room
    (R := R.image (flipB ((L : ℤ) + 2)).σ.ρ) (fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
      rw [flip_tm]
      exact left x hx) (card_image_le.trans card)
  rw [e.1, e.2, ea.1, ea.2] at second
  unfold Thetas ThetaF
  rw [first, second]

/-- **The symmetric `Θ_R` after a junction.** -/
theorem thetas_right (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b)
    (h : Env g Q H L M Rm (rest (glue s j a b)) (family (glue s j a b)))
    (h' : Env g' Q H L M Rm (rest b) (family b)) (rm : Room H (Rm + 1))
    (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r) (right : ∀ w ∈ R, j + r < tm s w)
    (card : R.card ≤ N₀) :
    Thetas g Q H L M β (rest (glue s j a b)) (family (glue s j a b)) R =
      Thetas g' Q H L M β (rest b) (family b) R := by
  have K := J.joint ga.tail gb.tail
  have first := theta_right (β := β) K h h' big room right card
  obtain ⟨σ', τ', F⟩ := joint_flipField ((L : ℤ) + 2) J ga gb
  have e := family_flipField ((L : ℤ) + 2) K.toJunction.near K.few
  have eb := family_flipField ((L : ℤ) + 2) gb.near gb.few
  rw [flipField_glue] at e
  have f := flip_env le_rfl h rm
  have f' := flip_env le_rfl h' rm
  rw [← e.1, ← e.2] at f
  rw [← eb.1, ← eb.2] at f'
  have second := theta_right (β := β) F f f' big room
    (R := R.image (flipB ((L : ℤ) + 2)).σ.ρ) (fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
      rw [flip_tm]
      exact right x hx) (card_image_le.trans card)
  rw [e.1, e.2, eb.1, eb.2] at second
  unfold Thetas ThetaF
  rw [first, second]

end ColdIsing.Stepped
