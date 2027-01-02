/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.FlipJunction
public import ColdIsingBox.Stepped.FieldDeco

/-!
# `Θ` between two clear times depends on the field between them only
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site)

variable {s A B : ℤ} {σ σ' : ℤ → ℤ} {a a' : Cell 2 → Col} {r N₀ : ℕ} {R : Finset (Cell 2)}
  {g g' : Cell 2 → ℤ} {Q Q₀ : Finset (Site 2)} {H L M Rm : ℕ} {β : ℝ}

/-- The load of a cell depends on the field within three times of it. -/
theorem plaqs_agree (h : NearPath s σ a) (h' : NearPath s σ' a') {u : Cell 2}
    (agree : ∀ x, tm s u - 3 ≤ tm s x → tm s x ≤ tm s u + 3 → a x = a' x) :
    Groups.plaqs a u = Groups.plaqs a' u := by
  have same : ∀ p : Piece 2, u ∈ near {p} → ∀ x ∈ cellsOf p, a x = a' x := by
    intro p hp x hx
    have t := ptime_near (s := s) hp
    have c := tm_cellsOf (s := s) hx
    exact agree x (by omega) (by omega)
  have set : badAround a u = badAround a' u := by
    ext p
    rw [mem_badAround, mem_badAround]
    exact and_congr_left fun hp ↦ bad_congr (same p hp)
  rw [plaqs_eq_sum h, plaqs_eq_sum h', set]
  refine sum_congr rfl fun p hp ↦ plates_congr (same p ?_)
  exact (mem_badAround.1 hp).2

/-- Farness from a small group between two clear times only needs the field between them. -/
theorem far_inner (h : NearPath s σ a) (h' : NearPath s σ' a') (ca : Clear r N₀ s a' ∅ A)
    (cb : Clear r N₀ s a' ∅ B) (agree : ∀ x, A ≤ tm s x → tm s x ≤ B → a x = a' x)
    (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r) {G : Finset (Cell 2 → Col)}
    (inside : ∀ u', Groups.load Groups.plaqs G u' ≠ 0 → A + r < tm s u' ∧ tm s u' < B - r)
    (small : ∀ u', Groups.load Groups.plaqs G u' ≤ N₀)
    (far : ∀ u u', Groups.plaqs a u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
      Groups.root 2 (Groups.plaqs a u) +
        Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u') :
    ∀ u u', Groups.plaqs a' u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
      Groups.root 2 (Groups.plaqs a' u) +
        Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u' := by
  intro u u' hu hu'
  have i := inside u' hu'
  rcases le_or_gt (tm s u) (A + 3) with low | low
  · exact far_of_before ca big (by omega) i.1 (small u') room
  rcases le_or_gt (B - 3) (tm s u) with high | high
  · exact far_of_beyond cb big (by omega) i.2 (small u') room
  have e : Groups.plaqs a u = Groups.plaqs a' u :=
    plaqs_agree h h' fun x x1 x2 ↦ agree x (by omega) (by omega)
  rw [← e] at hu ⊢
  exact far u u' hu hu'

/-- **`Θ_R` between two clear times.** -/
theorem theta_inner (ga : Good s σ a) (gb : Good s σ' a') (c1 : Clear r N₀ s a ∅ A)
    (c2 : Clear r N₀ s a ∅ B) (c1' : Clear r N₀ s a' ∅ A) (c2' : Clear r N₀ s a' ∅ B)
    (agree : ∀ x, A ≤ tm s x → tm s x ≤ B → a x = a' x)
    (h : Env g Q H L M Rm (rest a) (family a)) (h' : Env g' Q H L M Rm (rest a') (family a'))
    (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r)
    (inside : ∀ w ∈ R, A + r < tm s w ∧ tm s w < B - r) (card : R.card ≤ N₀) :
    Theta g Q H M β (rest a) (family a) R = Theta g' Q H M β (rest a') (family a') R := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have conf : IsConfig _ a := ⟨ga.near.column, ga.near.finite⟩
  have conf' : IsConfig _ a' := ⟨gb.near.column, gb.near.finite⟩
  have part : compose (rest a) (family a) = a := compose_family P conf ga.few
  have part' : compose (rest a') (family a') = a' := compose_family P conf' gb.few
  have load : Groups.load Groups.plaqs (insert (rest a) (family a)) = Groups.plaqs a :=
    funext fun u ↦ load_config conf ga.few u
  have load' : Groups.load Groups.plaqs (insert (rest a') (family a')) = Groups.plaqs a' :=
    funext fun u ↦ load_config conf' gb.few u
  refine theta_local le_rfl h h' R (fun u hu y hy ↦ ?_) fun G hG fat ↦ ?_
  · rw [part, part']
    have i := inside u hu
    have h0 := abs_le.1 (hy 0)
    have h1 := abs_le.1 (hy 1)
    refine agree y ?_ ?_ <;>
    · unfold tm at i ⊢
      omega
  · have confG : ∀ c ∈ G, IsConfig 0 c := fun c hc ↦ (hG.separate.1 c hc).config
    have loads := load_of_fat confG fat card
    have into : ∀ u', Groups.load Groups.plaqs G u' ≠ 0 → A + r < tm s u' ∧ tm s u' < B - r :=
      fun u' n ↦ inside u' (loads u' n).1
    have small : ∀ u', Groups.load Groups.plaqs G u' ≤ N₀ := fun u' ↦ by
      by_cases n : Groups.load Groups.plaqs G u' = 0
      · omega
      · exact (loads u' n).2
    rw [farApart_iff_loads, farApart_iff_loads, load, load']
    exact ⟨far_inner ga.near gb.near c1' c2' agree big room into small,
      far_inner gb.near ga.near c1 c2 (fun x l u ↦ (agree x l u).symm) big room into small⟩

/-- **The symmetric `Θ_R` between two clear times.** -/
theorem thetas_inner (ga : Good s σ a) (gb : Good s σ' a') (c1 : Clear r N₀ s a ∅ A)
    (c2 : Clear r N₀ s a ∅ B) (c1' : Clear r N₀ s a' ∅ A) (c2' : Clear r N₀ s a' ∅ B)
    (agree : ∀ x, A ≤ tm s x → tm s x ≤ B → a x = a' x)
    (h : Env g Q H L M Rm (rest a) (family a)) (h' : Env g' Q H L M Rm (rest a') (family a'))
    (rm : Room H (Rm + 1)) (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r)
    (inside : ∀ w ∈ R, A + r < tm s w ∧ tm s w < B - r) (card : R.card ≤ N₀) :
    Thetas g Q H L M β (rest a) (family a) R = Thetas g' Q H L M β (rest a') (family a') R := by
  have first := theta_inner (β := β) ga gb c1 c2 c1' c2' agree h h' big room inside card
  obtain ⟨τ, f1⟩ := good_flipField ((L : ℤ) + 2) ga
  obtain ⟨τ', f2⟩ := good_flipField ((L : ℤ) + 2) gb
  have e := family_flipField ((L : ℤ) + 2) ga.near ga.few
  have e' := family_flipField ((L : ℤ) + 2) gb.near gb.few
  have f := flip_env le_rfl h rm
  have f' := flip_env le_rfl h' rm
  rw [← e.1, ← e.2] at f
  rw [← e'.1, ← e'.2] at f'
  have second := theta_inner (β := β) f1 f2 (clear_flipField _ c1) (clear_flipField _ c2)
    (clear_flipField _ c1') (clear_flipField _ c2')
    (fun x l u ↦ by
      rw [flipField_apply, flipField_apply, agree _ (by rwa [flip_tm]) (by rwa [flip_tm])])
    f f' big room (R := R.image (flipB ((L : ℤ) + 2)).σ.ρ) (fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
      rw [flip_tm]
      exact inside x hx) (card_image_le.trans card)
  rw [e.1, e.2, e'.1, e'.2] at second
  unfold Thetas ThetaF
  rw [first, second]

/-- The same for the value over any environment of the reference box. -/
theorem thAt_inner (ga : Good s σ a) (gb : Good s σ' a') (c1 : Clear r N₀ s a ∅ A)
    (c2 : Clear r N₀ s a ∅ B) (c1' : Clear r N₀ s a' ∅ A) (c2' : Clear r N₀ s a' ∅ B)
    (agree : ∀ x, A ≤ tm s x → tm s x ≤ B → a x = a' x) (h : HasEnv Q₀ H L M a)
    (h' : HasEnv Q₀ H L M a') (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r)
    (inside : ∀ w ∈ R, A + r < tm s w ∧ tm s w < B - r) (card : R.card ≤ N₀) :
    thAt Q₀ H L M β a R = thAt Q₀ H L M β a' R := by
  obtain ⟨g, Rm, e, rm, eq⟩ := thAt_eq (β := β) h R
  obtain ⟨g', Rm', e', rm', eq'⟩ := thAt_eq (β := β) h' R
  obtain ⟨g₁, g₂, Rc, f, f', rc⟩ := HasEnv.common h h'
  have same : ∀ {g g' : Cell 2 → ℤ} {Rm : ℕ} {c : Cell 2 → Col},
      Env g Q₀ H L M Rm (rest c) (family c) → Env g' Q₀ H L M Rm (rest c) (family c) →
      Room H (Rm + 1) → Thetas g Q₀ H L M β (rest c) (family c) R =
        Thetas g' Q₀ H L M β (rest c) (family c) R := by
    intro g g' Rm c e1 e2 r1
    have f1 := flip_env le_rfl e1 r1
    have f2 := flip_env le_rfl e2 r1
    unfold Thetas ThetaF
    rw [theta_local le_rfl e1 e2 R (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl),
      theta_local le_rfl f1 f2 _ (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl)]
  have raise : ∀ {g g' : Cell 2 → ℤ} {R1 R2 : ℕ} {c : Cell 2 → Col},
      Env g Q₀ H L M R1 (rest c) (family c) → Room H (R1 + 1) →
      Env g' Q₀ H L M R2 (rest c) (family c) → Room H (R2 + 1) →
      Thetas g Q₀ H L M β (rest c) (family c) R =
        Thetas g' Q₀ H L M β (rest c) (family c) R := by
    intro g g' R1 R2 c e1 r1 e2 r2
    have room' : Room H (max R1 R2 + 1) := by
      rcases le_total R1 R2 with q | q
      · rwa [max_eq_right q]
      · rwa [max_eq_left q]
    have room'' : Room H (max R1 R2) := by
      rcases le_total R1 R2 with q | q
      · rw [max_eq_right q]
        exact e2.room
      · rw [max_eq_left q]
        exact e1.room
    exact same (e1.raise (le_max_left _ _) room'') (e2.raise (le_max_right _ _) room'') room'
  rw [eq, eq', raise e rm f rc, raise e' rm' f' rc]
  exact thetas_inner ga gb c1 c2 c1' c2' agree f f' rc big room inside card

/-- **`Θ♭` between two clear times.** -/
theorem thRaw_inner (ga : Good s σ a) (gb : Good s σ' a') (c1 : Clear r N₀ s a ∅ A)
    (c2 : Clear r N₀ s a ∅ B) (c1' : Clear r N₀ s a' ∅ A) (c2' : Clear r N₀ s a' ∅ B)
    (agree : ∀ x, A ≤ tm s x → tm s x ≤ B → a x = a' x)
    (h : HasEnv Q₀ H L M fun x ↦ a (x + pin Q₀ R))
    (h' : HasEnv Q₀ H L M fun x ↦ a' (x + pin Q₀ R)) (big : 4 * Real.sqrt N₀ + 10 < r)
    (room : 4 ≤ r) (inside : ∀ w ∈ R, A + r < tm s w ∧ tm s w < B - r) (card : R.card ≤ N₀) :
    thRaw Q₀ H L M β a R = thRaw Q₀ H L M β a' R := by
  obtain ⟨v, hv⟩ : ∃ v, v = pin Q₀ R := ⟨_, rfl⟩
  have field : ∀ c : Cell 2 → Col, (fun x ↦ c (x + pin Q₀ R)) = (tr (-v)).map c := by
    intro c
    funext x
    rw [tr_apply, sub_neg_eq_add, hv]
  unfold thRaw
  rw [field] at h h' ⊢
  rw [field]
  rw [← hv]
  have e : (-v) 0 - (-v) 1 = -(v 0 - v 1) := by
    simp only [Pi.neg_apply]
    ring
  have tmv : ∀ x : Cell 2, tm s (x - v) = tm s x - (v 0 - v 1) := by
    intro x
    unfold tm
    simp only [Pi.sub_apply]
    ring
  have tmv' : ∀ x : Cell 2, tm s (x + v) = tm s x + (v 0 - v 1) := by
    intro x
    unfold tm
    simp only [Pi.add_apply]
    ring
  have m : ∀ {c : Cell 2 → Col} {t : ℤ}, Clear r N₀ s c ∅ t →
      Clear r N₀ s ((tr (-v)).map c) ∅ (t + -(v 0 - v 1)) := by
    intro c t hc
    rw [← e]
    exact clear_tr (w := -v) hc
  refine thAt_inner (A := A + -(v 0 - v 1)) (B := B + -(v 0 - v 1)) (ga.tr (-v)) (gb.tr (-v))
    (m c1) (m c2) (m c1') (m c2') (fun x l u ↦ ?_) h h' big room (fun w hw ↦ ?_)
    (card_image_le.trans card)
  · rw [tr_apply, tr_apply, sub_neg_eq_add]
    have := tmv' x
    exact agree _ (by omega) (by omega)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    have := inside y hy
    rw [tmv]
    omega

end ColdIsing.Stepped
