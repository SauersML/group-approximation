/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.FieldDeco

/-!
# `q_R` only sees the field between two clear times around `R` (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s t₀ t₁ : ℤ} {σ τ : ℤ → ℤ} {a b : Cell 2 → Col} {r N₀ rm : ℕ} {R : Finset (Cell 2)}
  {Q₀ : Finset (Site 2)} {H L M : ℕ} {β c : ℝ}

/-- Two fields which agree between two times, clear in both. -/
structure Same (r N₀ : ℕ) (s t₀ t₁ : ℤ) (a b : Cell 2 → Col) : Prop where
  room : 7 ≤ r
  agree : ∀ x, t₀ ≤ tm s x → tm s x ≤ t₁ → a x = b x
  left₁ : Clear r N₀ s a ∅ t₀
  right₁ : Clear r N₀ s a ∅ t₁
  left₂ : Clear r N₀ s b ∅ t₀
  right₂ : Clear r N₀ s b ∅ t₁

/-- The cells of `R` are more than `r` inside. -/
def StripInside (r : ℕ) (s t₀ t₁ : ℤ) (R : Finset (Cell 2)) : Prop :=
  ∀ w ∈ R, t₀ + r < tm s w ∧ tm s w < t₁ - r

/-- A large load does not reach a cell far before a clear time from beyond it. -/
theorem not_big_before {e : Cell 2 → Col} {j : ℤ} (cl : Clear r N₀ s e ∅ j) {u w : Cell 2}
    (hu : j - 4 < tm s u) (hw : tm s w < j - r) (r4 : 4 ≤ r) (big : N₀ < Groups.plaqs e u) :
    ¬(Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs e u) := by
  intro g
  obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u w (m := j - r) (Or.inr ⟨hw.le, by omega⟩)
  exact cl.quiet u v big (abs_le.2 (by omega)) (le_trans (by exact_mod_cast gv) g)

/-- The same on the other side. -/
theorem not_big_after {e : Cell 2 → Col} {j : ℤ} (cl : Clear r N₀ s e ∅ j) {u w : Cell 2}
    (hu : tm s u < j + 4) (hw : j + r < tm s w) (r4 : 4 ≤ r) (big : N₀ < Groups.plaqs e u) :
    ¬(Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs e u) := by
  intro g
  obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u w (m := j + r) (Or.inl ⟨by omega, hw.le⟩)
  exact cl.quiet u v big (abs_le.2 (by omega)) (le_trans (by exact_mod_cast gv) g)

theorem Same.plaqs (h : Same r N₀ s t₀ t₁ a b) (na : NearPath s σ a) (nb : NearPath s τ b)
    {u : Cell 2} (l : t₀ + 4 ≤ tm s u) (g : tm s u ≤ t₁ - 4) :
    Groups.plaqs a u = Groups.plaqs b u := by
  have c : ∀ p : Piece 2, u ∈ Walls.near {p} → ∀ x ∈ cellsOf p, a x = b x := by
    intro p hp x hx
    have := ptime_near (s := s) hp
    have := tm_cellsOf (s := s) hx
    exact h.agree x (by omega) (by omega)
  have set : badAround a u = badAround b u := by
    ext p
    rw [mem_badAround, mem_badAround]
    exact and_congr_left fun hp ↦ bad_congr (c p hp)
  rw [plaqs_eq_sum na, plaqs_eq_sum nb, set]
  exact sum_congr rfl fun p hp ↦ plates_congr (c p (mem_badAround.1 hp).2)

theorem Same.relBig (h : Same r N₀ s t₀ t₁ a b) (na : NearPath s σ a) (nb : NearPath s τ b)
    (ins : StripInside r s t₀ t₁ R) :
    relBig N₀ R (Groups.plaqs a) = relBig N₀ R (Groups.plaqs b) := by
  have room := h.room
  ext ⟨u, w⟩
  change (w ∈ R ∧ _ ∧ _) ↔ (w ∈ R ∧ _ ∧ _)
  refine and_congr_right fun hw ↦ ?_
  obtain ⟨w0, w1⟩ := ins w hw
  rcases lt_or_ge (tm s u) (t₀ + 4) with lo | lo
  · exact iff_of_false (fun k ↦ not_big_after h.left₁ lo w0 (by omega) k.1 k.2)
      (fun k ↦ not_big_after h.left₂ lo w0 (by omega) k.1 k.2)
  rcases lt_or_ge (t₁ - 4) (tm s u) with hi | hi
  · exact iff_of_false (fun k ↦ not_big_before h.right₁ hi w1 (by omega) k.1 k.2)
      (fun k ↦ not_big_before h.right₂ hi w1 (by omega) k.1 k.2)
  rw [h.plaqs na nb lo hi]

theorem Same.nR (h : Same r N₀ s t₀ t₁ a b) (na : NearPath s σ a) (nb : NearPath s τ b)
    (wide : 2 * rm + 8 ≤ r) (ins : StripInside r s t₀ t₁ R) : nR rm N₀ a R = nR rm N₀ b R := by
  unfold Stepped.nR
  rw [h.relBig na nb ins]
  congr 2
  refine relPlaq_congr fun p hp x hx ↦ ?_
  obtain ⟨w, hw, t1, t2⟩ := near_time (s := s) hp
  have := tm_cellsOf (s := s) hx
  obtain ⟨w0, w1⟩ := ins w hw
  exact h.agree x (by omega) (by omega)

/-- A small group inside sees only the field between the two times. -/
theorem Same.far (h : Same r N₀ s t₀ t₁ a b) (na : NearPath s σ a) (nb : NearPath s τ b)
    (big : 4 * Real.sqrt N₀ + 10 < r) {f : Cell 2 → ℕ}
    (ins : ∀ u, f u ≠ 0 → t₀ + r < tm s u ∧ tm s u < t₁ - r) (small : ∀ u, f u ≤ N₀) :
    (∀ u u', Groups.plaqs a u ≠ 0 → f u' ≠ 0 →
        Groups.root 2 (Groups.plaqs a u) + Groups.root 2 (f u') < dist u u') ↔
      ∀ u u', Groups.plaqs b u ≠ 0 → f u' ≠ 0 →
        Groups.root 2 (Groups.plaqs b u) + Groups.root 2 (f u') < dist u u' := by
  have room := h.room
  have r4 : 4 ≤ r := by omega
  refine forall₂_congr fun u u' ↦ ?_
  rcases lt_or_ge (tm s u) (t₀ + 4) with lo | lo
  · exact iff_of_true
      (fun _ n ↦ far_of_before h.left₁ big lo.le (ins u' n).1 (small u') r4)
      (fun _ n ↦ far_of_before h.left₂ big lo.le (ins u' n).1 (small u') r4)
  rcases lt_or_ge (t₁ - 4) (tm s u) with hi | hi
  · exact iff_of_true
      (fun _ n ↦ far_of_beyond h.right₁ big hi.le (ins u' n).2 (small u') r4)
      (fun _ n ↦ far_of_beyond h.right₂ big hi.le (ins u' n).2 (small u') r4)
  rw [h.plaqs na nb lo hi]

theorem Same.theta {g g' : Cell 2 → ℤ} {Rm : ℕ} (h : Same r N₀ s t₀ t₁ a b) (ga : Good s σ a)
    (gb : Good s τ b) (e : Env g Q₀ H L M Rm (rest a) (family a))
    (e' : Env g' Q₀ H L M Rm (rest b) (family b)) (big : 4 * Real.sqrt N₀ + 10 < r)
    (ins : StripInside r s t₀ t₁ R) (card : R.card ≤ N₀) :
    Theta g Q₀ H M β (rest a) (family a) R = Theta g' Q₀ H M β (rest b) (family b) R := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have room := h.room
  have ca : IsConfig (diagH s σ) a := ⟨ga.near.column, ga.near.finite⟩
  have cb : IsConfig (diagH s τ) b := ⟨gb.near.column, gb.near.finite⟩
  have whole : compose (rest a) (family a) = a := compose_family P ca ga.few
  have part : compose (rest b) (family b) = b := compose_family P cb gb.few
  refine theta_local le_rfl e e' R (fun u hu y hy ↦ ?_) fun G hG fat ↦ ?_
  · rw [whole, part]
    obtain ⟨w0, w1⟩ := ins u hu
    have h0 := abs_le.1 (hy 0)
    have h1 := abs_le.1 (hy 1)
    unfold tm at w0 w1
    refine h.agree y ?_ ?_ <;> (unfold tm; omega)
  · have conf : ∀ c ∈ G, IsConfig 0 c := fun c hc ↦ (hG.separate.1 c hc).config
    have loads := load_of_fat conf fat card
    have load : Groups.load Groups.plaqs (insert (rest a) (family a)) = Groups.plaqs a :=
      funext fun u ↦ load_config ca ga.few u
    have load' : Groups.load Groups.plaqs (insert (rest b) (family b)) = Groups.plaqs b :=
      funext fun u ↦ load_config cb gb.few u
    rw [farApart_iff_loads, farApart_iff_loads, load, load']
    exact h.far ga.near gb.near big (fun u' n ↦ ins u' (loads u' n).1) fun u' ↦ by
      by_cases n : Groups.load Groups.plaqs G u' = 0
      · omega
      · exact (loads u' n).2

theorem Same.flip (h : Same r N₀ s t₀ t₁ a b) (n : ℤ) :
    Same r N₀ s t₀ t₁ (flipField n a) (flipField n b) := by
  refine ⟨h.room, fun x l u ↦ ?_, clear_flipField n h.left₁, clear_flipField n h.right₁,
    clear_flipField n h.left₂, clear_flipField n h.right₂⟩
  rw [flipField_apply, flipField_apply, h.agree _ (by rw [flip_tm]; exact l)
    (by rw [flip_tm]; exact u)]

theorem Same.thAt (h : Same r N₀ s t₀ t₁ a b) (ga : Good s σ a) (gb : Good s τ b)
    (ea : HasEnv Q₀ H L M a) (eb : HasEnv Q₀ H L M b) (big : 4 * Real.sqrt N₀ + 10 < r)
    (ins : StripInside r s t₀ t₁ R) (card : R.card ≤ N₀) :
    thAt Q₀ H L M β a R = thAt Q₀ H L M β b R := by
  obtain ⟨g, Rm, e, rm', eq⟩ := thAt_eq (β := β) ea R
  obtain ⟨g', Rm', e', rm'', eq'⟩ := thAt_eq (β := β) eb R
  have room : Room H (max Rm Rm' + 1) := by
    rcases le_total Rm Rm' with q | q
    · rwa [max_eq_right q]
    · rwa [max_eq_left q]
  have room' : Room H (max Rm Rm') := by
    rcases le_total Rm Rm' with q | q
    · rw [max_eq_right q]
      exact e'.room
    · rw [max_eq_left q]
      exact e.room
  have k1 := e.raise (le_max_left _ _) room'
  have k2 := e'.raise (le_max_right _ _) room'
  have f1 := flip_env le_rfl k1 room
  have f2 := flip_env le_rfl k2 room
  have x1 := family_flipField ((L : ℤ) + 2) ga.near ga.few
  have x2 := family_flipField ((L : ℤ) + 2) gb.near gb.few
  rw [← x1.1, ← x1.2] at f1
  rw [← x2.1, ← x2.2] at f2
  obtain ⟨σ', ga'⟩ := good_flipField ((L : ℤ) + 2) ga
  obtain ⟨τ', gb'⟩ := good_flipField ((L : ℤ) + 2) gb
  have one := h.theta (β := β) ga gb k1 k2 big ins card
  have two := (h.flip ((L : ℤ) + 2)).theta (β := β) ga' gb' f1 f2 big
    (R := R.image (flipB ((L : ℤ) + 2)).σ.ρ) (fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
      rw [flip_tm]
      exact ins x hx) (card_image_le.trans card)
  rw [x1.1, x1.2, x2.1, x2.2] at two
  have same : ∀ {g₁ g₂ : Cell 2 → ℤ} {R1 R2 : ℕ} {d : Cell 2 → Col},
      Env g₁ Q₀ H L M R1 (rest d) (family d) → Room H (R1 + 1) →
      Env g₂ Q₀ H L M R2 (rest d) (family d) → Room H (R2 + 1) →
      Thetas g₁ Q₀ H L M β (rest d) (family d) R =
        Thetas g₂ Q₀ H L M β (rest d) (family d) R := by
    intro g₁ g₂ R1 R2 d e1 r1 e2 r2
    have q1 : Room H (max R1 R2 + 1) := by
      rcases le_total R1 R2 with q | q
      · rwa [max_eq_right q]
      · rwa [max_eq_left q]
    have q2 : Room H (max R1 R2) := by
      rcases le_total R1 R2 with q | q
      · rw [max_eq_right q]
        exact e2.room
      · rw [max_eq_left q]
        exact e1.room
    have j1 := e1.raise (le_max_left _ _) q2
    have j2 := e2.raise (le_max_right _ _) q2
    have m1 := flip_env le_rfl j1 q1
    have m2 := flip_env le_rfl j2 q1
    unfold Thetas ThetaF
    rw [theta_local le_rfl j1 j2 R (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl),
      theta_local le_rfl m1 m2 _ (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl)]
  rw [eq, eq', same e rm' k1 room, same e' rm'' k2 room]
  unfold Thetas ThetaF
  rw [one, two]

theorem Same.tr (h : Same r N₀ s t₀ t₁ a b) (w : Cell 2) :
    Same r N₀ s (t₀ + (w 0 - w 1)) (t₁ + (w 0 - w 1)) ((Stepped.tr w).map a)
      ((Stepped.tr w).map b) := by
  refine ⟨h.room, fun x l u ↦ ?_, clear_tr h.left₁, clear_tr h.right₁, clear_tr h.left₂,
    clear_tr h.right₂⟩
  rw [tr_apply, tr_apply]
  refine h.agree _ ?_ ?_ <;> (rw [tm_sub]; omega)

theorem Same.mirror (h : Same r N₀ s t₀ t₁ a b) :
    Same r N₀ s t₀ t₁ (mir.map a) (mir.map b) := by
  refine ⟨h.room, fun x l u ↦ ?_, clear_mir h.left₁, clear_mir h.right₁, clear_mir h.left₂,
    clear_mir h.right₂⟩
  rw [mir_apply, mir_apply, h.agree _ (by rw [tm_mirrorCell]; exact l)
    (by rw [tm_mirrorCell]; exact u)]

theorem Same.thRaw (h : Same r N₀ s t₀ t₁ a b) (ga : Good s σ a) (gb : Good s τ b)
    (ea : HasEnv Q₀ H L M fun x ↦ a (x + pin Q₀ R))
    (eb : HasEnv Q₀ H L M fun x ↦ b (x + pin Q₀ R)) (big : 4 * Real.sqrt N₀ + 10 < r)
    (ins : StripInside r s t₀ t₁ R) (card : R.card ≤ N₀) :
    thRaw Q₀ H L M β a R = thRaw Q₀ H L M β b R := by
  have move : ∀ d : Cell 2 → Col, (Stepped.tr (-pin Q₀ R)).map d = fun x ↦ d (x + pin Q₀ R) := by
    intro d
    funext x
    rw [tr_apply, sub_neg_eq_add]
  have h' := h.tr (-pin Q₀ R)
  have ga' := ga.tr (-pin Q₀ R)
  have gb' := gb.tr (-pin Q₀ R)
  rw [move, move] at h'
  rw [move] at ga' gb'
  unfold Stepped.thRaw
  refine h'.thAt ga' gb' ea eb big (fun w hw ↦ ?_) (card_image_le.trans card)
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
  obtain ⟨y0, y1⟩ := ins y hy
  rw [tm_sub]
  simp only [Pi.neg_apply]
  omega

/-- **`q_R` only sees the field between two clear times around `R`.** -/
theorem Same.qF (h : Same r N₀ s t₀ t₁ a b) (ga : Good s σ a) (gb : Good s τ b)
    (ea : Envs Q₀ H L M a R) (eb : Envs Q₀ H L M b R) (big : 4 * Real.sqrt N₀ + 10 < r)
    (wide : 2 * rm + 8 ≤ r) (ins : StripInside r s t₀ t₁ R) (card : R.card ≤ N₀) :
    qF Q₀ H L M rm N₀ β c a R = qF Q₀ H L M rm N₀ β c b R := by
  have one := h.thRaw (β := β) ga gb ea.1 eb.1 big ins card
  have two := h.mirror.thRaw (β := β) (good_mir ga) (good_mir gb) ea.2 eb.2 big
    (R := R.image mirrorCell) (fun w hw ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
      rw [tm_mirrorCell]
      exact ins y hy) (card_image_le.trans card)
  unfold Stepped.qF thMean
  rw [one, two, h.nR ga.near gb.near wide ins]

end ColdIsing.Stepped
