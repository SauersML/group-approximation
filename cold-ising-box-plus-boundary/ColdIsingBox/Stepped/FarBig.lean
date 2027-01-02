/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Strip
public import ColdIsingBox.Stepped.ThetaJunction

/-!
# Large sets across a clear time

A set of `n` cells which is more than `r + n` before a clear time sees only the field before it,
for every `n` (DESIGN-P7 section 12).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site)
open ColdIsing.Frame (IsAllowed)

variable {s j t₀ t₁ : ℤ} {σ τ : ℤ → ℤ} {a b e : Cell 2 → Col} {r N₀ d : ℕ}
  {G : Finset (Cell 2 → Col)} {R : Finset (Cell 2)}

/-- The square root of a load beyond `N₀` by at most `d`. -/
theorem sqrt_load_le {m : ℕ} (hm : m ≤ N₀ + d) :
    Real.sqrt m ≤ Real.sqrt N₀ + (d : ℝ) / 4 + 1 := by
  have a := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N₀)
  have b := Real.sqrt_nonneg (N₀ : ℝ)
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : (m : ℝ) ≤ N₀ + d := by exact_mod_cast hm
  nlinarith [mul_nonneg b d0, sq_nonneg ((d : ℝ) / 4 - 1)]

theorem far_of_beyond_big (cl : Clear r N₀ s e ∅ j) (big : 4 * Real.sqrt N₀ + 10 < r)
    {u u' : Cell 2} (hu : j - 4 ≤ tm s u) (hu' : tm s u' < j - r - d) {m : ℕ} (hm : m ≤ N₀ + d)
    (r4 : 4 ≤ r) :
    Groups.root 2 (Groups.plaqs e u) + Groups.root 2 m < dist u u' := by
  rw [Groups.dist_eq_gap, root_two, root_two]
  have sm := sqrt_load_le hm
  have s0 := Real.sqrt_nonneg (N₀ : ℝ)
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have t := abs_tm_sub_le (s := s) u u'
  have far : (r : ℤ) + d - 4 ≤ 2 * (Groups.gap u u' : ℤ) := by
    have := abs_cases (tm s u' - tm s u)
    omega
  have far' : (r : ℝ) + d - 4 ≤ 2 * (Groups.gap u u' : ℝ) := by exact_mod_cast far
  rcases le_or_gt (Groups.plaqs e u) N₀ with c | c
  · have : Real.sqrt (Groups.plaqs e u) ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (by exact_mod_cast c)
    linarith
  rcases le_or_gt m (Groups.plaqs e u) with le | lt
  · have le' : Real.sqrt m ≤ Real.sqrt (Groups.plaqs e u) :=
      Real.sqrt_le_sqrt (by exact_mod_cast le)
    have out : 2 * Real.sqrt (Groups.plaqs e u) < (Groups.gap u u' : ℝ) := by
      by_contra g
      rw [not_lt] at g
      rcases le_or_gt (j - r) (tm s u) with c' | c'
      · obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u u' (m := j - r) (Or.inr ⟨by omega, c'⟩)
        exact cl.quiet u v c (abs_le.2 (by omega)) (le_trans (by exact_mod_cast gv) g)
      · omega
    linarith
  · have lt' : Real.sqrt (Groups.plaqs e u) ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (by exact_mod_cast lt.le)
    linarith

theorem far_of_before_big (cl : Clear r N₀ s e ∅ j) (big : 4 * Real.sqrt N₀ + 10 < r)
    {u u' : Cell 2} (hu : tm s u ≤ j + 4) (hu' : j + r + d < tm s u') {m : ℕ} (hm : m ≤ N₀ + d)
    (r4 : 4 ≤ r) :
    Groups.root 2 (Groups.plaqs e u) + Groups.root 2 m < dist u u' := by
  rw [Groups.dist_eq_gap, root_two, root_two]
  have sm := sqrt_load_le hm
  have s0 := Real.sqrt_nonneg (N₀ : ℝ)
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have t := abs_tm_sub_le (s := s) u u'
  have far : (r : ℤ) + d - 4 ≤ 2 * (Groups.gap u u' : ℤ) := by
    have := abs_cases (tm s u' - tm s u)
    omega
  have far' : (r : ℝ) + d - 4 ≤ 2 * (Groups.gap u u' : ℝ) := by exact_mod_cast far
  rcases le_or_gt (Groups.plaqs e u) N₀ with c | c
  · have : Real.sqrt (Groups.plaqs e u) ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (by exact_mod_cast c)
    linarith
  rcases le_or_gt m (Groups.plaqs e u) with le | lt
  · have le' : Real.sqrt m ≤ Real.sqrt (Groups.plaqs e u) :=
      Real.sqrt_le_sqrt (by exact_mod_cast le)
    have out : 2 * Real.sqrt (Groups.plaqs e u) < (Groups.gap u u' : ℝ) := by
      by_contra g
      rw [not_lt] at g
      rcases le_or_gt (tm s u) (j + r) with c' | c'
      · obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u u' (m := j + r) (Or.inl ⟨c', by omega⟩)
        exact cl.quiet u v c (abs_le.2 (by omega)) (le_trans (by exact_mod_cast gv) g)
      · omega
    linarith
  · have lt' : Real.sqrt (Groups.plaqs e u) ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (by exact_mod_cast lt.le)
    linarith

namespace Junction

variable (h : Junction r N₀ s j σ τ a b)
include h

/-- **A group far before the junction sees only the field before it.** -/
theorem farApart_left_big (big : 4 * Real.sqrt N₀ + 10 < r) (r4 : 4 ≤ r)
    (left : ∀ u', Groups.load Groups.plaqs G u' ≠ 0 → tm s u' < j - r - d)
    (small : ∀ u', Groups.load Groups.plaqs G u' ≤ N₀ + d) :
    (∀ u u', Groups.plaqs (glue s j a b) u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
        Groups.root 2 (Groups.plaqs (glue s j a b) u) +
          Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u') ↔
      ∀ u u', Groups.plaqs a u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
        Groups.root 2 (Groups.plaqs a u) +
          Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u' := by
  refine forall₂_congr fun u u' ↦ ?_
  rcases le_or_gt (tm s u) (j - 4) with c | c
  · rw [h.plaqs_lt c]
  refine iff_of_true (fun _ n ↦ ?_) (fun _ n ↦ ?_)
  · exact far_of_beyond_big h.clear_junction big c.le (left u' n) (small u') r4
  · exact far_of_beyond_big h.clear_left big c.le (left u' n) (small u') r4

/-- **A group far after the junction sees only the field after it.** -/
theorem farApart_right_big (big : 4 * Real.sqrt N₀ + 10 < r) (r4 : 4 ≤ r)
    (left : ∀ u', Groups.load Groups.plaqs G u' ≠ 0 → j + r + d < tm s u')
    (small : ∀ u', Groups.load Groups.plaqs G u' ≤ N₀ + d) :
    (∀ u u', Groups.plaqs (glue s j a b) u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
        Groups.root 2 (Groups.plaqs (glue s j a b) u) +
          Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u') ↔
      ∀ u u', Groups.plaqs b u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
        Groups.root 2 (Groups.plaqs b u) +
          Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u' := by
  refine forall₂_congr fun u u' ↦ ?_
  rcases le_or_gt (j + 4) (tm s u) with c | c
  · rw [h.plaqs_gt c]
  refine iff_of_true (fun _ n ↦ ?_) (fun _ n ↦ ?_)
  · exact far_of_before_big h.clear_junction big c.le (left u' n) (small u') r4
  · exact far_of_before_big h.clear_right big c.le (left u' n) (small u') r4

end Junction

variable {g g' : Cell 2 → ℤ} {Q : Finset (Site 2)} {H L M Rm : ℕ} {β : ℝ}

/-- **`Θ_R` before a junction.** -/
theorem theta_left_big (J : Joint r N₀ s j σ τ a b)
    (h : Env g Q H L M Rm (rest (glue s j a b)) (family (glue s j a b)))
    (h' : Env g' Q H L M Rm (rest a) (family a)) (big : 4 * Real.sqrt N₀ + 10 < r)
    (room : 4 ≤ r) (left : ∀ w ∈ R, tm s w < j - r - R.card) :
    Theta g Q H M β (rest (glue s j a b)) (family (glue s j a b)) R =
      Theta g' Q H M β (rest a) (family a) R := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have whole : compose (rest (glue s j a b)) (family (glue s j a b)) = glue s j a b :=
    compose_family P J.config J.few
  have part : compose (rest a) (family a) = a := compose_family P J.config_left J.few_left
  refine theta_local le_rfl h h' R (fun u hu y hy ↦ ?_) fun G hG fat ↦ ?_
  · rw [whole, part]
    refine J.toJunction.glue_left ?_
    have := left u hu
    have h0 := abs_le.1 (hy 0)
    have h1 := abs_le.1 (hy 1)
    unfold tm at this ⊢
    omega
  · have conf : ∀ c ∈ G, IsConfig 0 c := fun c hc ↦ (hG.separate.1 c hc).config
    have loads := load_of_fat conf fat (le_refl R.card)
    have load : Groups.load Groups.plaqs (insert (rest (glue s j a b)) (family (glue s j a b))) =
        Groups.plaqs (glue s j a b) := funext fun u ↦ load_config J.config J.few u
    have load' : Groups.load Groups.plaqs (insert (rest a) (family a)) = Groups.plaqs a :=
      funext fun u ↦ load_config J.config_left J.few_left u
    rw [farApart_iff_loads, farApart_iff_loads, load, load']
    exact J.toJunction.farApart_left_big (d := R.card) big room (fun u' n ↦ left u' (loads u' n).1) fun u' ↦ by
      by_cases n : Groups.load Groups.plaqs G u' = 0
      · omega
      · exact (loads u' n).2.trans (Nat.le_add_left _ _)

/-- **`Θ_R` after a junction.** -/
theorem theta_right_big (J : Joint r N₀ s j σ τ a b)
    (h : Env g Q H L M Rm (rest (glue s j a b)) (family (glue s j a b)))
    (h' : Env g' Q H L M Rm (rest b) (family b)) (big : 4 * Real.sqrt N₀ + 10 < r)
    (room : 4 ≤ r) (right : ∀ w ∈ R, j + r + R.card < tm s w) :
    Theta g Q H M β (rest (glue s j a b)) (family (glue s j a b)) R =
      Theta g' Q H M β (rest b) (family b) R := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have whole : compose (rest (glue s j a b)) (family (glue s j a b)) = glue s j a b :=
    compose_family P J.config J.few
  have part : compose (rest b) (family b) = b := compose_family P J.config_right J.few_right
  refine theta_local le_rfl h h' R (fun u hu y hy ↦ ?_) fun G hG fat ↦ ?_
  · rw [whole, part]
    refine J.toJunction.glue_right ?_
    have := right u hu
    have h0 := abs_le.1 (hy 0)
    have h1 := abs_le.1 (hy 1)
    unfold tm at this ⊢
    omega
  · have conf : ∀ c ∈ G, IsConfig 0 c := fun c hc ↦ (hG.separate.1 c hc).config
    have loads := load_of_fat conf fat (le_refl R.card)
    have load : Groups.load Groups.plaqs (insert (rest (glue s j a b)) (family (glue s j a b))) =
        Groups.plaqs (glue s j a b) := funext fun u ↦ load_config J.config J.few u
    have load' : Groups.load Groups.plaqs (insert (rest b) (family b)) = Groups.plaqs b :=
      funext fun u ↦ load_config J.config_right J.few_right u
    rw [farApart_iff_loads, farApart_iff_loads, load, load']
    exact J.toJunction.farApart_right_big (d := R.card) big room (fun u' n ↦ right u' (loads u' n).1) fun u' ↦ by
      by_cases n : Groups.load Groups.plaqs G u' = 0
      · omega
      · exact (loads u' n).2.trans (Nat.le_add_left _ _)

/-- A group deep inside sees only the field between the two times. -/
theorem Same.far_big (h : Same r N₀ s t₀ t₁ a b) (na : NearPath s σ a) (nb : NearPath s τ b)
    (big : 4 * Real.sqrt N₀ + 10 < r) {f : Cell 2 → ℕ}
    (ins : ∀ u, f u ≠ 0 → t₀ + r + d < tm s u ∧ tm s u < t₁ - r - d) (small : ∀ u, f u ≤ N₀ + d) :
    (∀ u u', Groups.plaqs a u ≠ 0 → f u' ≠ 0 →
        Groups.root 2 (Groups.plaqs a u) + Groups.root 2 (f u') < dist u u') ↔
      ∀ u u', Groups.plaqs b u ≠ 0 → f u' ≠ 0 →
        Groups.root 2 (Groups.plaqs b u) + Groups.root 2 (f u') < dist u u' := by
  have room := h.room
  have r4 : 4 ≤ r := by omega
  refine forall₂_congr fun u u' ↦ ?_
  rcases lt_or_ge (tm s u) (t₀ + 4) with lo | lo
  · exact iff_of_true
      (fun _ n ↦ far_of_before_big h.left₁ big lo.le (ins u' n).1 (small u') r4)
      (fun _ n ↦ far_of_before_big h.left₂ big lo.le (ins u' n).1 (small u') r4)
  rcases lt_or_ge (t₁ - 4) (tm s u) with hi | hi
  · exact iff_of_true
      (fun _ n ↦ far_of_beyond_big h.right₁ big hi.le (ins u' n).2 (small u') r4)
      (fun _ n ↦ far_of_beyond_big h.right₂ big hi.le (ins u' n).2 (small u') r4)
  rw [h.plaqs na nb lo hi]

/-- The cells of `R` are more than `r + card R` inside. -/
def StripDeep (r : ℕ) (s t₀ t₁ : ℤ) (R : Finset (Cell 2)) : Prop :=
  ∀ w ∈ R, t₀ + r + R.card < tm s w ∧ tm s w < t₁ - r - R.card

variable {Q₀ : Finset (Site 2)}

theorem Same.theta_big {g g' : Cell 2 → ℤ} {Rm : ℕ} (h : Same r N₀ s t₀ t₁ a b) (ga : Good s σ a)
    (gb : Good s τ b) (e : Env g Q₀ H L M Rm (rest a) (family a))
    (e' : Env g' Q₀ H L M Rm (rest b) (family b)) (big : 4 * Real.sqrt N₀ + 10 < r)
    (ins : StripDeep r s t₀ t₁ R) :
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
    have loads := load_of_fat conf fat (le_refl R.card)
    have load : Groups.load Groups.plaqs (insert (rest a) (family a)) = Groups.plaqs a :=
      funext fun u ↦ load_config ca ga.few u
    have load' : Groups.load Groups.plaqs (insert (rest b) (family b)) = Groups.plaqs b :=
      funext fun u ↦ load_config cb gb.few u
    rw [farApart_iff_loads, farApart_iff_loads, load, load']
    exact h.far_big (d := R.card) ga.near gb.near big (fun u' n ↦ ins u' (loads u' n).1) fun u' ↦ by
      by_cases n : Groups.load Groups.plaqs G u' = 0
      · omega
      · exact (loads u' n).2.trans (Nat.le_add_left _ _)

end ColdIsing.Stepped
