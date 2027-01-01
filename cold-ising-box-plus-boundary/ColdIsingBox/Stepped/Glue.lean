/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Clear

/-!
# Gluing two fields at a clear time

Lemma L8 of `DESIGN-P7.md`.  Two fields which agree within `r` of a time `j` at which both are
clear are glued there.  Everything about the glued field that is local in time is that of the
first field before `j` and of the second one from `j` on.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b c : Cell 2 → Col} {r N₀ : ℕ}

/-- The field `a` before the time `j` and the field `b` from `j` on. -/
def glue (s j : ℤ) (a b : Cell 2 → Col) : Cell 2 → Col := fun x ↦ if tm s x < j then a x else b x

/-- The cells of a piece. -/
noncomputable def cellsOf : Piece 2 → Finset (Cell 2)
  | .cell x => {x}
  | .face x i => {x, x + dir i}

theorem tm_add_dir_zero (x : Cell 2) : tm s (x + dir 0) = tm s x + 1 := by
  conv_lhs => rw [cell_eta x, add_dir_zero]
  simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem tm_add_dir_one (x : Cell 2) : tm s (x + dir 1) = tm s x - 1 := by
  conv_lhs => rw [cell_eta x, add_dir_one]
  simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The cells of a piece are at its time or the next one. -/
theorem tm_cellsOf {p : Piece 2} {x : Cell 2} (hx : x ∈ cellsOf p) :
    ptime s p ≤ tm s x ∧ tm s x ≤ ptime s p + 1 := by
  cases p with
  | cell y =>
    rw [mem_singleton.1 hx, ptime_cell]
    omega
  | face y i =>
    unfold cellsOf at hx
    rw [mem_insert, mem_singleton] at hx
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [ptime_zero]
      rcases hx with rfl | rfl
      · omega
      · rw [tm_add_dir_zero]
        omega
    · rw [ptime_one]
      rcases hx with rfl | rfl
      · omega
      · rw [tm_add_dir_one]
        omega

theorem bad_congr {p : Piece 2} (h : ∀ x ∈ cellsOf p, a x = b x) : p ∈ bad a ↔ p ∈ bad b := by
  cases p with
  | cell x =>
    change ¬Regular (a x) ↔ ¬Regular (b x)
    rw [h x (mem_singleton_self x)]
  | face x i =>
    change a x ≠ a (x + dir i) ↔ b x ≠ b (x + dir i)
    rw [h x (mem_insert_self _ _), h _ (mem_insert_of_mem (mem_singleton_self _))]

theorem plates_congr {p : Piece 2} (h : ∀ x ∈ cellsOf p, a x = b x) :
    platesOver a p = platesOver b p := by
  cases p with
  | cell x => rw [over_cell, over_cell, h x (mem_singleton_self x)]
  | face x i =>
    rw [over_face, over_face, h x (mem_insert_self _ _),
      h _ (mem_insert_of_mem (mem_singleton_self _))]

theorem pexc_congr {p : Piece 2} (h : ∀ x ∈ cellsOf p, a x = b x) : pexc a p = pexc b p := by
  unfold pexc
  rw [plates_congr h]

/-- The excess at a time depends only on the cells of that time and the next one. -/
theorem texc_congr {t : ℤ} (h : ∀ x, t ≤ tm s x → tm s x ≤ t + 1 → a x = b x) :
    texc s a t = texc s b t := by
  have c : ∀ p : Piece 2, ptime s p = t → ∀ x ∈ cellsOf p, a x = b x := by
    intro p e x hx
    have := tm_cellsOf (s := s) hx
    exact h x (by omega) (by omega)
  have set : tpieces s a t = tpieces s b t := by
    ext p
    exact and_congr_left fun e ↦ bad_congr (c p e)
  unfold texc
  rw [set]
  congr 1
  exact finsum_mem_congr rfl fun p hp ↦ pexc_congr (c p hp.2)

/-! ## Pieces with a common vertex -/

theorem tm_of_vert {p : Piece 2} {v : Cell 2} (hv : v ∈ p.verts) :
    ptime s p - 1 ≤ v 0 - v 1 - s ∧ v 0 - v 1 - s ≤ ptime s p + 2 := by
  have key : ∀ x : Cell 2, (∀ j, x j ≤ v j ∧ v j ≤ x j + 1) →
      tm s x - 1 ≤ v 0 - v 1 - s ∧ v 0 - v 1 - s ≤ tm s x + 1 := by
    intro x h
    have := h 0
    have := h 1
    unfold tm
    omega
  cases p with
  | cell x =>
    have := key x hv
    rw [ptime_cell]
    omega
  | face x i =>
    have := key x hv.2
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [ptime_zero]
      omega
    · rw [ptime_one]
      omega

/-- Pieces with a common vertex are close in time. -/
theorem ptime_close {p q : Piece 2} {v : Cell 2} (hp : v ∈ p.verts) (hq : v ∈ q.verts) :
    ptime s q ≤ ptime s p + 3 := by
  have := tm_of_vert (s := s) hp
  have := tm_of_vert (s := s) hq
  omega

/-- A piece with a vertex in common with the cell `u` is close to it in time. -/
theorem ptime_near {p : Piece 2} {u : Cell 2} (h : u ∈ near {p}) :
    tm s u - 3 ≤ ptime s p ∧ ptime s p ≤ tm s u + 2 := by
  obtain ⟨v, ⟨q, hq, hvq⟩, hvu⟩ := h
  rw [Set.mem_singleton_iff.1 hq] at hvq
  have a := tm_of_vert (s := s) hvq
  have hv : ∀ j, u j ≤ v j ∧ v j ≤ u j + 1 := hvu
  have := hv 0
  have := hv 1
  unfold tm at a ⊢
  omega

/-! ## A cell between two cells -/

/-- Between the times of two cells there is a cell of each time which is not farther. -/
theorem exists_mid (u w : Cell 2) {m : ℤ}
    (h : tm s u ≤ m ∧ m ≤ tm s w ∨ tm s w ≤ m ∧ m ≤ tm s u) :
    ∃ v : Cell 2, tm s v = m ∧ Groups.gap u v ≤ Groups.gap u w := by
  have g0 := Groups.natAbs_le_gap u w 0
  have g1 := Groups.natAbs_le_gap u w 1
  unfold tm at h ⊢
  obtain ⟨d0, d1, e, h0, h1⟩ : ∃ d0 d1 : ℤ, d0 - d1 = m - (u 0 - u 1 - s) ∧
      d0.natAbs ≤ Groups.gap u w ∧ d1.natAbs ≤ Groups.gap u w := by
    refine ⟨if 0 ≤ m - (u 0 - u 1 - s) then max 0 (min (w 0 - u 0) (m - (u 0 - u 1 - s)))
        else min 0 (max (w 0 - u 0) (m - (u 0 - u 1 - s))),
      (if 0 ≤ m - (u 0 - u 1 - s) then max 0 (min (w 0 - u 0) (m - (u 0 - u 1 - s)))
        else min 0 (max (w 0 - u 0) (m - (u 0 - u 1 - s)))) - (m - (u 0 - u 1 - s)),
      by ring, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
  refine ⟨![u 0 + d0, u 1 + d1], ?_, Groups.gap_le_iff.2 fun i ↦ ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · fin_cases i
    · change (u 0 - (u 0 + d0)).natAbs ≤ _
      omega
    · change (u 1 - (u 1 + d1)).natAbs ≤ _
      omega

/-- **A large disc does not cross a clear time.**  Before `j`. -/
theorem Clear.disc_left {D : Finset (Finset (Cell 2))} (h : Clear r N₀ s a D j) {u w : Cell 2}
    (hu : N₀ < Groups.plaqs a u) (t : tm s u < j)
    (g : (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u)) : tm s w < j - r := by
  by_contra c
  rw [not_lt] at c
  by_cases hu' : j - r ≤ tm s u
  · refine h.quiet u u hu (abs_le.2 (by omega)) ?_
    rw [show Groups.gap u u = 0 from Nat.le_zero.1 (Groups.gap_le_iff.2 fun i ↦ by simp),
      Nat.cast_zero]
    positivity
  · obtain ⟨v, e, le⟩ := exists_mid (s := s) u w (m := j - r) (Or.inl (by omega))
    exact h.quiet u v hu (abs_le.2 (by omega)) (le_trans (Nat.cast_le.2 le) g)

/-- **A large disc does not cross a clear time.**  From `j` on. -/
theorem Clear.disc_right {D : Finset (Finset (Cell 2))} (h : Clear r N₀ s a D j) {u w : Cell 2}
    (hu : N₀ < Groups.plaqs a u) (t : j ≤ tm s u)
    (g : (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u)) : j + r < tm s w := by
  by_contra c
  rw [not_lt] at c
  by_cases hu' : tm s u ≤ j + r
  · refine h.quiet u u hu (abs_le.2 (by omega)) ?_
    rw [show Groups.gap u u = 0 from Nat.le_zero.1 (Groups.gap_le_iff.2 fun i ↦ by simp),
      Nat.cast_zero]
    positivity
  · obtain ⟨v, e, le⟩ := exists_mid (s := s) u w (m := j + r) (Or.inr (by omega))
    exact h.quiet u v hu (abs_le.2 (by omega)) (le_trans (Nat.cast_le.2 le) g)

/-! ## The load of a straight stretch -/

theorem straight_plaqs_le (h : NearPath s σ a) {u : Cell 2}
    (z : ∀ t, tm s u - 3 ≤ t → t ≤ tm s u + 2 → texc s a t = 0) : Groups.plaqs a u ≤ 27 := by
  rw [plaqs_eq_sum h]
  have one : ∀ p ∈ badAround a u, platesOver a p ≤ 1 := by
    intro p hp
    rw [mem_badAround] at hp
    have t := ptime_near (s := s) hp.2
    have le := sum_le_texc h (ptime s p) (T := {p}) fun q hq ↦ by
      rw [mem_singleton.1 hq]
      exact ⟨hp.1, rfl⟩
    rw [sum_singleton, z _ t.1 t.2] at le
    cases p with
    | cell x =>
      have := two_le_pexc_cell h hp.1
      omega
    | face x i =>
      rw [pexc_face] at le
      omega
  refine (sum_le_sum one).trans ?_
  rw [sum_const, smul_eq_mul, mul_one]
  exact (card_filter_le _ _).trans (card_around u)

/-! ## The junction -/

/-- Two fields which can be glued at the time `j`: they agree at the cells of the time `j`, and
both are clear there. -/
structure Junction (r N₀ : ℕ) (s j : ℤ) (σ τ : ℤ → ℤ) (a b : Cell 2 → Col) : Prop where
  room : 7 ≤ r
  load : 27 ≤ N₀
  left : NearPath s σ a
  right : NearPath s τ b
  agree : ∀ x, tm s x = j → a x = b x
  clear_left : Clear r N₀ s a ∅ j
  clear_right : Clear r N₀ s b ∅ j

namespace Junction

variable (h : Junction r N₀ s j σ τ a b)
include h

theorem glue_left {x : Cell 2} (hx : tm s x ≤ j) : glue s j a b x = a x := by
  unfold glue
  split_ifs with c
  · rfl
  · exact (h.agree x (by omega)).symm

theorem glue_right {x : Cell 2} (hx : j ≤ tm s x) : glue s j a b x = b x := by
  unfold glue
  rw [if_neg (by omega)]

theorem near : NearPath s (fun t ↦ if t < j then σ t else τ t) (glue s j a b) := by
  constructor
  · intro x
    unfold glue
    split_ifs
    · exact h.left.column x
    · exact h.right.column x
  · refine (h.left.finite.union h.right.finite).subset fun x hx ↦ ?_
    change glue s j a b x ≠ _ at hx
    have e : ∀ f : ℤ → ℤ, f (tm s x) = (if tm s x < j then σ (tm s x) else τ (tm s x)) →
        diag s (fun t ↦ if t < j then σ t else τ t) x = diag s f x := by
      intro f hf
      change flat (diagH s _ x) = flat (diagH s f x)
      unfold diagH
      rw [hf]
    by_cases c : tm s x < j
    · refine Or.inl fun q ↦ hx ?_
      rw [e σ (by rw [if_pos c]), ← q]
      exact if_pos c
    · refine Or.inr fun q ↦ hx ?_
      rw [e τ (by rw [if_neg c]), ← q]
      exact if_neg c

theorem texc_lt {t : ℤ} (ht : t < j) : texc s (glue s j a b) t = texc s a t :=
  texc_congr fun _ _ hx ↦ h.glue_left (by omega)

theorem texc_ge {t : ℤ} (ht : j ≤ t) : texc s (glue s j a b) t = texc s b t :=
  texc_congr fun _ hx _ ↦ h.glue_right (by omega)

theorem texc_left {t : ℤ} (ht : t < j + r) : texc s (glue s j a b) t = texc s a t := by
  rcases lt_or_ge t j with c | c
  · exact h.texc_lt c
  · have := h.room
    rw [h.texc_ge c, h.clear_right.straight t (by omega) ht,
      h.clear_left.straight t (by omega) ht]

theorem texc_right {t : ℤ} (ht : j - r ≤ t) : texc s (glue s j a b) t = texc s b t := by
  rcases lt_or_ge t j with c | c
  · have := h.room
    rw [h.texc_lt c, h.clear_right.straight t ht (by omega),
      h.clear_left.straight t ht (by omega)]
  · exact h.texc_ge c

theorem plaqs_lt {u : Cell 2} (hu : tm s u ≤ j - 4) :
    Groups.plaqs (glue s j a b) u = Groups.plaqs a u := by
  have c : ∀ p : Piece 2, u ∈ Walls.near {p} → ∀ x ∈ cellsOf p, glue s j a b x = a x := by
    intro p hp x hx
    have := ptime_near (s := s) hp
    have := tm_cellsOf (s := s) hx
    exact h.glue_left (by omega)
  have set : badAround (glue s j a b) u = badAround a u := by
    ext p
    rw [mem_badAround, mem_badAround]
    exact and_congr_left fun hp ↦ bad_congr (c p hp)
  rw [plaqs_eq_sum h.near, plaqs_eq_sum h.left, set]
  exact sum_congr rfl fun p hp ↦ plates_congr (c p (mem_badAround.1 hp).2)

theorem plaqs_gt {u : Cell 2} (hu : j + 4 ≤ tm s u) :
    Groups.plaqs (glue s j a b) u = Groups.plaqs b u := by
  have c : ∀ p : Piece 2, u ∈ Walls.near {p} → ∀ x ∈ cellsOf p, glue s j a b x = b x := by
    intro p hp x hx
    have := ptime_near (s := s) hp
    have := tm_cellsOf (s := s) hx
    exact h.glue_right (by omega)
  have set : badAround (glue s j a b) u = badAround b u := by
    ext p
    rw [mem_badAround, mem_badAround]
    exact and_congr_left fun hp ↦ bad_congr (c p hp)
  rw [plaqs_eq_sum h.near, plaqs_eq_sum h.right, set]
  exact sum_congr rfl fun p hp ↦ plates_congr (c p (mem_badAround.1 hp).2)

/-- Near the junction the loads are small. -/
theorem small {u : Cell 2} (l : j - 3 ≤ tm s u) (r' : tm s u ≤ j + 3) :
    Groups.plaqs a u ≤ N₀ ∧ Groups.plaqs b u ≤ N₀ ∧ Groups.plaqs (glue s j a b) u ≤ N₀ := by
  have room := h.room
  have n := h.load
  refine ⟨(straight_plaqs_le h.left fun t t1 t2 ↦ ?_).trans n,
    (straight_plaqs_le h.right fun t t1 t2 ↦ ?_).trans n,
    (straight_plaqs_le h.near fun t t1 t2 ↦ ?_).trans n⟩
  · exact h.clear_left.straight t (by omega) (by omega)
  · exact h.clear_right.straight t (by omega) (by omega)
  · rw [h.texc_left (by omega)]
    exact h.clear_left.straight t (by omega) (by omega)

/-- The times up to `j` are clear for the glued field if they are for the first one. -/
theorem clear_iff_left {D : Finset (Finset (Cell 2))} {k : ℤ} (hk : k ≤ j) :
    Clear r N₀ s (glue s j a b) D k ↔ Clear r N₀ s a D k := by
  have straight : ∀ t, t < k + r → texc s (glue s j a b) t = texc s a t :=
    fun t ht ↦ h.texc_left (by omega)
  -- a large cell from `j` on does not reach the times within `r` of `k`
  have far : ∀ (c : Cell 2 → Col), Clear r N₀ s c ∅ j → ∀ u w, N₀ < Groups.plaqs c u →
      j ≤ tm s u → |tm s w - k| ≤ r →
      ¬(Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs c u) := by
    intro c hc u w hu t hw g
    have := hc.disc_right hu t g
    rw [abs_le] at hw
    omega
  constructor
  · intro c
    refine ⟨fun t h1 h2 ↦ straight t h2 ▸ c.straight t h1 h2, fun u w hu hw g ↦ ?_, c.apart⟩
    rcases lt_or_ge (tm s u) j with t | t
    · have t' : tm s u ≤ j - 4 := by
        by_contra n
        have := (h.small (u := u) (by omega) (by omega)).1
        omega
      rw [← h.plaqs_lt t'] at hu g
      exact c.quiet u w hu hw g
    · exact far a h.clear_left u w hu t hw g
  · intro c
    refine ⟨fun t h1 h2 ↦ (straight t h2).trans (c.straight t h1 h2), fun u w hu hw g ↦ ?_,
      c.apart⟩
    have out : tm s u ≤ j - 4 ∨ j + 4 ≤ tm s u := by
      by_contra n
      have := (h.small (u := u) (by omega) (by omega)).2.2
      omega
    rcases out with t | t
    · rw [h.plaqs_lt t] at hu g
      exact c.quiet u w hu hw g
    · rw [h.plaqs_gt t] at hu g
      exact far b h.clear_right u w hu (by omega) hw g

/-- The times from `j` on are clear for the glued field if they are for the second one. -/
theorem clear_iff_right {D : Finset (Finset (Cell 2))} {k : ℤ} (hk : j ≤ k) :
    Clear r N₀ s (glue s j a b) D k ↔ Clear r N₀ s b D k := by
  have straight : ∀ t, k - r ≤ t → texc s (glue s j a b) t = texc s b t :=
    fun t ht ↦ h.texc_right (by omega)
  have far : ∀ (c : Cell 2 → Col), Clear r N₀ s c ∅ j → ∀ u w, N₀ < Groups.plaqs c u →
      tm s u < j → |tm s w - k| ≤ r →
      ¬(Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs c u) := by
    intro c hc u w hu t hw g
    have := hc.disc_left hu t g
    rw [abs_le] at hw
    omega
  constructor
  · intro c
    refine ⟨fun t h1 h2 ↦ straight t h1 ▸ c.straight t h1 h2, fun u w hu hw g ↦ ?_, c.apart⟩
    rcases lt_or_ge (tm s u) j with t | t
    · exact far b h.clear_right u w hu t hw g
    · have t' : j + 4 ≤ tm s u := by
        by_contra n
        have := (h.small (u := u) (by omega) (by omega)).2.1
        omega
      rw [← h.plaqs_gt t'] at hu g
      exact c.quiet u w hu hw g
  · intro c
    refine ⟨fun t h1 h2 ↦ (straight t h1).trans (c.straight t h1 h2), fun u w hu hw g ↦ ?_,
      c.apart⟩
    have out : tm s u ≤ j - 4 ∨ j + 4 ≤ tm s u := by
      by_contra n
      have := (h.small (u := u) (by omega) (by omega)).2.2
      omega
    rcases out with t | t
    · rw [h.plaqs_lt t] at hu g
      exact far a h.clear_left u w hu (by omega) hw g
    · rw [h.plaqs_gt t] at hu g
      exact c.quiet u w hu hw g

/-- The glued field is clear at the junction. -/
theorem clear_junction : Clear r N₀ s (glue s j a b) ∅ j :=
  (h.clear_iff_left le_rfl).2 h.clear_left

end Junction

end ColdIsing.Stepped
