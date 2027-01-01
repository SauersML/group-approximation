/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Window

/-!
# The two sign blocks (P7 L12)

A sign of a word is a straight block of one time step.  Its weight is one, and the weight of a
word is a product over its blocks in which the excesses, the x-parts and the durations add up.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s t y : ℤ} {r rm N₀ ρ₀ : ℕ} {c : ℝ}

/-- `ψ̄` is the same on all vertical faces. -/
theorem psiBar_face (c : ℝ) (rm ρ₀ : ℕ) (x : Cell 2) (i : Fin 2) :
    psiBar (psiR c) rm ρ₀ (.face x i) = psiV c rm ρ₀ := by
  have move : ∀ (w : Cell 2) (j : Fin 2),
      psiBar (psiR c) rm ρ₀ (.face w j) = psiBar (psiR c) rm ρ₀ (.face 0 j) := by
    intro w j
    have e : (tr w).π (.face 0 j) = .face w j := by
      change Piece.face ((0 : Cell 2) + w) j = _
      rw [zero_add]
    rw [← e]
    exact psiBar_map (tr w) c rm ρ₀ _
  have turn : psiBar (psiR c) rm ρ₀ (.face 0 1) = psiBar (psiR c) rm ρ₀ (.face 0 0) := by
    have e : mir.π (.face (0 : Cell 2) 0) = .face (mirrorCell (0 + dir 0)) 1 := rfl
    have m := psiBar_map mir c rm ρ₀ (.face 0 0)
    rw [e, move] at m
    exact m
  unfold psiV
  rw [move]
  have two : i = 0 ∨ i = 1 := by omega
  rcases two with rfl | rfl
  · rfl
  · exact turn

/-- A time of a straight line has one bad piece, a face with one plaquette. -/
theorem line_tpieces (h : (y + t + s) % 2 = 0) (k : ℤ) :
    ∃ x i, tpieces s (line s t y) k = {.face x i} ∧
      platesOver (line s t y) (.face x i) = 1 := by
  have near := (nearPath_line (s := s) (t := t) (y := y))
  have z := texc_line h k
  rw [texc_eq near] at z
  have one : ∀ p ∈ (finite_tpieces near k).toFinset, 1 ≤ pexc (line s t y) p := fun p hp ↦
    one_le_pexc near ((mem_toFinset_tpieces near _ p).1 hp).1
  have card : (finite_tpieces near k).toFinset.card = 1 := by
    have a : ((finite_tpieces near k).toFinset.card : ℤ) ≤
        ∑ p ∈ (finite_tpieces near k).toFinset, pexc (line s t y) p := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      exact sum_le_sum fun p hp ↦ by simpa using one p hp
    have b : (finite_tpieces near k).toFinset.card ≠ 0 := by
      intro e
      rw [card_eq_zero] at e
      rw [e, sum_empty] at z
      omega
    omega
  obtain ⟨p, hp⟩ := card_eq_one.1 card
  rw [hp, sum_singleton] at z
  have mem : p ∈ tpieces s (line s t y) k :=
    (mem_toFinset_tpieces near _ p).1 (hp ▸ mem_singleton_self p)
  have set : tpieces s (line s t y) k = {p} := by
    ext q
    rw [← (finite_tpieces near k).mem_toFinset, hp, mem_singleton, Set.mem_singleton_iff]
  cases p with
  | cell x =>
    have := two_le_pexc_cell near mem.1
    omega
  | face x i =>
    refine ⟨x, i, set, ?_⟩
    rw [pexc_face] at z
    omega

theorem largeAt_line (h : (y + t + s) % 2 = 0) (load : 27 ≤ N₀) (k : ℤ) :
    largeAt s N₀ (line s t y) k = ∅ :=
  largeAt_empty (nearPath_line (s := s) (t := t) (y := y)) load fun j _ _ ↦ texc_line h j

/-- The x-part of a time of a straight line is `ψ̄`. -/
theorem xT_line (h : (y + t + s) % 2 = 0) (load : 27 ≤ N₀) (k : ℤ) :
    xT rm ρ₀ N₀ c s (line s t y) k = psiV c rm ρ₀ := by
  obtain ⟨x, i, set, one⟩ := line_tpieces h k
  unfold xT
  rw [set, largeAt_line h load, finsum_mem_singleton, finsum_mem_empty, add_zero, one,
    Nat.cast_one, one_mul, psiBar_face]

/-- The straight block of one step up. -/
noncomputable def upBlock (hs : s % 2 = 0) (load : 27 ≤ N₀) : Block r N₀ s where
  n := 1
  u := 0
  v := 1
  σ := lineP 0 0
  b := line s 0 0
  good := good_line (by omega)
  straight k _ := texc_line (by omega) k
  clear_start := clear_line (by omega) load _
  clear_end := clear_line (by omega) load _
  at_start := by
    have a := atTime_line (s := s) (t := 0) (y := 0) (by omega) 0
    have e : lineP 0 0 0 = 0 := by
      unfold lineP
      ring
    rwa [e] at a
  at_end := by
    have a := atTime_line (s := s) (t := 0) (y := 0) (by omega) ((1 : ℕ) : ℤ)
    have e : lineP 0 0 ((1 : ℕ) : ℤ) = 1 := by
      unfold lineP
      simp
    rwa [e] at a

/-- The block of a sign. -/
noncomputable def signB (hs : s % 2 = 0) (load : 27 ≤ N₀) (up : Bool) : Block r N₀ s :=
  if up then upBlock hs load else (upBlock hs load).mirror

variable (hs : s % 2 = 0) (load : 27 ≤ N₀) (up : Bool)

theorem signB_n : (signB (r := r) hs load up).n = 1 := by
  cases up <;> rfl

theorem signB_u : (signB (r := r) hs load up).u = 0 := by
  cases up
  · exact neg_zero
  · rfl

theorem signB_v : (signB (r := r) hs load up).v = if up then 1 else -1 := by
  cases up <;> rfl

theorem signB_exc : (signB (r := r) hs load up).exc = 0 := by
  have a : (upBlock (r := r) hs load).exc = 0 := by
    unfold Block.exc
    exact sum_eq_zero fun i _ ↦ texc_line (by omega) _
  cases up
  · exact ((upBlock (r := r) hs load).exc_mirror).trans a
  · exact a

/-- The x-part of a sign is `ψ̄`. -/
theorem signB_xB : (signB (r := r) hs load up).xB rm ρ₀ c = psiV c rm ρ₀ := by
  have a : (upBlock (r := r) hs load).xB rm ρ₀ c = psiV c rm ρ₀ := by
    have large : ∀ u, N₀ < Groups.plaqs (upBlock (r := r) hs load).b u →
        0 ≤ tm s u → tm s u < (upBlock (r := r) hs load).n →
          u ∈ (upBlock (r := r) hs load).large := by
      intro u hu _ _
      have := plaqs_line (s := s) (t := 0) (y := 0) (by omega) u
      change N₀ < Groups.plaqs (line s 0 0) u at hu
      omega
    have n : ((upBlock (r := r) hs load).n : ℤ) = 1 := rfl
    have one : Ico (0 : ℤ) 1 = {0} := rfl
    have b : (upBlock (r := r) hs load).b = line s 0 0 := rfl
    have x : (upBlock (r := r) hs load).xB rm ρ₀ c =
        ∑ t ∈ Ico (0 : ℤ) (upBlock (r := r) hs load).n,
          xT rm ρ₀ N₀ c s (upBlock (r := r) hs load).b t := by
      unfold Block.xB winP xT
      have near := (upBlock (r := r) hs load).good.near
      have none : (upBlock (r := r) hs load).large = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu ↦ ?_
        unfold Block.large at hu
        have big := (mem_filter.1 hu).2.1
        have := plaqs_line (s := s) (t := 0) (y := 0) (by omega) u
        change N₀ < Groups.plaqs (line s 0 0) u at big
        omega
      have lg : largeAt s N₀ (upBlock (r := r) hs load).b 0 = ∅ :=
        largeAt_line (by omega) load 0
      rw [n, one, none, sum_empty, add_zero, singleton_biUnion, sum_singleton,
        lg, finsum_mem_empty, add_zero,
        finsum_mem_eq_finite_toFinset_sum _ (finite_tpieces (nearPath_line (s := s)) 0)]
    rw [x, n, one, sum_singleton, b, xT_line (by omega) load]
  cases up
  · exact ((upBlock (r := r) hs load).xB_mirror).trans a
  · exact a

/-- **A sign has weight one.** -/
theorem signB_wt (Q₀ : Finset (Contours.Site 2)) (H L M : ℕ) (β : ℝ) :
    (signB (r := r) hs load up).wt ∅ Q₀ H L M rm ρ₀ β c = 1 := by
  unfold Block.wt
  rw [prod_empty, mul_one, signB_exc, signB_n, signB_xB, Int.cast_zero, mul_zero, neg_zero,
    zero_sub, Nat.cast_one, mul_one, neg_add_cancel, Real.exp_zero]

/-- **The product of the weights** of a list of decorated blocks. -/
theorem prod_wt (Q₀ : Finset (Contours.Site 2)) (H L M : ℕ) (β : ℝ)
    (l : List (Block r N₀ s × Finset (Finset (Cell 2)))) :
    (l.map fun p ↦ p.1.wt p.2 Q₀ H L M rm ρ₀ β c).prod =
      Real.exp (-(β * chainExc (l.map Prod.fst)) - chainX rm ρ₀ c (l.map Prod.fst) +
          psiV c rm ρ₀ * chainTime (l.map Prod.fst)) *
        (l.map fun p ↦ ∏ R ∈ p.2, p.1.qR Q₀ H L M rm β c R).prod := by
  induction l with
  | nil => simp [chainExc, chainX, chainTime]
  | cons p l ih =>
    have x : chainX rm ρ₀ c (p.1 :: l.map Prod.fst) =
        p.1.xB rm ρ₀ c + chainX rm ρ₀ c (l.map Prod.fst) := by
      simp [chainX]
    simp only [List.map_cons, List.prod_cons]
    rw [ih, chainExc_cons, x, chainTime_cons]
    unfold Block.wt
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring

end ColdIsing.Stepped
