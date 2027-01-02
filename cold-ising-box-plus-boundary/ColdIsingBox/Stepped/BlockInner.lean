/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Inner
public import ColdIsingBox.Stepped.XSum
public import ColdIsingBox.Stepped.BlockWeight
public import ColdIsingBox.Stepped.Window
public import ColdIsingBox.Stepped.WordLower

/-!
# The weight of a block depends on its field between its ends only
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s : ℤ} {σ σ' : ℤ → ℤ} {a a' : Cell 2 → Col} {r rm N₀ ρ₀ n : ℕ}
  {R : Finset (Cell 2)} {Q₀ : Finset (Site 2)} {H L M : ℕ} {β c : ℝ}

/-- `n_R` between two clear times. -/
theorem nR_inner (h : NearPath s σ a) (h' : NearPath s σ' a') (c1 : Clear r N₀ s a ∅ 0)
    (c2 : Clear r N₀ s a ∅ n) (c1' : Clear r N₀ s a' ∅ 0) (c2' : Clear r N₀ s a' ∅ n)
    (agree : ∀ x, 0 ≤ tm s x → tm s x ≤ n → a x = a' x) (wide : 2 * rm + 8 ≤ r)
    (inside : ∀ w ∈ R, (r : ℤ) < tm s w ∧ tm s w < n - r) :
    nR rm N₀ a R = nR rm N₀ a' R := by
  have same : ∀ p : Piece 2, 0 ≤ ptime s p → ptime s p < n → ∀ x ∈ cellsOf p, a x = a' x := by
    intro p lo hi x hx
    have t := tm_cellsOf (s := s) hx
    exact agree x (by omega) (by omega)
  obtain ⟨P, hP⟩ : ∃ P : Finset (Piece 2),
      P = (Ico (0 : ℤ) n).biUnion fun t ↦ (finite_tpieces h t).toFinset := ⟨_, rfl⟩
  have mem : ∀ p, p ∈ P ↔ p ∈ bad a ∧ 0 ≤ ptime s p ∧ ptime s p < n := by
    intro p
    rw [hP, mem_biUnion]
    constructor
    · rintro ⟨t, ht, hp⟩
      rw [mem_toFinset_tpieces h t p] at hp
      rw [Finset.mem_Ico] at ht
      exact ⟨hp.1, by omega, by omega⟩
    · rintro ⟨hp, lo, hi⟩
      exact ⟨_, Finset.mem_Ico.2 ⟨lo, hi⟩, (mem_toFinset_tpieces h _ p).2 ⟨hp, rfl⟩⟩
  have time : ∀ p : Piece 2, NearPc rm R p → 0 ≤ ptime s p ∧ ptime s p < n := by
    rintro p ⟨u, hu, w, hw, g⟩
    have t := ptime_near (s := s) hu
    have x := tm_le_of_gap (s := s) g
    have y := tm_ge_of_gap (s := s) g
    have i := inside w hw
    omega
  have plaq : (relPlaq rm R a).ncard = (relPlaq rm R a').ncard := by
    rw [relPlaq_eq_sum h R P (fun p hp ↦ ((mem p).1 hp).1)
        (fun p hp nr ↦ (mem p).2 ⟨hp, time p nr⟩),
      relPlaq_eq_sum h' R P (fun p hp ↦ by
        obtain ⟨hb, lo, hi⟩ := (mem p).1 hp
        exact (bad_congr (same p lo hi)).1 hb)
        (fun p hp nr ↦ by
          obtain ⟨lo, hi⟩ := time p nr
          exact (mem p).2 ⟨(bad_congr (same p lo hi)).2 hp, lo, hi⟩)]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨-, lo, hi⟩ := (mem p).1 (mem_filter.1 hp).1
    exact plates_congr (same p lo hi)
  have one : ∀ {b b' : Cell 2 → Col} {τ τ' : ℤ → ℤ}, NearPath s τ b → NearPath s τ' b' →
      Clear r N₀ s b ∅ 0 → Clear r N₀ s b ∅ n →
      (∀ x, 0 ≤ tm s x → tm s x ≤ n → b x = b' x) →
      relBig N₀ R (Groups.plaqs b) ⊆ relBig N₀ R (Groups.plaqs b') := by
    rintro b b' τ τ' hb hb' d1 d2 ag ⟨u, w⟩ ⟨hw, big, g⟩
    change w ∈ R at hw
    change N₀ < Groups.plaqs b u at big
    change (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs b u) at g
    have i := inside w hw
    have self : (Groups.gap u u : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs b u) := by
      rw [show Groups.gap u u = 0 from Nat.le_zero.1 (Groups.gap_le_iff.2 fun i ↦ by simp),
        Nat.cast_zero]
      positivity
    have lo : (r : ℤ) < tm s u := by
      rcases lt_or_ge (tm s u) 0 with q | q
      · have := d1.disc_left big q g
        omega
      · have := d1.disc_right big q self
        omega
    have hi : tm s u < n - r := by
      rcases lt_or_ge (tm s u) n with q | q
      · have := d2.disc_left big q self
        omega
      · have := d2.disc_right big q g
        omega
    have e : Groups.plaqs b u = Groups.plaqs b' u :=
      plaqs_agree hb hb' fun x x1 x2 ↦ ag x (by omega) (by omega)
    exact ⟨hw, show N₀ < Groups.plaqs b' u by omega,
      show (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs b' u) by rwa [← e]⟩
  have big : relBig N₀ R (Groups.plaqs a) = relBig N₀ R (Groups.plaqs a') :=
    Set.Subset.antisymm (one h h' c1 c2 agree)
      (one h' h c1' c2' fun x l u ↦ (agree x l u).symm)
  unfold nR
  rw [plaq, big]

/-- `Θ♭` of a field, symmetrised, between two clear times. -/
theorem thMean_inner (ga : Good s σ a) (gb : Good s σ' a') (c1 : Clear r N₀ s a ∅ 0)
    (c2 : Clear r N₀ s a ∅ n) (c1' : Clear r N₀ s a' ∅ 0) (c2' : Clear r N₀ s a' ∅ n)
    (agree : ∀ x, 0 ≤ tm s x → tm s x ≤ n → a x = a' x) (h : Envs Q₀ H L M a R)
    (h' : Envs Q₀ H L M a' R) (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r)
    (inside : ∀ w ∈ R, (r : ℤ) < tm s w ∧ tm s w < n - r) (card : R.card ≤ N₀) :
    thMean Q₀ H L M β a R = thMean Q₀ H L M β a' R := by
  have one := thRaw_inner (β := β) (A := 0) (B := n) ga gb c1 c2 c1' c2' agree h.1 h'.1 big room
    (fun w hw ↦ by rw [zero_add]; exact inside w hw) card
  have two := thRaw_inner (β := β) (A := 0) (B := n) (good_mir ga) (good_mir gb) (clear_mir c1)
    (clear_mir c2) (clear_mir c1') (clear_mir c2')
    (fun x l u ↦ by
      rw [mir_apply, mir_apply, agree _ (by rwa [tm_mirrorCell]) (by rwa [tm_mirrorCell])])
    h.2 h'.2 big room (R := R.image mirrorCell) (fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
      rw [tm_mirrorCell, zero_add]
      exact inside x hx) (card_image_le.trans card)
  unfold thMean
  rw [one, two]

/-- The x-parts of the times between two clear times. -/
theorem xT_inner (h : NearPath s σ a) (h' : NearPath s σ' a') (c1 : Clear r N₀ s a ∅ 0)
    (c2 : Clear r N₀ s a ∅ n) (c1' : Clear r N₀ s a' ∅ 0) (c2' : Clear r N₀ s a' ∅ n)
    (agree : ∀ x, 0 ≤ tm s x → tm s x ≤ n → a x = a' x) (room : 7 ≤ r) (load : 27 ≤ N₀)
    {t : ℤ} (lo : 0 ≤ t) (hi : t < n) :
    xT rm ρ₀ N₀ c s a t = xT rm ρ₀ N₀ c s a' t := by
  have J : Junction r N₀ s 0 σ' σ a' a :=
    ⟨room, load, h', h, fun x hx ↦ (agree x hx.ge (by omega)).symm, c1', c1⟩
  obtain ⟨d, hd⟩ : ∃ d, d = glue s 0 a' a := ⟨_, rfl⟩
  have dn : Clear r N₀ s d ∅ n := by
    rw [hd]
    exact (J.clear_iff_right (D := ∅) (k := (n : ℤ)) (Int.natCast_nonneg n)).2 c2
  have nd : NearPath s (fun t ↦ if t < 0 then σ' t else σ t) d := by
    rw [hd]
    exact J.near
  have da : ∀ x, 0 ≤ tm s x → d x = a x := by
    intro x hx
    rw [hd]
    unfold glue
    rw [if_neg (not_lt.2 hx)]
  have J' : Junction r N₀ s n (fun t ↦ if t < 0 then σ' t else σ t) σ' d a' :=
    ⟨room, load, nd, h', fun x hx ↦ (da x (by omega)).trans (agree x (by omega) hx.le), dn, c2'⟩
  have whole : glue s n d a' = a' := by
    funext x
    unfold glue
    split_ifs with q
    · rcases lt_or_ge (tm s x) 0 with p | p
      · rw [hd]
        unfold glue
        rw [if_pos p]
      · exact (da x p).trans (agree x p q.le)
    · rfl
  have one := J'.xT_lt (rm := rm) (ρ₀ := ρ₀) (c := c) hi
  rw [whole] at one
  have two := J.xT_ge (rm := rm) (ρ₀ := ρ₀) (c := c) lo
  rw [← hd] at two
  rw [one, two]

/-- **The weight of a block depends on its field between its ends.** -/
theorem Block.wt_inner {B B' : Block r N₀ s} (len : B'.n = B.n)
    (agree : ∀ x, 0 ≤ tm s x → tm s x ≤ B.n → B.b x = B'.b x) (room : 7 ≤ r) (load : 27 ≤ N₀)
    (big : 4 * Real.sqrt N₀ + 10 < r) (wide : 2 * rm + 8 ≤ r) {D : Finset (Finset (Cell 2))}
    (inside : ∀ R ∈ D, R.card ≤ N₀ ∧ ∀ w ∈ R, (r : ℤ) < tm s w ∧ tm s w < B.n - r)
    (envs : ∀ R ∈ D, Envs Q₀ H L M B.b R) (envs' : ∀ R ∈ D, Envs Q₀ H L M B'.b R) :
    B.wt D Q₀ H L M rm ρ₀ β c = B'.wt D Q₀ H L M rm ρ₀ β c := by
  have e2 : Clear r N₀ s B'.b ∅ B.n := by
    rw [← len]
    exact B'.clear_end
  have exc : B.exc = B'.exc := by
    unfold Block.exc
    rw [len]
    refine sum_congr rfl fun i hi ↦ texc_congr fun x l u ↦ ?_
    rw [mem_range] at hi
    exact agree x (by omega) (by omega)
  have x : B.xB rm ρ₀ c = B'.xB rm ρ₀ c := by
    rw [B.xB_eq room load (fun u h _ _ ↦ mem_large_block room load B h),
      B'.xB_eq room load (fun u h _ _ ↦ mem_large_block room load B' h), len]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    exact xT_inner B.good.near B'.good.near B.clear_start B.clear_end B'.clear_start e2 agree
      room load ht.1 ht.2
  unfold Block.wt
  rw [exc, x, len]
  congr 1
  refine prod_congr rfl fun R hR ↦ ?_
  obtain ⟨card, ins⟩ := inside R hR
  have n := nR_inner (rm := rm) B.good.near B'.good.near B.clear_start B.clear_end
    B'.clear_start e2 agree wide ins
  have th := thMean_inner (β := β) B.good B'.good B.clear_start B.clear_end B'.clear_start e2
    agree (envs R hR) (envs' R hR) big (by omega) ins card
  change Real.exp (thMean Q₀ H L M β B.b R + Real.exp (-(c / 2) * R.card) * nR rm N₀ B.b R) - 1 =
    Real.exp (thMean Q₀ H L M β B'.b R + Real.exp (-(c / 2) * R.card) * nR rm N₀ B'.b R) - 1
  rw [n, th]

end ColdIsing.Stepped
