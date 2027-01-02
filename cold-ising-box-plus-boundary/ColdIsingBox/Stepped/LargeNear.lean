/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Cover
public import ColdIsingBox.Stepped.BlockCounts
public import ColdIsingBox.Stepped.MaxTimes

/-!
# The relevance of a large set near a light time

A linked set of `n` cells within `r + n` of a light time has relevance `O((n + D₀)(n + 1))`,
whatever `n` is (DESIGN-P7 section 12.1).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s u : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r rm N₀ D₀ : ℕ} {R : Finset (Cell 2)}

/-- The excess of an interval around a light time. -/
theorem sum_texc_light (h : NearPath s σ a) (light : Light (texc s a) D₀ u) {d : ℕ}
    (hd : D₀ ≤ d) (A B : ℤ) (hA : u - d ≤ A) (hB : B ≤ u + d + 1) :
    ∑ t ∈ Ico A B, (texc s a t + 1) ≤ d + (B - A).toNat := by
  have one : ∑ t ∈ Ico A B, texc s a t ≤ ∑ t ∈ Icc (u - d) (u + d), texc s a t := by
    refine sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) fun t _ _ ↦ texc_nonneg h t
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_Icc]
    omega
  have two := light d hd
  rw [sum_add_distrib, sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
  omega

/-- **A large load near a light time is linear in the distance.** -/
theorem plaqs_light (h : NearPath s σ a) (light : Light (texc s a) D₀ u) {c : Cell 2} {d : ℕ}
    (hd : D₀ ≤ d) (near : |tm s c - u| + 3 ≤ d) : Groups.plaqs a c ≤ 54 * d + 18 := by
  have n := abs_le.1 (show |tm s c - u| ≤ (d : ℤ) - 3 by omega)
  have sum := sum_plaqs_window (A := u - d) (B := u + d + 1) (U := {c}) h fun v hv ↦ by
    rw [mem_singleton] at hv
    subst hv
    omega
  rw [sum_singleton] at sum
  have le := sum_texc_light h light hd (u - d) (u + d + 1) le_rfl le_rfl
  have e : (u + d + 1 - (u - d)).toNat = 2 * d + 1 := by omega
  rw [e] at le
  omega

/-- **The relevance of a linked set near a light time.** -/
theorem nR_light (h : NearPath s σ a) (light : Light (texc s a) D₀ u) (D1 : 1 ≤ D₀)
    (linked : FootLinked R) {w : Cell 2} (hw : w ∈ R) (close : |tm s w - u| ≤ r + R.card) :
    nR rm N₀ a R ≤
      200000 * (r + 3 * R.card + D₀ + 2 * rm + 4) * (R.card + 1) := by
  have cw := abs_le.1 close
  obtain ⟨M, hM⟩ : ∃ M, M = r + 3 * R.card + D₀ + 2 * rm + 4 := ⟨_, rfl⟩
  rw [← hM]
  have M4 : 4 ≤ M := by omega
  have times : ∀ v ∈ R, |tm s v - u| ≤ r + 3 * R.card := by
    intro v hv
    have := abs_le.1 (abs_tm_linked (s := s) linked (le_refl R.card) hw hv)
    rw [abs_le]
    omega
  -- the large loads which reach `R`
  have loads : ∀ c v : Cell 2, v ∈ R →
      (Groups.gap c v : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a c) →
      |tm s c - u| + 3 ≤ (2000 * M : ℕ) ∧ Groups.gap v c ≤ 900 * M := by
    intro c v hv g
    obtain ⟨m, hm⟩ : ∃ m, m = Groups.plaqs a c := ⟨_, rfl⟩
    rw [← hm] at g
    have tv := abs_le.1 (times v hv)
    have tc := abs_le.1 (abs_tm_sub_le (s := s) c v)
    have gap4 : Groups.gap c v ^ 2 ≤ 4 * m := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) g 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
      norm_num at this
      exact_mod_cast this
    have bound : m ≤ 200000 * M := by
      have := plaqs_light h light (c := c) (d := M + 2 * Groups.gap c v) (by omega) (by
        have : |tm s c - u| ≤ r + 3 * R.card + 2 * Groups.gap c v := by
          rw [abs_le]
          omega
        push_cast
        omega)
      rw [← hm] at this
      by_contra big
      rw [not_le] at big
      have g2 : Groups.gap c v * 400 ≤ m := by
        by_contra q
        rw [not_le] at q
        have : m * m < 160000 * (4 * m) := by
          have sq : m * m < (Groups.gap c v * 400) * (Groups.gap c v * 400) :=
            Nat.mul_lt_mul'' q q
          nlinarith
        have : m < 640000 := by
          by_contra z
          rw [not_lt] at z
          have := Nat.mul_le_mul_right m z
          omega
        have : Groups.gap c v ≤ 1600 := by
          by_contra z
          rw [not_le] at z
          have := Nat.mul_le_mul z.le z.le
          rw [sq] at gap4
          omega
        omega
      omega
    have far : Groups.gap c v ≤ 900 * M := by
      by_contra q
      rw [not_le] at q
      have one := Nat.mul_le_mul q.le q.le
      have two : M ≤ M * M := Nat.le_mul_self M
      have e : 900 * M * (900 * M) = 810000 * (M * M) := by ring
      rw [sq] at gap4
      omega
    refine ⟨?_, by rwa [Groups.gap_comm]⟩
    have : |tm s c - u| ≤ r + 3 * R.card + 2 * Groups.gap c v := by
      rw [abs_le]
      omega
    push_cast
    omega
  obtain ⟨U, hU⟩ : ∃ U : Finset (Cell 2), U = (R.biUnion fun v ↦ Groups.cube v (900 * M)).filter
      fun c ↦ N₀ < Groups.plaqs a c ∧ ∃ v ∈ R,
        (Groups.gap c v : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a c) := ⟨_, rfl⟩
  have big : relBig N₀ R (Groups.plaqs a) ⊆ ((U ×ˢ R : Finset (Cell 2 × Cell 2)) : Set _) := by
    intro p hp
    obtain ⟨mR, load, g⟩ := hp
    refine Finset.mem_coe.2 (mem_product.2 ⟨?_, mR⟩)
    rw [hU, mem_filter, mem_biUnion]
    exact ⟨⟨p.2, mR, Groups.mem_cube.2 (loads p.1 p.2 mR g).2⟩, load, p.2, mR, g⟩
  have Ucard : U.card ≤ 110000 * M := by
    have near : ∀ c ∈ U, |tm s c - u| + 3 ≤ (2000 * M : ℕ) ∧ N₀ < Groups.plaqs a c := by
      intro c hc
      rw [hU, mem_filter] at hc
      obtain ⟨-, load, v, hv, g⟩ := hc
      exact ⟨(loads c v hv g).1, load⟩
    have sum := sum_plaqs_window (A := u - (2000 * M : ℕ)) (B := u + (2000 * M : ℕ) + 1)
      (U := U) h fun c hc ↦ by
        have := abs_le.1 (show |tm s c - u| ≤ ((2000 * M : ℕ) : ℤ) - 3 by
          have := (near c hc).1
          omega)
        omega
    have le := sum_texc_light h light (d := 2000 * M) (by omega)
      (u - (2000 * M : ℕ)) (u + (2000 * M : ℕ) + 1) le_rfl le_rfl
    have e : (u + (2000 * M : ℕ) + 1 - (u - (2000 * M : ℕ))).toNat = 2 * (2000 * M) + 1 := by
      omega
    rw [e] at le
    have one : (U.card : ℤ) ≤ ∑ c ∈ U, (Groups.plaqs a c : ℤ) := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_le_sum fun c hc ↦ ?_
      have := (near c hc).2
      omega
    omega
  have two : (relBig N₀ R (Groups.plaqs a)).ncard ≤ 110000 * M * R.card := by
    have := Set.ncard_le_ncard big (finite_toSet _)
    rw [Set.ncard_coe_finset, card_product] at this
    exact this.trans (Nat.mul_le_mul_right _ Ucard)
  have one : (relPlaq rm R a).ncard ≤ 20 * M := by
    obtain ⟨Pl, mem, count⟩ := exists_plaq h (Ico (u - M) (u + M + 1))
    have sub : relPlaq rm R a ⊆ (Pl : Set (Plaq 2)) := by
      intro q hq
      obtain ⟨sf, b, near⟩ := ptime_relPlaq (s := s) linked (le_refl R.card) hw hq
      have := abs_le.1 near
      exact mem q sf b (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have le := Set.ncard_le_ncard sub Pl.finite_toSet
    rw [Set.ncard_coe_finset] at le
    have sum := sum_texc_light h light (d := M) (by omega) (u - M) (u + M + 1) le_rfl le_rfl
    have e : (u + M + 1 - (u - M)).toNat = 2 * M + 1 := by omega
    rw [e] at sum
    rw [← mul_sum] at count
    omega
  unfold nR
  have e : 200000 * M * (R.card + 1) = 200000 * (M * R.card) + 200000 * M := by ring
  have e' : 110000 * M * R.card = 110000 * (M * R.card) := by ring
  omega

end ColdIsing.Stepped
