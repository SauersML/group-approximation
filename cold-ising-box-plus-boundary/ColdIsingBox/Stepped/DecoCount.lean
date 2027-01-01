/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockCount
public import ColdIsingBox.Stepped.Psi
public import ColdIsingBox.Stepped.NearWeight

/-!
# The number of decorated blocks

Lemma L11 of `DESIGN-P7.md`.  A decoration of a block is a finite family of connected sets of
cells, each of which is relevant for the field of the block.  The relevant sets have a cell near
the loaded cells of the block, and there are few families of connected sets through given cells.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site Bond)

variable {s : ℤ} {r N₀ : ℕ}

/-- **Families of connected sets through the cells of `A` of total size at most `E`.** -/
theorem card_families_le (𝔇 : Finset (Finset (Finset (Site 2)))) (A : Finset (Site 2)) (E : ℕ)
    (h : ∀ D ∈ 𝔇, (∀ R ∈ D, FootLinked R ∧ ∃ v ∈ A, v ∈ R) ∧ ∑ R ∈ D, R.card ≤ E) :
    (𝔇.card : ℝ) ≤ Real.exp (5 * E + A.card) := by
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞, 𝒞 = 𝔇.biUnion id := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Finset (Site 2) → ℝ, ∀ R, q R = Real.exp (-(10 / 2) * R.card) :=
    ⟨_, fun _ ↦ rfl⟩
  have q0 : ∀ R, 0 ≤ q R := fun R ↦ hq R ▸ (Real.exp_pos _).le
  have linked : ∑ R ∈ 𝒞, q R ≤ A.card := by
    simp only [hq]
    have mem : ∀ R ∈ 𝒞, FootLinked R ∧ ∃ v ∈ A, v ∈ R := by
      intro R hR
      rw [h𝒞, mem_biUnion] at hR
      obtain ⟨D, hD, hR⟩ := hR
      exact (h D hD).1 R hR
    refine (sum_exp_linked_le (c := 10) le_rfl A 𝒞 mem).trans ?_
    have half : Real.exp (-(10 / 2)) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ two_pos ?_
      have := Real.add_one_le_exp (10 / 2 : ℝ)
      linarith
    have a : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    nlinarith
  have each : ∀ D ∈ 𝔇, Real.exp (-(5 * E)) ≤ ∏ R ∈ D, q R := by
    intro D hD
    simp only [hq]
    rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum, ← Nat.cast_sum]
    have : ((∑ R ∈ D, R.card : ℕ) : ℝ) ≤ E := by exact_mod_cast (h D hD).2
    linarith
  have sum : (𝔇.card : ℝ) * Real.exp (-(5 * E)) ≤ Real.exp A.card := by
    have a : ∑ D ∈ 𝔇, Real.exp (-(5 * E)) ≤ ∑ D ∈ 𝔇, ∏ R ∈ D, q R := sum_le_sum each
    have b : ∑ D ∈ 𝔇, ∏ R ∈ D, q R ≤ ∑ D ∈ 𝒞.powerset, ∏ R ∈ D, q R := by
      refine sum_le_sum_of_subset_of_nonneg (fun D hD ↦ ?_)
        fun D _ _ ↦ prod_nonneg fun R _ ↦ q0 R
      rw [mem_powerset, h𝒞]
      exact subset_biUnion_of_mem id hD
    rw [sum_const, nsmul_eq_mul] at a
    refine a.trans (b.trans ?_)
    rw [← prod_one_add]
    refine (prod_le_prod₀ (fun R _ ↦ by have := q0 R; linarith)
      (g := fun R ↦ Real.exp (q R)) fun R _ ↦ by
        rw [add_comm]
        exact Real.add_one_le_exp _).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    exact linked
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at sum
  rwa [add_comm]

variable {B : Block r N₀ s}

/-- The cells near which every relevant set of the block has a cell. -/
noncomputable def anchors (B : Block r N₀ s) (rm E : ℕ) : Finset (Cell 2) :=
  (loaded B (E + rm)).biUnion fun u ↦ Groups.cube u (2 * rad B u + rm)

theorem card_anchors_le {rm E : ℕ} (hE : B.exc + B.n ≤ E) :
    (anchors B rm E).card ≤ (13 + 2 * rm) ^ 2 * (18 * (9 * (E + rm) + 332)) := by
  have square : ∀ u ∈ loaded B (E + rm),
      (Groups.cube u (2 * rad B u + rm)).card ≤ (13 + 2 * rm) ^ 2 * Groups.plaqs B.b u := by
    intro u hu
    have pos : 1 ≤ Groups.plaqs B.b u := Nat.one_le_iff_ne_zero.2 (mem_loaded.1 hu).1
    have root : 1 ≤ Nat.sqrt (Groups.plaqs B.b u) := Nat.le_sqrt'.2 (by simpa using pos)
    have b := Nat.sqrt_le' (Groups.plaqs B.b u)
    have c : 2 * (2 * rad B u + rm) + 1 ≤ (13 + 2 * rm) * Nat.sqrt (Groups.plaqs B.b u) := by
      unfold rad
      nlinarith
    rw [Groups.card_cube]
    refine (Nat.pow_le_pow_left c 2).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ b
  refine card_biUnion_le.trans ((sum_le_sum square).trans ?_)
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (sum_loaded_le (by push_cast; omega))

/-- **A relevant set in the window of the block has a cell among the anchors.** -/
theorem exists_anchor {rm E : ℕ} (hE : B.exc + B.n ≤ E) {R : Finset (Cell 2)}
    (window : ∀ w ∈ R, 0 ≤ tm s w ∧ tm s w ≤ B.n) (rel : 1 ≤ nR rm N₀ B.b R) :
    ∃ w ∈ anchors B rm E, w ∈ R := by
  have hw0 : halfWin (E + rm) = 4 * (E + rm : ℕ) + 150 := rfl
  have ex : ∃ u, ∃ w ∈ R, Groups.plaqs B.b u ≠ 0 ∧ (∃ q ∈ bad B.b, u ∈ near {q}) ∧
      (Groups.gap u w ≤ rm ∨ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs B.b u)) := by
    have loadedOf : ∀ u, ∀ q ∈ bad B.b, u ∈ near {q} → Groups.plaqs B.b u ≠ 0 := by
      intro u q hq hn
      rw [plaqs_eq_sum B.good.near]
      have m : q ∈ badAround B.b u := mem_badAround.2 ⟨hq, hn⟩
      have one := (plates_bounds B hq).1
      have le := single_le_sum (f := platesOver B.b) (fun _ _ ↦ Nat.zero_le _) m
      omega
    unfold nR at rel
    rcases (by omega : 1 ≤ (relPlaq rm R B.b).ncard ∨
        1 ≤ (relBig N₀ R (Groups.plaqs B.b)).ncard) with h | h
    · obtain ⟨q, -, hq, u, hu, w, wR, g⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
        (relPlaq rm R B.b).ncard ≠ 0)
      exact ⟨u, w, wR, loadedOf u _ hq hu, ⟨_, hq, hu⟩, Or.inl g⟩
    · obtain ⟨⟨u, w⟩, wR, big, g⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
        (relBig N₀ R (Groups.plaqs B.b)).ncard ≠ 0)
      have nz : Groups.plaqs B.b u ≠ 0 := by
        change N₀ < Groups.plaqs B.b u at big
        omega
      exact ⟨u, w, wR, nz, near_of_plaqs nz, Or.inr g⟩
  obtain ⟨u, w, wR, nz, ⟨q, hq, hn⟩, d⟩ := ex
  have small : Groups.gap u w ≤ 2 * rad B u + rm := by
    rcases d with d | d
    · omega
    have sq : Real.sqrt (Groups.plaqs B.b u) ≤ (Nat.sqrt (Groups.plaqs B.b u) : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact_mod_cast (Nat.lt_succ_sqrt' _).le
    have : Groups.gap u w ≤ 2 * (Nat.sqrt (Groups.plaqs B.b u) + 1) := by
      have := d.trans (mul_le_mul_of_nonneg_left sq zero_le_two)
      exact_mod_cast this
    unfold rad
    omega
  have far : Groups.gap u w ≤ 2 * (E + 35) + rm := by
    have p := plaqs_block_le B u
    have q' : Groups.plaqs B.b u ≤ E + 33 := by
      have : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
      omega
    have := (Nat.sqrt_le_self (Groups.plaqs B.b u)).trans q'
    rcases d with d | d
    · omega
    unfold rad at small
    have sq : Real.sqrt (Groups.plaqs B.b u) ≤ (Nat.sqrt (Groups.plaqs B.b u) : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact_mod_cast (Nat.lt_succ_sqrt' _).le
    have : Groups.gap u w ≤ 2 * (Nat.sqrt (Groups.plaqs B.b u) + 1) := by
      have := d.trans (mul_le_mul_of_nonneg_left sq zero_le_two)
      exact_mod_cast this
    omega
  have near' : u ∈ loaded B (E + rm) := by
    refine mem_loaded.2 ⟨nz, q, mem_winP.2 ⟨hq, ?_⟩, hn⟩
    have tq := ptime_near (s := s) hn
    have tw := window w wR
    rw [Groups.gap_le_iff] at far
    have f0 := far 0
    have f1 := far 1
    unfold tm at tq tw
    push_cast at hw0
    omega
  refine ⟨w, mem_biUnion.2 ⟨u, near', ?_⟩, wR⟩
  rw [Groups.mem_cube]
  exact small

/-- **The number of decorated normal blocks.**  The constant depends on the radius `rm` of the
relevance only. -/
theorem exists_card_decorated (rm : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (r N₀ : ℕ) (s u₀ : ℤ) (E : ℕ) (𝔅 : Finset (Block r N₀ s × Finset (Finset (Cell 2)))),
      (∀ p ∈ 𝔅, p.1.Normal ∧ p.1.u = u₀ ∧
        p.1.exc + p.1.n + ((∑ R ∈ p.2, R.card : ℕ) : ℤ) ≤ E ∧
        ∀ R ∈ p.2, FootLinked R ∧ 1 ≤ nR rm N₀ p.1.b R ∧
          ∀ w ∈ R, 0 ≤ tm s w ∧ tm s w ≤ p.1.n) →
        Set.InjOn (fun p : Block r N₀ s × Finset (Finset (Cell 2)) ↦
          (p.1.n, p.1.v, p.1.b, p.2)) 𝔅 →
          (𝔅.card : ℝ) ≤ Real.exp (c * (E + 1)) := by
  obtain ⟨c₀, c00, blocks⟩ := exists_card_blocks
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (13 + 2 * rm) ^ 2 * (18 * (9 * rm + 332)) := ⟨_, rfl⟩
  refine ⟨c₀ + 5 + M, by positivity, fun r N₀ s u₀ E 𝔅 h inj ↦ ?_⟩
  obtain ⟨key, hkey⟩ : ∃ key : Block r N₀ s × Finset (Finset (Cell 2)) →
      ℕ × ℤ × (Cell 2 → Col), ∀ p, key p = (p.1.n, p.1.v, p.1.b) := ⟨_, fun _ ↦ rfl⟩
  have rep : ∀ k ∈ 𝔅.image key, ∃ p ∈ 𝔅, key p = k := fun k hk ↦ mem_image.1 hk
  choose ρ ρm ρk using rep
  -- the blocks
  have few : ((𝔅.image key).card : ℝ) ≤ Real.exp (c₀ * (E + 1)) := by
    have e : ((𝔅.image key).attach.image fun k ↦ (ρ k.1 k.2).1).card = (𝔅.image key).card := by
      refine (card_image_of_injOn fun k _ k' _ q ↦ Subtype.ext ?_).trans card_attach
      rw [← ρk k.1 k.2, ← ρk k'.1 k'.2, hkey, hkey]
      change (ρ k.1 k.2).1 = (ρ k'.1 k'.2).1 at q
      rw [q]
    rw [← e]
    refine blocks r N₀ s u₀ E _ (fun B hB ↦ ?_) fun B hB B' hB' q ↦ ?_
    · obtain ⟨k, -, rfl⟩ := mem_image.1 hB
      obtain ⟨a, b, c, -⟩ := h _ (ρm k.1 k.2)
      exact ⟨a, b, by omega⟩
    · rw [mem_coe] at hB hB'
      obtain ⟨k, -, rfl⟩ := mem_image.1 hB
      obtain ⟨k', -, rfl⟩ := mem_image.1 hB'
      have : k = k' := by
        refine Subtype.ext ?_
        rw [← ρk k.1 k.2, ← ρk k'.1 k'.2, hkey, hkey]
        exact q
      rw [this]
  -- the decorations of one block
  have fiber : ∀ k ∈ 𝔅.image key, ((𝔅.filter fun p ↦ key p = k).card : ℝ) ≤
      Real.exp ((5 + M) * (E + 1)) := by
    intro k hk
    obtain ⟨-, -, le, -⟩ := h _ (ρm k hk)
    obtain ⟨B, hB⟩ : ∃ B, B = (ρ k hk).1 := ⟨_, rfl⟩
    have leB : B.exc + B.n ≤ E := by
      rw [hB]
      omega
    have same : ∀ p ∈ 𝔅.filter (fun p ↦ key p = k), p.1.n = B.n ∧ p.1.v = B.v ∧
        p.1.b = B.b := by
      intro p hp
      have e : key p = key (ρ k hk) := (mem_filter.1 hp).2.trans (ρk k hk).symm
      rw [hkey, hkey, ← hB] at e
      simp only [Prod.mk.injEq] at e
      exact e
    have card : (𝔅.filter fun p ↦ key p = k).card =
        ((𝔅.filter fun p ↦ key p = k).image Prod.snd).card := by
      refine (card_image_of_injOn fun p hp p' hp' q ↦ ?_).symm
      rw [mem_coe] at hp hp'
      obtain ⟨a, b, c⟩ := same p hp
      obtain ⟨a', b', c'⟩ := same p' hp'
      refine inj (mem_filter.1 hp).1 (mem_filter.1 hp').1 ?_
      change (p.1.n, p.1.v, p.1.b, p.2) = (p'.1.n, p'.1.v, p'.1.b, p'.2)
      rw [a, b, c, a', b', c', q]
    have count := card_families_le ((𝔅.filter fun p ↦ key p = k).image Prod.snd)
      (anchors B rm E) E fun D hD ↦ by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hD
        obtain ⟨a, b, c⟩ := same p hp
        obtain ⟨-, -, size, sets⟩ := h p (mem_filter.1 hp).1
        refine ⟨fun R hR ↦ ?_, ?_⟩
        · obtain ⟨linked, rel, window⟩ := sets R hR
          rw [c] at rel
          exact ⟨linked, exists_anchor leB (a ▸ window) rel⟩
        · have := p.1.exc_nonneg
          have x := Int.ofNat_le.1 (le_trans (le_add_of_nonneg_left
            (add_nonneg p.1.exc_nonneg (Int.natCast_nonneg p.1.n))) size)
          convert x
    rw [card]
    refine count.trans (Real.exp_le_exp.2 ?_)
    have a := card_anchors_le (rm := rm) leB
    have b : (anchors B rm E).card ≤ M * (E + 1) := by
      refine a.trans ?_
      rw [hM, mul_assoc, mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
      have x : 9 * E ≤ (9 * rm + 332) * E := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_succ]
      omega
    have c : ((anchors B rm E).card : ℝ) ≤ M * (E + 1) := by exact_mod_cast b
    have e0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    rw [add_mul]
    linarith only [c, e0]
  have split := card_eq_sum_card_fiberwise (f := key) (s := 𝔅) (t := 𝔅.image key)
    fun p hp ↦ mem_image_of_mem _ hp
  have total : (𝔅.card : ℝ) ≤ ((𝔅.image key).card : ℝ) * Real.exp ((5 + M) * (E + 1)) := by
    conv_lhs => rw [split, Nat.cast_sum]
    refine (sum_le_sum fiber).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  refine total.trans ((mul_le_mul_of_nonneg_right few (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

end ColdIsing.Stepped
