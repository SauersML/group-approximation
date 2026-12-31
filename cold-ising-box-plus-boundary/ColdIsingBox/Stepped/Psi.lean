/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Bound

/-!
# The sum of the `x_R = ψ_R n_R` is local

Lemma L6 of `DESIGN-P7.md`, in the form used for bounds: the sum of `ψ_R n_R` over any family of
connected sets is at most a small multiple of the number of bad plaquettes near these sets plus the
sum of the large loads.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site Bond)

/-- The connected sets through the cells of `C` have a small total weight. -/
theorem sum_exp_linked_le {c : ℝ} (hc : 10 ≤ c) (C : Finset (Site 2))
    (𝓡 : Finset (Finset (Site 2))) (h : ∀ R ∈ 𝓡, FootLinked R ∧ ∃ v ∈ C, v ∈ R) :
    ∑ R ∈ 𝓡, Real.exp (-(c / 2) * R.card) ≤ 2 * C.card * Real.exp (-(c / 2)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-(c / 2)) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := hx ▸ (Real.exp_pos _).le
  have x1 : x ≤ 1 / 100 := by
    have h₁ : (100 : ℝ) ≤ Real.exp 5 := by
      have a := Real.exp_one_gt_d9
      have e : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [e]
      exact le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (show (2.7 : ℝ) ≤ Real.exp 1 by linarith) 5)
    have h₂ : x ≤ Real.exp (-5) := hx ▸ Real.exp_le_exp.2 (by linarith)
    refine h₂.trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h₁
  have pw : ∀ R : Finset (Site 2), Real.exp (-(c / 2) * R.card) = x ^ R.card := by
    intro R
    rw [hx, ← Real.exp_nat_mul, mul_comm]
  have hxy : x * (1 + 2 * x) ^ 9 ≤ 2 * x := by
    have h₁ : (1 + 2 * x) ^ 9 ≤ (1 + 2 * (1 / 100)) ^ 9 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 9
    have h₂ : (1 + 2 * (1 / 100 : ℝ)) ^ 9 ≤ 2 := by norm_num
    have := mul_le_mul_of_nonneg_left (h₁.trans h₂) x0
    linarith
  have hΔ : ∀ v : Site 2, (Groups.cube v 1).card ≤ 9 := by
    intro v
    rw [Groups.card_cube]
    norm_num
  have one : ∀ v : Site 2,
      ∑ R ∈ 𝓡.filter (fun R ↦ v ∈ R), x ^ R.card ≤ 2 * x := by
    intro v
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun R hR ↦ ?_) fun _ _ _ ↦ pow_nonneg x0 _)
      (LinkedSets.sum_linked_le (nb := fun u : Site 2 ↦ Groups.cube u 1) (Δ := 9) x0
        (by linarith) hxy hΔ (𝓡.biUnion id) v)
    obtain ⟨hR, hv⟩ := mem_filter.1 hR
    exact mem_filter.2 ⟨mem_powerset.2 (subset_biUnion_of_mem id hR), hv, (h R hR).1⟩
  rw [sum_congr rfl fun R _ ↦ pw R, ← hx]
  have split : ∑ R ∈ 𝓡, x ^ R.card ≤ ∑ v ∈ C, ∑ R ∈ 𝓡.filter (fun R ↦ v ∈ R), x ^ R.card := by
    rw [sum_congr rfl fun v _ ↦ sum_filter (fun R ↦ v ∈ R) fun R : Finset (Site 2) ↦ x ^ R.card,
      sum_comm]
    refine sum_le_sum fun R hR ↦ ?_
    obtain ⟨v, hvC, hvR⟩ := (h R hR).2
    have h₁ := single_le_sum (f := fun v ↦ if v ∈ R then x ^ R.card else 0)
      (fun _ _ ↦ by
        split_ifs
        · exact pow_nonneg x0 _
        · exact le_rfl) hvC
    rwa [if_pos hvR] at h₁
  refine split.trans ((sum_le_sum fun v _ ↦ one v).trans (le_of_eq ?_))
  rw [sum_const, nsmul_eq_mul]
  ring

/-- The plaquettes part of L6. -/
theorem sum_exp_relPlaq_le {c : ℝ} (hc : 10 ≤ c) {b : Cell 2 → Col} (hb : ∀ x, IsColumn (b x))
    (r : ℕ) (𝓡 : Finset (Finset (Site 2))) (h𝓡 : ∀ R ∈ 𝓡, FootLinked R)
    (P : Finset (Plaq 2)) (hP : ∀ R ∈ 𝓡, ∀ q ∈ relPlaq r R b, q ∈ P) :
    ∑ R ∈ 𝓡, Real.exp (-(c / 2) * R.card) * (relPlaq r R b).ncard ≤
      2 * Real.exp (-(c / 2)) * (2 * r + 5) ^ 2 * P.card := by
  have e : ∀ R ∈ 𝓡, Real.exp (-(c / 2) * R.card) * (relPlaq r R b).ncard =
      ∑ q ∈ P, if q ∈ relPlaq r R b then Real.exp (-(c / 2) * R.card) else 0 := by
    intro R hR
    have h₁ : relPlaq r R b = ↑(P.filter fun q ↦ q ∈ relPlaq r R b) := by
      ext q
      rw [coe_filter]
      exact ⟨fun h ↦ ⟨hP R hR q h, h⟩, fun h ↦ h.2⟩
    conv_lhs => rw [h₁, Set.ncard_coe_finset]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl e, sum_comm]
  have one : ∀ q ∈ P, (∑ R ∈ 𝓡, if q ∈ relPlaq r R b then Real.exp (-(c / 2) * R.card) else 0) ≤
      2 * Real.exp (-(c / 2)) * (2 * r + 5) ^ 2 := by
    intro q _
    rw [← sum_filter]
    set x : Cell 2 := match q.under with
      | .cell x => x
      | .face x _ => x with hx
    have near2 : ∀ u ∈ near {q.under}, Groups.gap x u ≤ 2 := by
      rintro u ⟨v, ⟨p, hp, hvp⟩, hvu⟩
      rw [Set.mem_singleton_iff.1 hp] at hvp
      have hv : ∀ j, u j ≤ v j ∧ v j ≤ u j + 1 := hvu
      have hxv : ∀ j, x j ≤ v j ∧ v j ≤ x j + 1 := by
        rw [hx]
        cases hq : q.under with
        | cell y =>
          rw [hq] at hvp
          exact hvp
        | face y i =>
          rw [hq] at hvp
          exact hvp.2
      refine Groups.gap_le_iff.2 fun j ↦ ?_
      have := hxv j
      have := hv j
      omega
    refine (sum_exp_linked_le hc (Groups.cube x (r + 2)) _ fun R hR ↦ ?_).trans (le_of_eq ?_)
    · obtain ⟨hR, -, -, u, hu, w, hw, hg⟩ := mem_filter.1 hR
      refine ⟨h𝓡 R hR, w, Groups.mem_cube.2 (Groups.gap_le_iff.2 fun j ↦ ?_), hw⟩
      have h₁ := Groups.gap_le_iff.1 (near2 u hu) j
      have h₂ := Groups.gap_le_iff.1 hg j
      omega
    · rw [Groups.card_cube]
      push_cast
      ring
  refine (sum_le_sum one).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  ring

/-- The large loads part of L6. -/
theorem sum_exp_relBig_le {c : ℝ} (hc : 10 ≤ c) {N : Cell 2 → ℕ} {B : ℕ} (hB : ∀ u, N u ≤ B)
    (N₀ : ℕ) (𝓡 : Finset (Finset (Site 2))) (h𝓡 : ∀ R ∈ 𝓡, FootLinked R)
    (U : Finset (Cell 2)) (hU : ∀ R ∈ 𝓡, ∀ p ∈ relBig N₀ R N, p.1 ∈ U) :
    ∑ R ∈ 𝓡, Real.exp (-(c / 2) * R.card) * (relBig N₀ R N).ncard ≤
      2 * Real.exp (-(c / 2)) * 25 * ∑ u ∈ U, (N u : ℝ) := by
  set D : Cell 2 → Finset (Cell 2) := fun u ↦
    (Groups.cube u (2 * Nat.sqrt (N u) + 1)).filter fun w ↦
      N₀ < N u ∧ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (N u) with hD
  have mem : ∀ R : Finset (Cell 2), ∀ p, p ∈ relBig N₀ R N → p.2 ∈ D p.1 := by
    rintro R p ⟨-, hN, hg⟩
    refine mem_filter.2 ⟨Groups.mem_cube.2 ?_, hN, hg⟩
    have h₁ : Real.sqrt (N p.1) < Nat.sqrt (N p.1) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
    have h₂ : (Groups.gap p.1 p.2 : ℝ) < ((2 * Nat.sqrt (N p.1) + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h₃ : Groups.gap p.1 p.2 < 2 * Nat.sqrt (N p.1) + 2 := by exact_mod_cast h₂
    omega
  have e : ∀ R ∈ 𝓡, Real.exp (-(c / 2) * R.card) * (relBig N₀ R N).ncard =
      ∑ u ∈ U, ∑ w ∈ D u, if w ∈ R then Real.exp (-(c / 2) * R.card) else 0 := by
    intro R hR
    have h₁ : relBig N₀ R N = ↑((U.sigma fun u ↦ (D u).filter fun w ↦ w ∈ R).image
        fun p ↦ (p.1, p.2)) := by
      ext ⟨u, w⟩
      rw [coe_image]
      constructor
      · intro h
        exact ⟨⟨u, w⟩, mem_coe.2 (mem_sigma.2 ⟨hU R hR _ h,
          mem_filter.2 ⟨mem R _ h, h.1⟩⟩), rfl⟩
      · rintro ⟨⟨u', w'⟩, hp, he⟩
        obtain ⟨-, hw⟩ := mem_sigma.1 (mem_coe.1 hp)
        obtain ⟨hw, hwR⟩ := mem_filter.1 hw
        obtain ⟨-, hN, hg⟩ := mem_filter.1 hw
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hwR, hN, hg⟩
    have inj : Set.InjOn (fun p : Σ _ : Cell 2, Cell 2 ↦ (p.1, p.2))
        ↑(U.sigma fun u ↦ (D u).filter fun w ↦ w ∈ R) := by
      rintro ⟨u, w⟩ _ ⟨u', w'⟩ _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
    conv_lhs => rw [h₁, Set.ncard_coe_finset, card_image_of_injOn inj, card_sigma]
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl e, sum_comm, mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  rcases Finset.eq_empty_or_nonempty (D u) with h0 | ⟨w₀, hw₀⟩
  · rw [h0]
    simp only [sum_empty, sum_const_zero]
    positivity
  have N1 : 1 ≤ N u := by
    have := (mem_filter.1 hw₀).2.1
    omega
  rw [sum_comm]
  have one : ∀ w ∈ D u, (∑ R ∈ 𝓡, if w ∈ R then Real.exp (-(c / 2) * R.card) else 0) ≤
      2 * Real.exp (-(c / 2)) := by
    intro w _
    rw [← sum_filter]
    refine (sum_exp_linked_le hc {w} _ fun R hR ↦ ?_).trans (le_of_eq ?_)
    · obtain ⟨hR, hw⟩ := mem_filter.1 hR
      exact ⟨h𝓡 R hR, w, mem_singleton_self w, hw⟩
    · rw [card_singleton, Nat.cast_one, mul_one]
  refine (sum_le_sum one).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have card : (D u).card ≤ 25 * N u := by
    refine (card_filter_le _ _).trans ?_
    rw [Groups.card_cube]
    have h₁ := Nat.sqrt_le' (N u)
    have h₂ : 1 ≤ Nat.sqrt (N u) := Nat.le_sqrt.2 (by omega)
    nlinarith
  have card' : ((D u).card : ℝ) ≤ 25 * N u := by exact_mod_cast card
  have := mul_le_mul_of_nonneg_right card'
    (show (0 : ℝ) ≤ 2 * Real.exp (-(c / 2)) by positivity)
  linarith

/-- **L6.**  The sum of `ψ_R n_R` over connected sets is local. -/
theorem sum_exp_relevance_le {c : ℝ} (hc : 10 ≤ c) {H L M Rm r N₀ : ℕ} {g : Cell 2 → ℤ}
    {Q : Finset (Site 2)} {b₀ : Cell 2 → Col} {S : Finset (Cell 2 → Col)}
    (h : Env g Q H L M Rm b₀ S) (𝓡 : Finset (Finset (Site 2))) (h𝓡 : ∀ R ∈ 𝓡, FootLinked R)
    (P : (Cell 2 → Col) → Finset (Plaq 2))
    (hP : ∀ b ∈ insert b₀ S, ∀ R ∈ 𝓡, ∀ q ∈ relPlaq r R b, q ∈ P b)
    (U : Finset (Cell 2)) (hU : ∀ R ∈ 𝓡, ∀ p ∈ relBig N₀ R (sload b₀ S), p.1 ∈ U) :
    ∑ R ∈ 𝓡, Real.exp (-(c / 2) * R.card) * relevance r N₀ b₀ S R ≤
      2 * Real.exp (-(c / 2)) * ((2 * r + 5) ^ 2 * ∑ b ∈ insert b₀ S, ((P b).card : ℝ) +
        25 * ∑ u ∈ U, (sload b₀ S u : ℝ)) := by
  obtain ⟨B, hB⟩ := exists_sload_le h
  have split : ∑ R ∈ 𝓡, Real.exp (-(c / 2) * R.card) * relevance r N₀ b₀ S R =
      (∑ b ∈ insert b₀ S, ∑ R ∈ 𝓡, Real.exp (-(c / 2) * R.card) * (relPlaq r R b).ncard) +
        ∑ R ∈ 𝓡, Real.exp (-(c / 2) * R.card) * (relBig N₀ R (sload b₀ S)).ncard := by
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun R _ ↦ ?_
    unfold relevance
    rw [Nat.cast_add, Nat.cast_sum, mul_add, mul_sum]
  rw [split]
  have h₁ := sum_le_sum fun b hb ↦
    sum_exp_relPlaq_le hc (special_column h hb) r 𝓡 h𝓡 (P b) (hP b hb)
  have h₂ := sum_exp_relBig_le hc hB N₀ 𝓡 h𝓡 U hU
  refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
  rw [← mul_sum]
  ring

end ColdIsing.Stepped
