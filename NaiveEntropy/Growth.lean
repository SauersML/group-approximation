/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/NaiveEntropy/Growth.lean` in the repository
SauersML/group-approximation (commit 59ef215f2).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finitely many elements with finite conjugacy classes grow slowly

Let `K` be a finite set that contains `1` and is closed under conjugation by the whole group.  In a word over `K`
all copies of one letter `a` can be moved to the front, and the other letters stay in `K` (`pull_out`).  A word of
length `|K| c` contains some letter at least `c` times, so `|K ^ (|K| c)| ≤ |K| (|K| c + 1) |K ^ (|K| c - c)|`.
Hence the sizes of the powers cannot grow by a fixed factor in every step (`exists_slow`).

`exists_almost_invariant`: for finitely many elements `k` with finite conjugacy classes there are arbitrarily large
finite sets `F` such that `f k ∈ F` for almost all `f ∈ F` and all these `k`.
`card_classes_le`: such a set `F` consists of few classes for a group that contains many of the `k`.
-/

@[expose] public section

set_option autoImplicit false

namespace NaiveEntropy

open scoped Pointwise

variable {Γ : Type*} [Group Γ] [DecidableEq Γ]

/-! ### Words -/

theorem prod_mem_pow {K : Finset Γ} (l : List Γ) (hl : ∀ x ∈ l, x ∈ K) : l.prod ∈ K ^ l.length := by
  induction l with
  | nil =>
    rw [List.prod_nil, List.length_nil, pow_zero]
    exact Finset.one_mem_one
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Finset.mul_mem_mul (List.forall_mem_cons.1 hl).1 (ih (List.forall_mem_cons.1 hl).2)

theorem exists_word {K : Finset Γ} (n : ℕ) :
    ∀ g ∈ K ^ n, ∃ l : List Γ, (∀ x ∈ l, x ∈ K) ∧ l.length = n ∧ l.prod = g := by
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Finset.mem_one] at hg
    exact ⟨[], fun x hx => by simp at hx, rfl, by rw [hg, List.prod_nil]⟩
  | succ n ih =>
    intro g hg
    rw [pow_succ', Finset.mem_mul] at hg
    obtain ⟨a, ha, b, hb, hab⟩ := hg
    obtain ⟨l, hl, hn, hp⟩ := ih b hb
    exact ⟨a :: l, List.forall_mem_cons.2 ⟨ha, hl⟩, by rw [List.length_cons, hn], by rw [List.prod_cons, hp, hab]⟩

/-- All copies of the letter `a` can be moved to the front. -/
theorem pull_out {K : Finset Γ} (hconj : ∀ g : Γ, ∀ x ∈ K, g * x * g⁻¹ ∈ K) (a : Γ) (l : List Γ)
    (hl : ∀ x ∈ l, x ∈ K) : ∃ l' : List Γ, (∀ x ∈ l', x ∈ K) ∧ l'.length + l.count a = l.length ∧
      l.prod = a ^ l.count a * l'.prod := by
  induction l with
  | nil => exact ⟨[], hl, by simp, by simp⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨l', h1, h2, h3⟩ := ih hl
    by_cases hba : b = a
    · have h5 : (b :: l).count a = l.count a + 1 := by simp [hba]
      refine ⟨l', h1, ?_, ?_⟩
      · rw [h5, List.length_cons]
        omega
      · rw [h5, List.prod_cons, h3, hba, pow_succ', mul_assoc]
    · have h5 : (b :: l).count a = l.count a := by simp [hba]
      have h4 := hconj (a ^ l.count a)⁻¹ b hb
      rw [inv_inv] at h4
      refine ⟨((a ^ l.count a)⁻¹ * b * a ^ l.count a) :: l', List.forall_mem_cons.2 ⟨h4, h1⟩, ?_, ?_⟩
      · rw [h5, List.length_cons, List.length_cons]
        omega
      · rw [h5, List.prod_cons, List.prod_cons, h3]
        simp only [mul_assoc, mul_inv_cancel_left]

omit [Group Γ] in
theorem exists_count_ge {K : Finset Γ} (hK : K.Nonempty) (c : ℕ) {l : List Γ} (hl : ∀ x ∈ l, x ∈ K)
    (hn : l.length = K.card * c) : ∃ a ∈ K, c ≤ l.count a := by
  by_contra h
  have h' : ∀ a ∈ K, l.count a < c := fun a ha => not_le.1 fun hle => h ⟨a, ha, hle⟩
  have h1 : l.toFinset ⊆ K := fun x hx => hl x (List.mem_toFinset.1 hx)
  have h2 : ∑ a ∈ l.toFinset, l.count a ≤ ∑ a ∈ K, l.count a := Finset.sum_le_sum_of_subset h1
  have h3 : ∑ a ∈ K, l.count a < ∑ _a ∈ K, c := Finset.sum_lt_sum_of_nonempty hK h'
  rw [List.sum_toFinset_count_eq_length, hn] at h2
  rw [Finset.sum_const, smul_eq_mul] at h3
  exact absurd h3 (not_lt.2 h2)

/-! ### Slow growth -/

theorem card_pow_le_of_conj {K : Finset Γ} (h1 : (1 : Γ) ∈ K) (hconj : ∀ g : Γ, ∀ x ∈ K, g * x * g⁻¹ ∈ K)
    (c : ℕ) : (K ^ (K.card * c)).card ≤ K.card * (K.card * c + 1) * (K ^ (K.card * c - c)).card := by
  obtain ⟨M, hM⟩ : ∃ M, M = K.card * c := ⟨_, rfl⟩
  rw [← hM]
  have h : K ^ M ⊆ ((K ×ˢ Finset.range (M + 1)) ×ˢ (K ^ (M - c))).image fun p => p.1.1 ^ p.1.2 * p.2 := by
    intro g hg
    obtain ⟨l, hl, hn, hp⟩ := exists_word M g hg
    obtain ⟨a, ha, hc⟩ := exists_count_ge ⟨1, h1⟩ c hl (hn.trans hM)
    obtain ⟨l', h2, h3, h4⟩ := pull_out hconj a l hl
    have h5 : l'.length ≤ M - c := by omega
    have h6 : l.count a < M + 1 := by omega
    refine Finset.mem_image.2 ⟨((a, l.count a), l'.prod), Finset.mk_mem_product
      (Finset.mk_mem_product ha (Finset.mem_range.2 h6)) ?_, h4.symm.trans hp⟩
    exact Finset.pow_subset_pow_right h1 h5 (prod_mem_pow l' h2)
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product (K ×ˢ Finset.range (M + 1)) (K ^ (M - c)), Finset.card_product K (Finset.range (M + 1)),
    Finset.card_range]

/-- The sizes of the powers of `K` do not grow by the factor `1 + θ` in every step. -/
theorem exists_slow {K : Finset Γ} (h1 : (1 : Γ) ∈ K) (hconj : ∀ g : Γ, ∀ x ∈ K, g * x * g⁻¹ ∈ K)
    (hK : 2 ≤ K.card) {θ : ℝ} (hθ : 0 < θ) :
    ∃ n : ℕ, 1 ≤ n ∧ ((K ^ (n + 1)).card : ℝ) ≤ (1 + θ) * ((K ^ n).card : ℝ) := by
  by_contra h
  have hθ1 : (0 : ℝ) ≤ 1 + θ := by linarith
  have h2 : ∀ n : ℕ, 1 ≤ n → (1 + θ) * ((K ^ n).card : ℝ) ≤ ((K ^ (n + 1)).card : ℝ) := fun n hn =>
    (not_le.1 fun h3 => h ⟨n, hn, h3⟩).le
  have h3 : ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, (1 + θ) ^ j * ((K ^ n).card : ℝ) ≤ ((K ^ (n + j)).card : ℝ) := by
    intro n hn j
    induction j with
    | zero => exact le_of_eq (by rw [pow_zero (1 + θ), one_mul, add_zero])
    | succ j ih =>
      have h4 := h2 (n + j) (by omega)
      have h5 := mul_le_mul_of_nonneg_left ih hθ1
      have h6 : (1 + θ) ^ (j + 1) * ((K ^ n).card : ℝ) = (1 + θ) * ((1 + θ) ^ j * ((K ^ n).card : ℝ)) := by ring
      rw [h6]
      exact h5.trans h4
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = K.card := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd : (0 : ℝ) < (m : ℝ) * (m + 1) := mul_pos hm0 (by linarith)
  have hD : (0 : ℝ) < 1 / ((m : ℝ) * (m + 1)) := one_div_pos.2 hd
  have h4 := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 1 + θ by linarith)
  obtain ⟨c, hc1, hc2⟩ := (((tendsto_order.1 h4).2 _ hD).and (Filter.eventually_ge_atTop 1)).exists
  have hc3 : (c : ℝ) ^ 1 / (1 + θ) ^ c < 1 / ((m : ℝ) * (m + 1)) := hc1
  have hb : (0 : ℝ) < (1 + θ) ^ c := pow_pos (by linarith) c
  rw [div_lt_div_iff₀ hb hd, pow_one, one_mul] at hc3
  have hc4 : (1 : ℝ) ≤ c := by exact_mod_cast hc2
  have h2c : 2 * c ≤ m * c := Nat.mul_le_mul_right c hm2
  have h5 := h3 (m * c - c) (by omega) c
  have h6 : m * c - c + c = m * c := by omega
  rw [h6] at h5
  have h7 := card_pow_le_of_conj h1 hconj c
  rw [← hm] at h7
  have h8 : ((K ^ (m * c)).card : ℝ) ≤ (m : ℝ) * (m * c + 1) * ((K ^ (m * c - c)).card : ℝ) := by
    exact_mod_cast h7
  have h9 : (0 : ℝ) < ((K ^ (m * c - c)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (Finset.Nonempty.pow ⟨1, h1⟩)
  have h10 : (1 + θ) ^ c ≤ (m : ℝ) * (m * c + 1) := le_of_mul_le_mul_right (h5.trans h8) h9
  have h11 : (m : ℝ) * (m * c + 1) ≤ c * (m * (m + 1)) := by
    have h12 : (0 : ℝ) ≤ m * (c - 1) := mul_nonneg hm0.le (sub_nonneg.2 hc4)
    have h13 : (c : ℝ) * (m * (m + 1)) - m * (m * c + 1) = m * (c - 1) := by ring
    linarith
  linarith

/-- The elements `f` of `F` with `f k ∉ F` for some `k ∈ K₀`. -/
def bad (F K₀ : Finset Γ) : Finset Γ := F.filter fun f => ∃ k ∈ K₀, f * k ∉ F

theorem card_bad_le {K K₀ : Finset Γ} (h1 : (1 : Γ) ∈ K) (h₀ : K₀ ⊆ K) {θ : ℝ} {n : ℕ}
    (hn : ((K ^ (n + 1)).card : ℝ) ≤ (1 + θ) * ((K ^ n).card : ℝ)) :
    ((bad (K ^ n) K₀).card : ℝ) ≤ (K₀.card : ℝ) * (θ * ((K ^ n).card : ℝ)) := by
  have hsub : K ^ n ⊆ K ^ (n + 1) := Finset.pow_subset_pow_right h1 (Nat.le_succ n)
  have hk : ∀ k ∈ K₀, (((K ^ n).filter fun f => f * k ∉ K ^ n).card : ℝ) ≤ θ * ((K ^ n).card : ℝ) := by
    intro k hk
    have h5 : ((K ^ n).filter fun f => f * k ∉ K ^ n).image (fun f => f * k) ⊆ K ^ (n + 1) \ K ^ n := by
      intro g hg
      obtain ⟨f, hf, hfg⟩ : ∃ f ∈ (K ^ n).filter (fun f => f * k ∉ K ^ n), f * k = g := Finset.mem_image.1 hg
      obtain ⟨hf1, hf2⟩ := Finset.mem_filter.1 hf
      rw [← hfg]
      refine Finset.mem_sdiff.2 ⟨?_, hf2⟩
      rw [pow_succ]
      exact Finset.mul_mem_mul hf1 (h₀ hk)
    have h6 := Finset.card_le_card h5
    rw [Finset.card_image_of_injective _ (mul_left_injective k)] at h6
    have h7 := Finset.card_sdiff_add_card_eq_card hsub
    have h8 : (((K ^ n).filter fun f => f * k ∉ K ^ n).card : ℝ) + ((K ^ n).card : ℝ)
        ≤ ((K ^ (n + 1)).card : ℝ) := by
      exact_mod_cast (by omega :
        ((K ^ n).filter fun f => f * k ∉ K ^ n).card + (K ^ n).card ≤ (K ^ (n + 1)).card)
    linarith
  have h2 : bad (K ^ n) K₀ ⊆ K₀.biUnion fun k => (K ^ n).filter fun f => f * k ∉ K ^ n := by
    intro f hf
    obtain ⟨hf1, k, hk1, hk2⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_biUnion.2 ⟨k, hk1, Finset.mem_filter.2 ⟨hf1, hk2⟩⟩
  have h3 : ((bad (K ^ n) K₀).card : ℝ) ≤ ∑ k ∈ K₀, (((K ^ n).filter fun f => f * k ∉ K ^ n).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h2).trans Finset.card_biUnion_le
  have h4 := Finset.sum_le_sum hk
  rw [Finset.sum_const, nsmul_eq_mul] at h4
  exact h3.trans h4

omit [DecidableEq Γ] in
/-- Finitely many elements with finite conjugacy classes lie in a finite set `K` as above. -/
theorem exists_conj_closed (S : Finset Γ) (hS : ∀ k ∈ S, (conjugatesOf k).Finite) :
    ∃ K : Finset Γ, S ⊆ K ∧ ∀ g : Γ, ∀ x ∈ K, g * x * g⁻¹ ∈ K := by
  have hfin : (⋃ k ∈ (S : Set Γ), conjugatesOf k).Finite := S.finite_toSet.biUnion fun k hk => hS k hk
  have hmem : ∀ x, x ∈ hfin.toFinset ↔ ∃ k ∈ S, IsConj k x := fun x => by
    rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h⟩⟩
  refine ⟨hfin.toFinset, fun x hx => (hmem x).2 ⟨x, hx, IsConj.refl x⟩, fun g x hx => ?_⟩
  obtain ⟨k, hk, h⟩ := (hmem x).1 hx
  exact (hmem _).2 ⟨k, hk, h.trans (isConj_iff.2 ⟨g, rfl⟩)⟩

/-- Large finite sets that are almost invariant under finitely many elements with finite conjugacy classes. -/
theorem exists_almost_invariant {K₀ : Finset Γ} (h₀ : ∀ k ∈ K₀, (conjugatesOf k).Finite)
    (hinf : {g : Γ | (conjugatesOf g).Finite}.Infinite) (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset Γ, C ≤ F.card ∧ F.Nonempty ∧ ((bad F K₀).card : ℝ) ≤ δ * (F.card : ℝ) := by
  obtain ⟨t, ht, htc⟩ := hinf.exists_subset_card_eq (C + 2)
  have hone : (conjugatesOf (1 : Γ)).Finite := (Set.finite_singleton (1 : Γ)).subset fun x hx => by
    obtain ⟨c, hc⟩ := isConj_iff.1 (show IsConj 1 x from hx)
    rw [mul_one, mul_inv_cancel] at hc
    exact hc.symm
  obtain ⟨K, hSK, hconj⟩ := exists_conj_closed (insert 1 (K₀ ∪ t)) fun k hk => by
    rcases Finset.mem_insert.1 hk with h | h
    · rw [h]
      exact hone
    · rcases Finset.mem_union.1 h with h | h
      · exact h₀ k h
      · exact ht h
  have h1 : (1 : Γ) ∈ K := hSK (Finset.mem_insert_self _ _)
  have hK₀ : K₀ ⊆ K := fun k hk => hSK (Finset.mem_insert_of_mem (Finset.mem_union_left _ hk))
  have htK : t ⊆ K := fun k hk => hSK (Finset.mem_insert_of_mem (Finset.mem_union_right _ hk))
  have hcard : C + 2 ≤ K.card := by
    have h := Finset.card_le_card htK
    omega
  have hθ : 0 < δ / ((K₀.card : ℝ) + 1) := by positivity
  obtain ⟨n, hn1, hn⟩ := exists_slow h1 hconj (by omega) hθ
  have h2 : K.card ≤ (K ^ n).card := Finset.card_le_card (Finset.subset_pow h1 (by omega))
  refine ⟨K ^ n, by omega, ⟨1, Finset.one_mem_pow h1⟩, (card_bad_le h1 hK₀ hn).trans ?_⟩
  have h3 : (K₀.card : ℝ) * (δ / ((K₀.card : ℝ) + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)

/-! ### Counting classes -/

/-- If `q (f k) = q f` for the elements `k` of `D ⊆ K₀`, then on `F` the map `q` takes at most
`|F| / |D| + |bad F K₀|` values. -/
theorem card_classes_le {F K₀ D : Finset Γ} (hD : D ⊆ K₀) {κ : Type*} [DecidableEq κ] (q : Γ → κ)
    (hq : ∀ f, ∀ k ∈ D, q (f * k) = q f) :
    D.card * (F.image q).card ≤ F.card + D.card * (bad F K₀).card := by
  have h1 : F.image q ⊆ (F \ bad F K₀).image q ∪ (bad F K₀).image q := by
    intro c hc
    obtain ⟨f, hf, hfc⟩ := Finset.mem_image.1 hc
    by_cases h : f ∈ bad F K₀
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨f, h, hfc⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨f, Finset.mem_sdiff.2 ⟨hf, h⟩, hfc⟩)
  have h2 : D.card * ((F \ bad F K₀).image q).card
      ≤ (F.filter fun f => q f ∈ (F \ bad F K₀).image q).card := by
    refine Finset.mul_card_image_le_card_of_maps_to (f := q) (fun f hf => (Finset.mem_filter.1 hf).2) D.card
      fun b hb => ?_
    obtain ⟨f, hf, hfb⟩ := Finset.mem_image.1 hb
    obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.1 hf
    rw [← Finset.card_image_of_injective D (mul_right_injective f)]
    refine Finset.card_le_card fun g hg => ?_
    obtain ⟨k, hk, h3⟩ : ∃ k ∈ D, f * k = g := Finset.mem_image.1 hg
    have h4 : q g = b := by rw [← h3, hq f k hk, hfb]
    have h5 : g ∈ F := by
      by_contra h
      exact hf2 (Finset.mem_filter.2 ⟨hf1, k, hD hk, by rwa [h3]⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h5, by rwa [h4]⟩, h4⟩
  have h3 : (F.filter fun f => q f ∈ (F \ bad F K₀).image q).card ≤ F.card := Finset.card_filter_le _ _
  have h4 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h5 : ((bad F K₀).image q).card ≤ (bad F K₀).card := Finset.card_image_le
  calc D.card * (F.image q).card
      ≤ D.card * (((F \ bad F K₀).image q).card + (bad F K₀).card) :=
        Nat.mul_le_mul_left _ (h4.trans (Nat.add_le_add_left h5 _))
    _ = D.card * ((F \ bad F K₀).image q).card + D.card * (bad F K₀).card := Nat.mul_add _ _ _
    _ ≤ F.card + D.card * (bad F K₀).card := Nat.add_le_add_right (h2.trans h3) _

end NaiveEntropy
