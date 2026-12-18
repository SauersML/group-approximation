/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.LiteralMoves
public import SlowWalksOnTriangulations.CladoMove

/-!
# The probabilities of the cut-and-glue step

The chain is due to David Aldous, "Mixing Times for the Branch-Rotation Chain on Cladograms (or the
Triangulation Walk)", 2003.

Every exchange of one cluster is made by exactly three moves (`card_moves`), and there are always
`2 n - 2` edges to cut (`card_cuts`). So for `n ≥ 2` each exchange has the probability
`3 / (8 (n - 1))` (`cutAndGlue_of_exchange`), and `cutAndGlue n` is a matrix of probabilities
(`cutAndGlue_nonneg`, `cutAndGlue_row_sum`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset

variable {α : Type*} [DecidableEq α]

variable {S : Finset α} {T : Finset (Finset α)} {A B C D a b c s x : Finset α}

theorem Switch.fork {T' : Finset (Finset α)} (h : Switch T T' a b c) : Fork T a b c :=
  ⟨⟨h.ha, h.hb, h.dab, h.hD⟩, ⟨h.hD, h.hc, disjoint_union_left.2 ⟨h.dac, h.dbc⟩, h.hP⟩⟩

theorem Switch.eq_turn {T' : Finset (Finset α)} (h : Switch T T' a b c) :
    T' = turn T a b c := by
  ext C
  rw [mem_turn]
  constructor
  · intro hC
    by_cases e : C = a ∪ c
    · exact Or.inl e
    · have e' : C ≠ a ∪ b := by
        intro e'
        rw [e'] at hC
        exact h.hD' hC
      exact Or.inr ⟨e', (h.same C e' e).2 hC⟩
  · rintro (e | ⟨e, hC⟩)
    · rw [e]
      exact h.hN
    · refine (h.same C e fun e' => ?_).1 hC
      rw [e'] at hC
      exact h.hN' hC

theorem Fork.exch_turn (f : Fork T a b c) (h : IsCladogram S T) : Exch T (turn T a b c) := by
  have hN := f.new_notMem h
  have hne : a ∪ b ≠ a ∪ c := by
    intro e
    rw [← e] at hN
    exact hN f.hD
  have e1 : T \ turn T a b c = {a ∪ b} := by
    ext C
    rw [mem_sdiff, mem_turn, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 (Or.inr ⟨h3, h1⟩)
    · intro e
      rw [e]
      exact ⟨f.hD, fun h1 => h1.elim hne fun h2 => h2.1 rfl⟩
  have e2 : turn T a b c \ T = {a ∪ c} := by
    ext C
    rw [mem_sdiff, mem_turn, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact h1.resolve_right fun h3 => h2 h3.2
    · intro e
      rw [e]
      exact ⟨Or.inl rfl, hN⟩
  exact ⟨by rw [e1, card_singleton], by rw [e2, card_singleton]⟩

/-- The glued tree is a cladogram, and it differs from the old one by an exchange. -/
theorem glue_facts (h : IsCladogram S T) (hx : x ∈ places T D) :
    IsCladogram S (glue T D x) ∧ Exch T (glue T D x) := by
  obtain ⟨a, b, c, f, e, -⟩ := exists_fork_glue h hx
  rw [e]
  exact ⟨f.isCladogram_turn h, f.exch_turn h⟩

/-! ### The count -/

/-- All moves: the edge of `p.1` is cut, and `p.1` is glued to the edge of `p.2`. -/
noncomputable def moves (S : Finset α) (T : Finset (Finset α)) :
    Finset ((_ : Finset α) × Finset α) :=
  (T.erase S).sigma fun D => places T D

theorem mem_moves {p : (_ : Finset α) × Finset α} :
    p ∈ moves S T ↔ (p.1 ≠ S ∧ p.1 ∈ T) ∧ p.2 ∈ places T p.1 := by
  rw [moves, mem_sigma, mem_erase]

/-- **Three ways:** each exchange is made by exactly three moves. -/
theorem card_moves {T' : Finset (Finset α)} (h : IsCladogram S T) (h' : IsCladogram S T')
    (hE : Exch T T') : ((moves S T).filter fun p => glue T p.1 p.2 = T').card = 3 := by
  obtain ⟨a, b, c, q⟩ := exists_switch h h' hE
  have f := q.fork
  have eT := q.eq_turn
  have hca : c ≠ a := fun e => not_sub' q.nc q.dac.symm e.subset
  have hcb : c ≠ b := fun e => not_sub' q.nc q.dbc.symm e.subset
  have hab : a ≠ b := fun e => not_sub' q.na q.dab e.subset
  refine card_eq_three.2 ⟨⟨c, a⟩, ⟨a, c⟩, ⟨b, a ∪ c⟩, fun e => hca (congrArg Sigma.fst e),
    fun e => hcb (congrArg Sigma.fst e), fun e => hab (congrArg Sigma.fst e), ?_⟩
  ext p
  rw [mem_filter, mem_moves, mem_insert, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨-, hp⟩, hg⟩
    obtain ⟨a', b', c', f', hg', hk⟩ := exists_fork_glue h hp
    rw [hg', eT] at hg
    obtain ⟨u1, u2, u3⟩ := f'.unique f h hg
    rw [u1, u2, u3] at hk
    rcases hk with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl (Sigma.ext e1 (heq_of_eq e2))
    · exact Or.inr (Or.inl (Sigma.ext e1 (heq_of_eq e2)))
    · exact Or.inr (Or.inr (Sigma.ext e1 (heq_of_eq e2)))
  · rintro (e | e | e)
    · rw [e]
      exact ⟨⟨⟨f.upper.symm.ne_top h, f.hc⟩, f.mem_places_c h⟩, (f.glue_c h).trans eT.symm⟩
    · rw [e]
      exact ⟨⟨⟨f.lower.ne_top h, f.ha⟩, f.mem_places_a h⟩, (f.glue_a h).trans eT.symm⟩
    · rw [e]
      exact ⟨⟨⟨f.lower.symm.ne_top h, f.hb⟩, f.mem_places_b h⟩, (f.glue_b h).trans eT.symm⟩

/-! ### The matrix -/

section Matrix

variable {n : ℕ}

/-- The number of edges that can be cut is `2 n - 2`. -/
theorem card_cuts (hn : 2 ≤ n) (T : Cladogram n) : (T.1.erase univ).card = 2 * n - 2 := by
  have h1 : (univ : Finset (Fin n)).card = n - 1 + 1 := by
    rw [card_univ, Fintype.card_fin]
    omega
  have h2 : (univ : Finset (Fin n)) ∈ T.1 := T.2.self_mem ⟨⟨0, by omega⟩, mem_univ _⟩
  have h3 : T.1.card = 2 * (n - 1) + 1 := IsCladogram.card_eq (n - 1) h1 T.2
  rw [card_erase_of_mem h2, h3]
  omega

/-- No probability is negative. -/
theorem cutAndGlue_nonneg (hn : 2 ≤ n) (T T' : Cladogram n) : 0 ≤ cutAndGlue n T T' := by
  have h0 : (0 : ℝ) ≤ 1 / (2 * (n : ℝ) - 2) := by
    have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_nonneg.2 (by linarith)
  have h2 : ∀ p : Prop, ∀ _ : Decidable p, (0 : ℝ) ≤ if p then 1 else 0 := by
    intro p _
    by_cases hp : p
    · exact zero_le_one.trans_eq (if_pos hp).symm
    · exact (if_neg hp).ge
  unfold cutAndGlue
  refine sum_nonneg fun D _ => mul_nonneg h0 (add_nonneg (sum_nonneg fun x _ => ?_) ?_)
  · exact mul_nonneg (by norm_num) (h2 _ _)
  · have h3 : ((places T.1 D).card : ℝ) ≤ 4 := by exact_mod_cast card_places_le T.2 D
    exact mul_nonneg (by linarith) (h2 _ _)

/-- Outside the diagonal the moves are counted. -/
theorem cutAndGlue_of_ne {T T' : Cladogram n} (hne : T ≠ T') :
    cutAndGlue n T T' = 1 / (2 * (n : ℝ) - 2) * (1 / 4) *
      (((moves univ T.1).filter fun p => glue T.1 p.1 p.2 = T'.1).card : ℝ) := by
  have e0 : cutAndGlue n T T' = ∑ D ∈ T.1.erase univ, 1 / (2 * (n : ℝ) - 2) *
      ((∑ x ∈ places T.1 D, (1 / 4 : ℝ) * (if glue T.1 D x = T'.1 then 1 else 0)) +
        (1 - ((places T.1 D).card : ℝ) / 4) * (if T = T' then 1 else 0)) := rfl
  have e1 : ∑ D ∈ T.1.erase univ, ∑ x ∈ places T.1 D,
      (if glue T.1 D x = T'.1 then (1 : ℝ) else 0) =
        (((moves univ T.1).filter fun p => glue T.1 p.1 p.2 = T'.1).card : ℝ) :=
    (sum_sigma (T.1.erase univ) (fun D => places T.1 D)
      fun p => if glue T.1 p.1 p.2 = T'.1 then (1 : ℝ) else 0).symm.trans (sum_boole _ _)
  rw [e0, ← e1, mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [if_neg hne, mul_zero, add_zero, ← mul_sum, mul_assoc]

/-- An exchange has the probability `3 / (8 (n - 1))`. -/
theorem cutAndGlue_of_exchange {T T' : Cladogram n} (hne : T ≠ T') (hE : IsExchange T T') :
    cutAndGlue n T T' = 3 / (8 * ((n : ℝ) - 1)) := by
  have e1 : ∀ m : ℝ, 1 / (2 * m) * (1 / 4) * 3 = 3 / (8 * m) := fun m => by ring
  rw [cutAndGlue_of_ne hne, card_moves T.2 T'.2 hE, Nat.cast_ofNat,
    show 2 * (n : ℝ) - 2 = 2 * ((n : ℝ) - 1) by ring]
  exact e1 _

/-- Nothing else can happen in one step. -/
theorem cutAndGlue_of_not {T T' : Cladogram n} (hne : T ≠ T') (hE : ¬IsExchange T T') :
    cutAndGlue n T T' = 0 := by
  have e1 : ((moves univ T.1).filter fun p => glue T.1 p.1 p.2 = T'.1) = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => hE ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    have h3 := (glue_facts T.2 (mem_moves.1 h1).2).2
    rw [h2] at h3
    exact h3
  rw [cutAndGlue_of_ne hne, e1, card_empty, Nat.cast_zero, mul_zero]

/-- The probabilities of one step add up to `1`. -/
theorem cutAndGlue_row_sum (hn : 2 ≤ n) (T : Cladogram n) : ∑ T', cutAndGlue n T T' = 1 := by
  have e0 : ∑ T', cutAndGlue n T T' = ∑ T' : Cladogram n, ∑ D ∈ T.1.erase univ,
      1 / (2 * (n : ℝ) - 2) *
        ((∑ x ∈ places T.1 D, (1 / 4 : ℝ) * (if glue T.1 D x = T'.1 then 1 else 0)) +
          (1 - ((places T.1 D).card : ℝ) / 4) * (if T = T' then 1 else 0)) := rfl
  have e1 : ∀ D ∈ T.1.erase univ, ∑ T' : Cladogram n, 1 / (2 * (n : ℝ) - 2) *
        ((∑ x ∈ places T.1 D, (1 / 4 : ℝ) * (if glue T.1 D x = T'.1 then 1 else 0)) +
          (1 - ((places T.1 D).card : ℝ) / 4) * (if T = T' then 1 else 0)) =
      1 / (2 * (n : ℝ) - 2) := by
    intro D _
    have e2 : ∀ x ∈ places T.1 D, ∑ T' : Cladogram n,
        (1 / 4 : ℝ) * (if glue T.1 D x = T'.1 then 1 else 0) = 1 / 4 := by
      intro x hx
      have hc := (glue_facts T.2 hx).1
      refine (sum_eq_single (⟨glue T.1 D x, hc⟩ : Cladogram n) (fun T' _ hne => ?_)
        fun h => absurd (mem_univ _) h).trans ?_
      · have h1 : ¬glue T.1 D x = T'.1 := fun e => hne (Subtype.ext e.symm)
        rw [if_neg h1, mul_zero]
      · exact (congrArg (fun y : ℝ => 1 / 4 * y) (if_pos rfl)).trans (mul_one _)
    have e3 : ∑ T' : Cladogram n, ∑ x ∈ places T.1 D,
        (1 / 4 : ℝ) * (if glue T.1 D x = T'.1 then 1 else 0) =
          ((places T.1 D).card : ℝ) * (1 / 4) := by
      rw [sum_comm, sum_congr rfl e2, sum_const, nsmul_eq_mul]
    have e4 : ∑ T' : Cladogram n,
        (1 - ((places T.1 D).card : ℝ) / 4) * (if T = T' then 1 else 0) =
          1 - ((places T.1 D).card : ℝ) / 4 := by
      refine (sum_eq_single T (fun T' _ hne => ?_) fun h => absurd (mem_univ _) h).trans ?_
      · rw [if_neg (Ne.symm hne), mul_zero]
      · rw [if_pos rfl, mul_one]
    rw [← mul_sum, sum_add_distrib, e3, e4]
    ring
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 ≤ 2 * n := by omega
  have h3 : 2 * (n : ℝ) - 2 ≠ 0 := by
    intro h
    linarith
  rw [e0, sum_comm, sum_congr rfl e1, sum_const, nsmul_eq_mul, card_cuts hn, Nat.cast_sub h2,
    Nat.cast_mul, Nat.cast_ofNat]
  exact mul_one_div_cancel h3

end Matrix

end SlowWalksOnTriangulations
