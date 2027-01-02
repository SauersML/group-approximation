/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Scale.Theta

/-!
# The critical point lies strictly between 0 and 1

The lower bound is the usual count of self-avoiding paths.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Topology
open OAI OAI.CriticalZ3

namespace PercolationDecay

/-- One step in one of the six directions. -/
def move (a : Vertex) (d : Fin 3 × Bool) : Vertex :=
  if d.2 then step a d.1 else fun j => a j - if d.1 = j then 1 else 0

/-- The bond used by that step. -/
def moveBond (a : Vertex) (d : Fin 3 × Bool) : Bond :=
  (if d.2 then a else move a d, d.1)

theorem moveBond_ends (a : Vertex) (d : Fin 3 × Bool) :
    ((moveBond a d).1 = a ∧ step (moveBond a d).1 (moveBond a d).2 = move a d) ∨
    ((moveBond a d).1 = move a d ∧ step (moveBond a d).1 (moveBond a d).2 = a) := by
  obtain ⟨i, s⟩ := d
  cases s
  · refine Or.inr ⟨rfl, funext fun j => ?_⟩
    simp [moveBond, move, step]
  · exact Or.inl ⟨rfl, rfl⟩

theorem exists_move {ω : BondConfig} {a b : Vertex} (h : BondOpen ω a b) :
    ∃ d, b = move a d ∧ ω (moveBond a d) = true := by
  rcases h with ⟨i, e, o⟩ | ⟨i, e, o⟩
  · exact ⟨(i, true), e, o⟩
  · have back : b = move a (i, false) := by
      funext j
      rw [e]
      simp [move, step]
    refine ⟨(i, false), back, ?_⟩
    have : moveBond a (i, false) = (b, i) := by
      unfold moveBond
      rw [← back]
      rfl
    rw [this]
    exact o

/-- The first `n` steps of a sequence of `n` directions. -/
def walkVertex {n : ℕ} (s : Fin n → Fin 3 × Bool) : ℕ → Vertex
  | 0 => 0
  | k + 1 => if h : k < n then move (walkVertex s k) (s ⟨k, h⟩) else walkVertex s k

def walkBonds {n : ℕ} (s : Fin n → Fin 3 × Bool) : Finset Bond :=
  univ.image fun k : Fin n => moveBond (walkVertex s k) (s k)

theorem arm_subset_walks (n : ℕ) :
    arm 0 n ⊆ ⋃ s ∈ univ.filter (fun s : Fin n → Fin 3 × Bool => (walkBonds s).card = n),
      InfiniteConditioning.allValue (walkBonds s) true := by
  intro ω hω
  obtain ⟨y, hy, c⟩ := mem_reach.1 hω
  set G : SimpleGraph Vertex := SimpleGraph.fromRel (BondOpen ω) with hG
  have adj : ∀ a b, G.Adj a b → BondOpen ω a b := by
    intro a b h
    rw [hG, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h
    · rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
  have reach : G.Reachable 0 y := by
    have conn := connected_of_within c
    clear hy c
    induction conn with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b _ s ih =>
      by_cases e : a = b
      · exact e ▸ ih
      · refine ih.trans (SimpleGraph.Adj.reachable ?_)
        rw [hG, SimpleGraph.fromRel_adj]
        exact ⟨e, Or.inl s⟩
  obtain ⟨w, path⟩ := reach.exists_isPath
  have step_adj : ∀ k < w.length, BondOpen ω (w.getVert k) (w.getVert (k + 1)) :=
    fun k hk => adj _ _ (w.adj_getVert_succ hk)
  have far : ∀ k ≤ w.length, dist 0 (w.getVert k) ≤ k := by
    intro k hk
    induction k with
    | zero => rw [w.getVert_zero, dist_self]
    | succ k ih =>
      have near : NearestNeighbor (w.getVert k) (w.getVert (k + 1)) := by
        rcases step_adj k (by omega) with ⟨i, e, _⟩ | ⟨i, e, _⟩
        exacts [⟨i, Or.inl e⟩, ⟨i, Or.inr e⟩]
      have := dist_triangle 0 (w.getVert k) (w.getVert (k + 1))
      have := dist_neighbor near
      have := ih (by omega)
      omega
  have long : n ≤ w.length := by
    have := far w.length le_rfl
    rw [w.getVert_length, mem_cubeBoundary_iff.1 hy] at this
    exact this
  have moves : ∀ k : Fin n, ∃ d, w.getVert (k.val + 1) = move (w.getVert k.val) d
      ∧ ω (moveBond (w.getVert k.val) d) = true := by
    intro k
    have := k.isLt
    exact exists_move (step_adj k.val (by omega))
  choose s next op using moves
  have vert : ∀ k ≤ n, walkVertex s k = w.getVert k := by
    intro k hk
    induction k with
    | zero => rw [walkVertex, w.getVert_zero]
    | succ k ih =>
      have kn : k < n := by omega
      rw [walkVertex, dif_pos kn, ih (by omega)]
      exact (next ⟨k, kn⟩).symm
  have inj : Function.Injective fun k : Fin n => moveBond (walkVertex s k) (s k) := by
    intro k l h
    have kl := k.isLt
    have ll := l.isLt
    simp only [vert k.val (by omega), vert l.val (by omega)] at h
    have same : ∀ i j, i ≤ n → j ≤ n → w.getVert i = w.getVert j → i = j :=
      fun i j hi hj e => path.getVert_injOn
        (show i ≤ w.length by omega) (show j ≤ w.length by omega) e
    have ek := moveBond_ends (w.getVert k.val) (s k)
    have el := moveBond_ends (w.getVert l.val) (s l)
    rw [← next k] at ek
    rw [← next l, ← h] at el
    refine Fin.ext ?_
    rcases ek with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases el with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact same _ _ (by omega) (by omega) (a1.symm.trans b1)
    · have x := same _ _ (by omega) (by omega) (a1.symm.trans b1)
      have y := same _ _ (by omega) (by omega) (a2.symm.trans b2)
      omega
    · have x := same _ _ (by omega) (by omega) (a1.symm.trans b1)
      have y := same _ _ (by omega) (by omega) (a2.symm.trans b2)
      omega
    · have := same _ _ (by omega) (by omega) (a1.symm.trans b1)
      omega
  have card : (walkBonds s).card = n := by
    rw [walkBonds, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  refine Set.mem_iUnion₂.2 ⟨s, mem_filter.2 ⟨mem_univ _, card⟩, ?_⟩
  intro e he
  obtain ⟨k, _, rfl⟩ := mem_image.1 he
  have := k.isLt
  rw [vert k.val (by omega)]
  exact op k

theorem arm_prob_le_count (q : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    arm_prob q n ≤ (6 * (q : ℝ)) ^ n := by
  refine (measureReal_mono (arm_subset_walks n) (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have each : ∀ s ∈ univ.filter (fun s : Fin n → Fin 3 × Bool => (walkBonds s).card = n),
      (ProductCylinder.law fun _ : Bond => q).real
        (InfiniteConditioning.allValue (walkBonds s) true) = (q : ℝ) ^ n := by
    intro s hs
    have := InfiniteConditioning.allValue_probability_constant (fun _ : Bond => q)
      (walkBonds s) q (fun _ _ => rfl) true
    simp only [InfiniteConditioning.bitProbability, if_true, (mem_filter.1 hs).2] at this
    exact this
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg q.2.1 _)
  have : (univ.filter fun s : Fin n → Fin 3 × Bool => (walkBonds s).card = n).card
      ≤ 6 ^ n := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fin]
  exact_mod_cast this

theorem bondCritical_pos : 0 < bondCritical := by
  refine lt_of_lt_of_le (show (0 : ℝ) < 1 / 12 by norm_num) ?_
  refine le_csInf bond_supercritical_nonempty fun p hp => ?_
  by_contra small
  rw [not_le] at small
  have pv : (parameter p : ℝ) = p := parameter_coe hp.1
  have zero : (bondLaw p).real (bondInfiniteAt 0) ≤ 0 := by
    have lim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine ge_of_tendsto' lim fun n => ?_
    refine (measureReal_mono (infinite_subset_arm n)).trans ?_
    refine (arm_prob_le_count (parameter p) n).trans ?_
    rw [pv]
    exact pow_le_pow_left₀ (by have := hp.1.1; positivity) (by linarith) n
  have pos : 0 < (bondLaw p).real (bondInfiniteAt 0) :=
    ENNReal.toReal_pos hp.2.ne' (measure_ne_top _ _)
  exact absurd zero (not_le.2 pos)

end PercolationDecay
