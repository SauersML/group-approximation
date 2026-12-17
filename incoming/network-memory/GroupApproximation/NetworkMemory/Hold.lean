import GroupApproximation.NetworkMemory.Average
import GroupApproximation.NetworkMemory.Cut
import GroupApproximation.NetworkMemory.Erase

/-!
# A network that cannot be cut into small pieces holds a bit for ever

`holdsBit_of_not_cuttable`: take the large piece `U` that cannot be split.  A cell of `U` looks at all
cells that a walk of `K` steps inside `U` reaches, weighted as in a lazy random walk, and takes the state
of the majority.  Let `S` be the set of wrong cells in `U`.  As long as `S` has at most `η |V| / 64`
cells, the rule halves this bound (`card_heavy_le`), and the adversary can add the other half.
-/

namespace GroupApproximation.NetworkMemory

open Finset

variable {V : Type*} [Fintype V]

/-- If the weights live on the edges of `G`, then `k` averages at `v` depend only on the values in the
ball of radius `k` around `v`. -/
theorem iterate_congr_ball {G : SimpleGraph V} {a : V → V → ℝ} (D : ℝ)
    (ha : ∀ v w, a v w ≠ 0 → G.Adj v w) {g g' : V → ℝ} (k : ℕ) :
    ∀ v, (∀ w ∈ ball G k v, g w = g' w) → (avg a D)^[k] g v = (avg a D)^[k] g' v := by
  induction k with
  | zero => exact fun v h => h v (mem_ball_self 0 v)
  | succ k ih =>
    intro v h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine avg_congr D (ih v fun w hw => h w (ball_mono (Nat.le_succ k) v hw)) fun w hw => ?_
    exact ih w fun u hu => h u (ball_subset_of_adj (ha v w hw) hu)

/-- **Held for ever.**  Let all degrees be at most `D`, and suppose that `G` cannot be cut into pieces of
at most `η |V|` vertices by removing at most `δ |V|` vertices.  Then for each `K > 2²⁴ D² / (δ² η)` a rule
of radius `K` holds one bit for ever, against an adversary who rewrites `η |V| / 128` cells in each
step. -/
theorem holdsBit_of_not_cuttable (G : SimpleGraph V) {D K : ℕ} {η δ : ℝ} (hD0 : 0 < D) (hη : 0 < η)
    (hδ : 0 < δ) (hD : ∀ v, (G.neighborSet v).ncard ≤ D) (hG : ¬ Cuttable G η δ)
    (hK : 2 ^ 24 * (D : ℝ) ^ 2 / (δ ^ 2 * η) < K) : HoldsBit G K (η / 128) := by
  classical
  obtain ⟨U, hU, hsplit⟩ := exists_large_piece (β := (1 / 8 : ℝ) ^ 2 * η / 16) hδ (by positivity)
    (by linarith) hG
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hηn : 0 ≤ η * Fintype.card V := mul_nonneg hη.le hn
  -- weight one on the edges inside `U`
  let a : V → V → ℝ := fun v w => if G.Adj v w ∧ v ∈ U ∧ w ∈ U then 1 else 0
  have hadj : ∀ v w, a v w ≠ 0 → G.Adj v w ∧ v ∈ U ∧ w ∈ U := fun v w h => by
    by_contra hno
    exact h (if_neg hno)
  have ha : IsWeight a D := by
    refine ⟨fun v w => ?_, fun v w => ?_, fun v => ?_, by exact_mod_cast hD0⟩
    · change (0 : ℝ) ≤ if G.Adj v w ∧ v ∈ U ∧ w ∈ U then 1 else 0
      split_ifs <;> norm_num
    · have hiff : (G.Adj v w ∧ v ∈ U ∧ w ∈ U) ↔ (G.Adj w v ∧ w ∈ U ∧ v ∈ U) :=
        ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      change (if G.Adj v w ∧ v ∈ U ∧ w ∈ U then (1 : ℝ) else 0) =
        if G.Adj w v ∧ w ∈ U ∧ v ∈ U then 1 else 0
      by_cases h : G.Adj v w ∧ v ∈ U ∧ w ∈ U
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg fun h' => h (hiff.mpr h')]
    · calc ∑ w, a v w ≤ ∑ w, (if w ∈ (G.neighborSet v).toFinset then (1 : ℝ) else 0) := by
            refine sum_le_sum fun w _ => ?_
            change (if G.Adj v w ∧ v ∈ U ∧ w ∈ U then (1 : ℝ) else 0) ≤ _
            by_cases h : G.Adj v w ∧ v ∈ U ∧ w ∈ U
            · have hw : w ∈ (G.neighborSet v).toFinset := Set.mem_toFinset.mpr h.1
              rw [if_pos h, if_pos hw]
            · rw [if_neg h]
              split_ifs <;> norm_num
        _ = #(G.neighborSet v).toFinset := by rw [sum_boole, filter_mem_eq_inter, univ_inter]
        _ ≤ D := by
            rw [← Set.ncard_eq_toFinset_card']
            exact_mod_cast hD v
  have hcut : ∀ T ⊆ U, (#(edges G T (U \ T)) : ℝ) ≤ ∑ v ∈ T, ∑ w ∈ U \ T, a v w := by
    intro T hT
    have h1 : ∑ p ∈ edges G T (U \ T), a p.1 p.2 = #(edges G T (U \ T)) := by
      have h2 : ∀ p ∈ edges G T (U \ T), a p.1 p.2 = 1 := fun p hp => by
        obtain ⟨⟨hp1, hp2⟩, hp3⟩ := mem_edges.mp hp
        exact if_pos ⟨hp3, hT hp1, (mem_sdiff.mp hp2).1⟩
      rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_one]
    rw [← h1, ← sum_product' T (U \ T) a]
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_product.mpr (mem_edges.mp hp).1)
      fun p _ _ => ha.nonneg _ _
  -- the averages of a small set are small almost everywhere
  have hK2 : 512 * (D : ℝ) ^ 2 / ((1 / 8 : ℝ) ^ 5 * δ ^ 2 * η) < K := by
    have h1 : (1 / 8 : ℝ) ^ 5 * δ ^ 2 * η = δ ^ 2 * η / 2 ^ 15 := by ring
    have h2 : 512 * (D : ℝ) ^ 2 / (δ ^ 2 * η / 2 ^ 15) = 2 ^ 24 * (D : ℝ) ^ 2 / (δ ^ 2 * η) := by
      rw [div_div_eq_mul_div]
      ring
    rw [h1, h2]
    exact hK
  have hmix : ∀ S ⊆ U, (#S : ℝ) ≤ 1 / 8 * η / 8 * Fintype.card V →
      (#{v | 1 / 2 ≤ (avg a D)^[K] (fun w => if w ∈ S then 1 else 0) v} : ℝ) ≤
        1 / 8 * η / 16 * Fintype.card V := fun S hSU hS =>
    card_heavy_le ha hη hδ (by norm_num) le_rfl (by norm_num) hU
      (fun v w hv => if_neg fun h => hv h.2.1)
      (fun T hT h1 h2 => (hsplit T hT h1 h2).trans (hcut T hT)) hK2 hSU hS
  -- the rule: the weighted majority; and the way to read the bit: the majority in `U`
  let num : (V → Bool) → V → ℝ := fun x w => if x w = true then 1 else 0
  refine ⟨fun x v => decide (v ∈ U ∧ 1 / 2 < (avg a D)^[K] (num x) v),
    fun x => decide (#U < 2 * #{v ∈ U | x v = true}), ?_, ?_⟩
  · intro v x y hxy
    have h1 : (avg a D)^[K] (num x) v = (avg a D)^[K] (num y) v :=
      iterate_congr_ball (G := G) D (fun v w h => (hadj v w h).1) K v fun w hw => by
        change (if x w = true then (1 : ℝ) else 0) = if y w = true then 1 else 0
        rw [hxy w hw]
    change decide (v ∈ U ∧ 1 / 2 < (avg a D)^[K] (num x) v) =
      decide (v ∈ U ∧ 1 / 2 < (avg a D)^[K] (num y) v)
    rw [h1]
  intro b x hx0 hx
  have hstay : ∀ v ∈ U, ∀ w, a v w ≠ 0 → w ∈ U := fun v _ w h => (hadj v w h).2.2
  -- there are never more than `η |V| / 64` wrong cells in `U`
  have hinv : ∀ t, (#{v ∈ U | x t v ≠ b} : ℝ) ≤ 1 / 8 * η / 8 * Fintype.card V := by
    intro t
    induction t with
    | zero =>
      have h1 : ({v ∈ U | x 0 v ≠ b} : Finset V) = ∅ :=
        filter_eq_empty_iff.mpr fun v _ h => h (congrFun hx0 v)
      rw [h1, card_empty, Nat.cast_zero]
      linarith
    | succ t ih =>
      let S : Finset V := {v ∈ U | x t v ≠ b}
      have hSU : S ⊆ U := filter_subset _ _
      have hS : ∀ v ∈ U, (v ∈ S ↔ x t v ≠ b) := fun v hv => by
        simp only [S, mem_filter, hv, true_and]
      have hheavy := hmix S hSU ih
      let H : Finset V := univ.filter fun v =>
        1 / 2 ≤ (avg a D)^[K] (fun w => if w ∈ S then 1 else 0) v
      let B : Set V := {v | x (t + 1) v ≠
        decide (v ∈ U ∧ 1 / 2 < (avg a D)^[K] (num (x t)) v)}
      have hB : (B.ncard : ℝ) ≤ η / 128 * Fintype.card V := hx t
      have hsub : ({v ∈ U | x (t + 1) v ≠ b} : Finset V) ⊆ H ∪ B.toFinset := by
        intro v hv
        obtain ⟨hvU, hvb⟩ := mem_filter.mp hv
        by_cases hrule : x (t + 1) v = decide (v ∈ U ∧ 1 / 2 < (avg a D)^[K] (num (x t)) v)
        swap
        · exact mem_union_right _ (Set.mem_toFinset.mpr hrule)
        refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [hrule] at hvb
        by_cases hbt : b = true
        · -- on `U` the states are `1` minus the wrong cells
          have h1 : ∀ w ∈ U, num (x t) w = 1 - (if w ∈ S then (1 : ℝ) else 0) := fun w hw => by
            change (if x t w = true then (1 : ℝ) else 0) = _
            by_cases h : x t w = true
            · rw [if_pos h, if_neg fun h' => (hS w hw).mp h' (h.trans hbt.symm), sub_zero]
            · rw [if_neg h, if_pos ((hS w hw).mpr fun h' => h (h'.trans hbt)), sub_self]
          have h2 := (iterate_congr_on (D : ℝ) hstay h1 K v hvU).trans
            (congrFun (iterate_one_sub a (D : ℝ) (fun w => if w ∈ S then (1 : ℝ) else 0) K) v)
          have h3 : ¬ (1 / 2 < (avg a D)^[K] (num (x t)) v) := fun h =>
            hvb ((decide_eq_true ⟨hvU, h⟩).trans hbt.symm)
          rw [h2] at h3
          linarith [not_lt.mp h3]
        · have hbf : b = false := Bool.eq_false_of_not_eq_true hbt
          -- on `U` the states mark exactly the wrong cells
          have h1 : ∀ w ∈ U, num (x t) w = if w ∈ S then (1 : ℝ) else 0 := fun w hw => by
            change (if x t w = true then (1 : ℝ) else 0) = _
            by_cases h : x t w = true
            · rw [if_pos h, if_pos ((hS w hw).mpr fun h' => hbt (h'.symm.trans h))]
            · rw [if_neg h, if_neg fun h' =>
                (hS w hw).mp h' ((Bool.eq_false_of_not_eq_true h).trans hbf.symm)]
          have h2 := iterate_congr_on (D : ℝ) hstay h1 K v hvU
          have h3 : 1 / 2 < (avg a D)^[K] (num (x t)) v := by
            by_contra h4
            exact hvb ((decide_eq_false fun h5 => h4 h5.2).trans hbf.symm)
          rw [h2] at h3
          exact h3.le
      have h1 := (card_le_card hsub).trans (card_union_le H B.toFinset)
      rw [← Set.ncard_eq_toFinset_card' B] at h1
      have h2 : (#{v ∈ U | x (t + 1) v ≠ b} : ℝ) ≤ #H + B.ncard := by exact_mod_cast h1
      have h3 : (#H : ℝ) ≤ 1 / 8 * η / 16 * Fintype.card V := hheavy
      linarith
  -- so the majority in `U` is right
  intro t
  have hS := hinv t
  have h2S : 2 * #{v ∈ U | x t v ≠ b} < #U := by
    have h1 : (2 : ℝ) * #{v ∈ U | x t v ≠ b} < #U := by linarith
    exact_mod_cast h1
  change decide (#U < 2 * #{v ∈ U | x t v = true}) = b
  by_cases hbt : b = true
  · have h1 : U ⊆ ({v ∈ U | x t v = true} : Finset V) ∪ {v ∈ U | x t v ≠ b} := fun v hv => by
      by_cases h : x t v = true
      · exact mem_union_left _ (mem_filter.mpr ⟨hv, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv, fun h' => h (h'.trans hbt)⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : #U < 2 * #{v ∈ U | x t v = true} := by omega
    exact (decide_eq_true h3).trans hbt.symm
  · have h1 : ({v ∈ U | x t v = true} : Finset V) ⊆ {v ∈ U | x t v ≠ b} := fun v hv => by
      obtain ⟨hvU, h⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hvU, fun h' => hbt (h'.symm.trans h)⟩
    have h2 := card_le_card h1
    have h3 : ¬ #U < 2 * #{v ∈ U | x t v = true} := by omega
    exact (decide_eq_false h3).trans (Bool.eq_false_of_not_eq_true hbt).symm

end GroupApproximation.NetworkMemory
