import GroupApproximation.NetworkMemory.Statement

/-!
# A network that can be cut into small pieces forgets everything

`erased_of_cuttable`: if removing few vertices leaves only small components, then an adversary who knows
only the graph erases every rule of radius `r` within `5 / ε` steps.

The adversary puts the components together into blocks `P 0, …, P k` of at most `ε |V| / 2` vertices.
At step `j` they rewrite `P j` and all cells near the cut.  A block that has been rewritten stays
independent of the start, because its cells see only the block itself and cells near the cut.

`not_holdsBit_of_erased`: a network that erases all rules of a radius holds no bit with that radius.
-/

namespace GroupApproximation.NetworkMemory

open Finset

/-! ## Erasing and holding exclude each other -/

/-- If the network erases all rules of radius `r`, no rule of radius `r` holds a bit. -/
theorem not_holdsBit_of_erased {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {ε T : ℝ}
    (h : Erased G r ε T) : ¬ HoldsBit G r ε := by
  classical
  rintro ⟨f, read, hf, hread⟩
  obtain ⟨R, hR, h⟩ := h
  -- the history that starts with `b`, follows the rule outside `R t` and has `true` in `R t`
  let x : Bool → ℕ → V → Bool := fun b t =>
    Nat.rec (motive := fun _ => V → Bool) (fun _ => b)
      (fun t z v => if v ∈ R t then true else f z v) t
  have hs : ∀ b t v, x b (t + 1) v = if v ∈ R t then true else f (x b t) v := fun _ _ _ => rfl
  have key : ∀ b t, read (x b t) = b := by
    intro b
    refine hread b (x b) rfl fun t => le_trans ?_ (hR t)
    have hsub : {v | x b (t + 1) v ≠ f (x b t) v} ⊆ R t := by
      intro v hv
      by_contra hvR
      exact hv (by rw [hs, if_neg hvR])
    exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
  obtain ⟨t, ht⟩ := exists_nat_ge T
  have heq := h (fun _ => Bool) (fun _ => f) (fun _ => hf) (x true) (x false)
    (fun t v hv => ⟨by rw [hs, if_neg hv], by rw [hs, if_neg hv]⟩)
    (fun t v hv => by rw [hs, hs, if_pos hv, if_pos hv]) t ht
  have h1 := key true t
  rw [heq, key false t] at h1
  exact Bool.false_ne_true h1

/-- A rule that holds a bit also holds it against a weaker adversary. -/
theorem HoldsBit.mono {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {ε ε' : ℝ}
    (h : HoldsBit G r ε) (hε : ε' ≤ ε) : HoldsBit G r ε' := by
  obtain ⟨f, read, hf, h⟩ := h
  exact ⟨f, read, hf, fun b x h0 hx => h b x h0 fun t =>
    (hx t).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))⟩

/-! ## Packing -/

/-- Things of weight at most `c` can be packed into boxes `0, …, k` of capacity `c` such that the boxes
other than `0` are at least half full on average. -/
theorem exists_boxes {ι : Type*} (w : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ i, w i ≤ c) (s : Finset ι) :
    ∃ (k : ℕ) (f : ι → ℕ), (∀ i ∈ s, f i ≤ k) ∧
      (∀ j, ∑ i ∈ s, (if f i = j then w i else 0) ≤ c) ∧
      k * (c / 2) + ∑ i ∈ s, (if f i = 0 then w i else 0) ≤ ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, by simp, by simpa using hc, by simp⟩
  | insert a s ha ih =>
    obtain ⟨k, f, h1, h2, h3⟩ := ih
    have hne : ∀ i ∈ s, i ≠ a := fun i hi h => ha (h ▸ hi)
    by_cases hA : w a + ∑ i ∈ s, (if f i = 0 then w i else 0) ≤ c
    · -- `a` fits into box `0`
      have hup : ∀ j, ∑ i ∈ s, (if Function.update f a 0 i = j then w i else 0) =
          ∑ i ∈ s, (if f i = j then w i else 0) := fun j =>
        sum_congr rfl fun i hi => by rw [Function.update_of_ne (hne i hi)]
      refine ⟨k, Function.update f a 0, ?_, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp
        · rw [Function.update_of_ne (hne i hi)]
          exact h1 i hi
      · intro j
        rw [sum_insert ha, hup, Function.update_self]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simpa using hA
        · rw [if_neg (by omega), zero_add]
          exact h2 j
      · rw [sum_insert ha, hup, Function.update_self, sum_insert ha, if_pos rfl]
        linarith
    · rw [not_le] at hA
      by_cases hB : c / 2 < ∑ i ∈ s, (if f i = 0 then w i else 0)
      · -- box `0` is more than half full: `a` opens a new box `0`
        have hup : ∀ j, ∑ i ∈ s, (if Function.update (fun i => f i + 1) a 0 i = j then w i else 0) =
            ∑ i ∈ s, (if f i + 1 = j then w i else 0) := fun j =>
          sum_congr rfl fun i hi => by rw [Function.update_of_ne (hne i hi)]
        have hz : ∑ i ∈ s, (if f i + 1 = 0 then w i else 0) = 0 :=
          sum_eq_zero fun i _ => if_neg (by omega)
        refine ⟨k + 1, Function.update (fun i => f i + 1) a 0, ?_, ?_, ?_⟩
        · intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · simp
          · rw [Function.update_of_ne (hne i hi)]
            have := h1 i hi
            omega
        · intro j
          rw [sum_insert ha, hup, Function.update_self]
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · rw [hz, if_pos rfl, add_zero]
            exact hw a
          · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            rw [if_neg (by omega), zero_add]
            simpa using h2 j
        · rw [sum_insert ha, hup, Function.update_self, sum_insert ha, if_pos rfl, hz]
          push_cast
          linarith
      · -- `a` itself fills more than half a box: it gets the box `k + 1`
        rw [not_lt] at hB
        have hup : ∀ j, ∑ i ∈ s, (if Function.update f a (k + 1) i = j then w i else 0) =
            ∑ i ∈ s, (if f i = j then w i else 0) := fun j =>
          sum_congr rfl fun i hi => by rw [Function.update_of_ne (hne i hi)]
        have hz : ∑ i ∈ s, (if f i = k + 1 then w i else 0) = 0 :=
          sum_eq_zero fun i hi => if_neg (by have := h1 i hi; omega)
        refine ⟨k + 1, Function.update f a (k + 1), ?_, ?_, ?_⟩
        · intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · simp
          · rw [Function.update_of_ne (hne i hi)]
            exact (h1 i hi).trans (Nat.le_succ k)
        · intro j
          rw [sum_insert ha, hup, Function.update_self]
          by_cases hj : k + 1 = j
          · subst hj
            rw [hz, if_pos rfl, add_zero]
            exact hw a
          · rw [if_neg hj, zero_add]
            exact h2 j
        · rw [sum_insert ha, hup, Function.update_self, sum_insert ha, if_neg (by omega)]
          push_cast
          linarith

/-- If each colour occurs at most `c` times, the colours can be put together into groups `0, …, k` that
occur at most `c` times each, and `k` is at most twice the number of all things divided by `c`. -/
theorem exists_boxes_colour {α ι : Type*} [Fintype α] [DecidableEq ι] (col : α → ι) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, (#{a | col a = i} : ℝ) ≤ c) :
    ∃ (k : ℕ) (f : ι → ℕ), (∀ a, f (col a) ≤ k) ∧ (∀ j, (#{a | f (col a) = j} : ℝ) ≤ c) ∧
      k * (c / 2) ≤ Fintype.card α := by
  obtain ⟨k, f, h1, h2, h3⟩ :=
    exists_boxes (fun i => (#{a | col a = i} : ℝ)) hc h (univ.image col)
  refine ⟨k, f, fun a => h1 _ (mem_image_of_mem _ (mem_univ a)), fun j => ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (h2 j)
    have hmaps : ((univ.filter fun a => f (col a) = j : Finset α) : Set α).MapsTo col
        (univ.image col : Finset ι) := fun a _ => mem_image_of_mem _ (mem_univ a)
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    have hfil : ((univ.filter fun a => f (col a) = j).filter fun a => col a = i) =
        if f i = j then (univ.filter fun a => col a = i) else ∅ := by
      ext a
      by_cases hi : col a = i
      · subst hi
        by_cases hj : f (col a) = j <;> simp [hj]
      · by_cases hj : f i = j <;> simp [hi, hj]
    rw [hfil]
    split_ifs <;> simp
  · have htot : (Fintype.card α : ℝ) = ∑ i ∈ univ.image col, (#{a | col a = i} : ℝ) := by
      rw [← card_univ]
      exact_mod_cast card_eq_sum_card_image col univ
    have h0 : 0 ≤ ∑ i ∈ univ.image col, (if f i = 0 then (#{a | col a = i} : ℝ) else 0) :=
      sum_nonneg fun i _ => by split_ifs; exacts [Nat.cast_nonneg _, le_rfl]
    rw [htot]
    linarith

/-! ## Balls -/

section Balls

variable {V : Type*} {G : SimpleGraph V}

theorem mem_ball_self (r : ℕ) (v : V) : v ∈ ball G r v := ⟨.nil, by simp⟩

theorem mem_ball_comm {r : ℕ} {v w : V} (h : w ∈ ball G r v) : v ∈ ball G r w := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

theorem ball_mono {r s : ℕ} (h : r ≤ s) (v : V) : ball G r v ⊆ ball G s v :=
  fun _ ⟨p, hp⟩ => ⟨p, hp.trans h⟩

theorem ball_subset_of_adj {r : ℕ} {v w : V} (h : G.Adj v w) : ball G r w ⊆ ball G (r + 1) v :=
  fun _ ⟨p, hp⟩ => ⟨.cons h p, by simpa using hp⟩

/-- If all vertices near `v` are in `s`, a walk from `v` stays in one component of `s`. -/
theorem reachable_induce {s : Set V} : ∀ {v w : V} (p : G.Walk v w),
    (∀ u ∈ ball G p.length v, u ∈ s) → ∀ (hv : v ∈ s) (hw : w ∈ s),
      (G.induce s).Reachable ⟨v, hv⟩ ⟨w, hw⟩
  | _, _, .nil, _, _, _ => .refl _
  | v, _, .cons (v := u) h q, hs, hv, hw => by
    have hu : u ∈ s := hs u ⟨.cons h .nil, by simp⟩
    have hvu : (G.induce s).Adj ⟨v, hv⟩ ⟨u, hu⟩ := h
    refine hvu.reachable.trans (reachable_induce q (fun z hz => hs z ?_) hu hw)
    have hz' := ball_subset_of_adj h hz
    simpa using hz'

/-- If all degrees are at most `D`, a ball of radius `r` has at most `(D + 1) ^ r` vertices. -/
theorem ncard_ball_le [Fintype V] {D : ℕ} (hD : ∀ v, (G.neighborSet v).ncard ≤ D) (r : ℕ) :
    ∀ v, (ball G r v).ncard ≤ (D + 1) ^ r := by
  classical
  induction r with
  | zero =>
    intro v
    have hsub : ball G 0 v ⊆ {v} := by
      rintro w ⟨p, hp⟩
      exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)).symm
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    simp
  | succ r ih =>
    intro v
    have hsub : ball G (r + 1) v ⊆ ((insert v
        ((G.neighborSet v).toFinset.biUnion fun u => (ball G r u).toFinset) : Finset V) : Set V) := by
      rintro w ⟨p, hp⟩
      cases p with
      | nil => simp
      | cons h q =>
        rw [SimpleGraph.Walk.length_cons] at hp
        refine mem_coe.mpr (mem_insert_of_mem (mem_biUnion.mpr ⟨_, Set.mem_toFinset.mpr h, ?_⟩))
        exact Set.mem_toFinset.mpr ⟨q, by omega⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := card_biUnion_le_card_mul (G.neighborSet v).toFinset
      (fun u => (ball G r u).toFinset) ((D + 1) ^ r)
      (fun u _ => by rw [← Set.ncard_eq_toFinset_card']; exact ih u)
    rw [← Set.ncard_eq_toFinset_card'] at h2
    have h3 : (G.neighborSet v).ncard * (D + 1) ^ r ≤ D * (D + 1) ^ r :=
      Nat.mul_le_mul_right _ (hD v)
    have h4 := card_insert_le v
      ((G.neighborSet v).toFinset.biUnion fun u => (ball G r u).toFinset)
    have h5 : 1 ≤ (D + 1) ^ r := Nat.one_le_pow _ _ (Nat.succ_pos D)
    calc (ball G (r + 1) v).ncard ≤ D * (D + 1) ^ r + 1 :=
          h1.trans (h4.trans (Nat.add_le_add_right (h2.trans h3) 1))
      _ ≤ D * (D + 1) ^ r + (D + 1) ^ r := Nat.add_le_add_left h5 _
      _ = (D + 1) ^ (r + 1) := by ring

end Balls

/-! ## The adversary who goes round -/

/-- **Lost at once.**  If removing `ε |V| / (2 B)` vertices leaves only components with at most
`ε |V| / 2` vertices, and all balls of radius `r` have at most `B` vertices, then an adversary who knows
only the graph erases every rule of radius `r` within `5 / ε` steps. -/
theorem erased_of_cuttable {V : Type*} [Fintype V] (G : SimpleGraph V) (r B : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hB : ∀ v, (ball G r v).ncard ≤ B)
    (h : Cuttable G (ε / 2) (ε / (2 * B))) : Erased G r ε (5 / ε) := by
  classical
  obtain ⟨W, hW, hC⟩ := h
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  let col : (Wᶜ : Set V) → (G.induce Wᶜ).ConnectedComponent := fun a =>
    (G.induce Wᶜ).connectedComponentMk a
  obtain ⟨k, f, hk, hf, hkc⟩ := exists_boxes_colour col (c := ε / 2 * Fintype.card V)
    (by positivity) (fun C => by
      refine le_trans (le_of_eq ?_) (hC C)
      rw [← Set.ncard_coe_finset]
      congr 2
      ext a
      simp [col, SimpleGraph.ConnectedComponent.mem_supp_iff])
  -- the cells near the cut, and the blocks
  let N : Set V := {v | ∃ w ∈ W, v ∈ ball G r w}
  let P : ℕ → Set V := fun j => {v | ∃ hv : v ∈ Wᶜ, f (col ⟨v, hv⟩) = j}
  have hN : (N.ncard : ℝ) ≤ ε / 2 * Fintype.card V := by
    have hsub : N ⊆ ((W.toFinset.biUnion fun w => (ball G r w).toFinset : Finset V) : Set V) := by
      rintro v ⟨w, hw, hv⟩
      exact mem_coe.mpr (mem_biUnion.mpr ⟨w, Set.mem_toFinset.mpr hw, Set.mem_toFinset.mpr hv⟩)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := card_biUnion_le_card_mul W.toFinset (fun w => (ball G r w).toFinset) B
      (fun w _ => by rw [← Set.ncard_eq_toFinset_card']; exact hB w)
    rw [← Set.ncard_eq_toFinset_card'] at h2
    have h3 : (N.ncard : ℝ) ≤ W.ncard * B := by exact_mod_cast h1.trans h2
    refine h3.trans ?_
    rcases Nat.eq_zero_or_pos B with rfl | hB0
    · simp only [Nat.cast_zero, mul_zero]
      positivity
    · have hB1 : (0 : ℝ) < B := by exact_mod_cast hB0
      calc (W.ncard : ℝ) * B ≤ ε / (2 * B) * Fintype.card V * B :=
            mul_le_mul_of_nonneg_right hW hB1.le
        _ = ε / 2 * Fintype.card V := by
            have := hB1.ne'
            field_simp
  have hP : ∀ j, ((P j).ncard : ℝ) ≤ ε / 2 * Fintype.card V := by
    intro j
    refine le_trans ?_ (hf j)
    have hsub : P j ⊆ (((univ.filter fun a => f (col a) = j).image Subtype.val : Finset V) :
        Set V) := by
      rintro v ⟨hv, hj⟩
      exact mem_coe.mpr (mem_image.mpr ⟨⟨v, hv⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    exact_mod_cast h1.trans card_image_le
  refine ⟨fun t => N ∪ P t, fun t => ?_, ?_⟩
  · change ((N ∪ P t).ncard : ℝ) ≤ ε * Fintype.card V
    have h1 : ((N ∪ P t).ncard : ℝ) ≤ N.ncard + (P t).ncard := by
      exact_mod_cast Set.ncard_union_le N (P t)
    have h2 := hP t
    linarith
  intro S g hg x y hstep hreset
  -- after step `t` the cells near the cut and the blocks up to `t` do not depend on the start
  have key : ∀ t v, (v ∈ N ∨ ∃ i ≤ t, v ∈ P i) → x (t + 1) v = y (t + 1) v := by
    intro t
    induction t with
    | zero =>
      intro v hv
      refine hreset 0 v ?_
      rcases hv with hv | ⟨i, hi, hv⟩
      · exact Or.inl hv
      · obtain rfl : i = 0 := by omega
        exact Or.inr hv
    | succ t ih =>
      intro v hv
      by_cases hvR : v ∈ N ∪ P (t + 1)
      · exact hreset (t + 1) v hvR
      have hvN : v ∉ N := fun h => hvR (Or.inl h)
      obtain ⟨i, hi, hvi⟩ : ∃ i ≤ t, v ∈ P i := by
        rcases hv with hv | ⟨i, hi, hv⟩
        · exact absurd hv hvN
        · refine ⟨i, ?_, hv⟩
          rcases Nat.lt_or_ge t i with h1 | h1
          · obtain rfl : i = t + 1 := by omega
            exact (hvR (Or.inr hv)).elim
          · exact h1
      rw [(hstep (t + 1) v hvR).1, (hstep (t + 1) v hvR).2]
      refine hg (t + 1) v _ _ fun w hw => ih w (Or.inr ⟨i, hi, ?_⟩)
      -- the ball around `v` lies in the component of `v`
      have hball : ∀ u ∈ ball G r v, u ∈ Wᶜ := fun u hu huW => hvN ⟨u, huW, mem_ball_comm hu⟩
      obtain ⟨hvW, hvi⟩ := hvi
      obtain ⟨p, hp⟩ := hw
      have hwW : w ∈ Wᶜ := hball w ⟨p, hp⟩
      refine ⟨hwW, ?_⟩
      have hreach := reachable_induce p (fun u hu => hball u (ball_mono hp v hu)) hvW hwW
      rw [← hvi]
      exact congrArg f (SimpleGraph.ConnectedComponent.sound hreach.symm)
  intro t ht
  funext v
  -- there are at most `4 / ε + 1` blocks
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have hkt : k + 1 ≤ t := by
    have h1 : (Fintype.card (Wᶜ : Set V) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Fintype.card_le_of_injective (fun a : (Wᶜ : Set V) => (a : V))
        Subtype.val_injective
    have h2 : (k : ℝ) * ε ≤ 4 := by
      have h3 : ((k : ℝ) * ε) * Fintype.card V ≤ 4 * Fintype.card V := by linarith
      exact le_of_mul_le_mul_right h3 hn0
    have h4 : ((k : ℝ) + 1) ≤ 5 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    exact_mod_cast h4.trans ht
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  refine key t v ?_
  by_cases hv : v ∈ W
  · exact Or.inl ⟨v, hv, mem_ball_self r v⟩
  · exact Or.inr ⟨f (col ⟨v, hv⟩), (hk ⟨v, hv⟩).trans (by omega), hv, rfl⟩

end GroupApproximation.NetworkMemory
