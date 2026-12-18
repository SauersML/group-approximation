/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noisy.Meet
public import KExclusionFlux.KExclusion.Price.Boxes
public import KExclusionFlux.KExclusion.Price.Flat

/-!
# The rings of an interval of time

There are clocks at all places from `lo` to `hi + m`.  Those after `hi` are the fresh ones.  All
their rings, up to the time `N`, are noted in one list, in the order of time.  This file cuts the
list at whole times.

* `record_split`: the list at the time `k` is the list at the time `j`, and then the list of the
  clocks that are silent before the time `j`.
* `record_filter`: if some places fall silent, their rings are taken out of the list.
* `Segmented`: the rings between the times `j` and `k` follow the rings before `j`, and the fare of
  a way through them is the price of a way from the time `j` to the time `k`, with the old clocks.
  `segmented_listed` says that the list of all rings has this property.
* `quiet_listed`: if the fresh clocks are silent from `j` to `k`, then all rings in between belong
  to old clocks.

*Credits.*  See `KExclusion/Noisy/Strip` and `KExclusion/Noisy/Fresh`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Before IsLast Reading Rung before_false before_true none_or_last note_mem
  ring_induction)

/-! ### Clocks that fall silent -/

section Silent

variable {ω : Clocks} {B : Set (ℤ × ℕ)}

theorem hush_hush (A B : Set (ℤ × ℕ)) (ω : Blocks) : hush A (hush B ω) = hush (A ∩ B) ω := by
  funext e
  by_cases hA : e ∈ A
  · by_cases hB : e ∈ B
    · rw [hush_of_mem hA, hush_of_mem hB, hush_of_mem (⟨hA, hB⟩ : e ∈ A ∩ B)]
    · rw [hush_of_mem hA, hush_of_notMem hB, hush_of_notMem fun h : e ∈ A ∩ B ↦ hB h.2]
  · rw [hush_of_notMem hA, hush_of_notMem fun h : e ∈ A ∩ B ↦ hA h.1]

/-- A silent clock has no rings. -/
theorem no_ring_of_notMem {e : ℤ × ℕ} (he : e ∉ B) (ω : Blocks) (i : Fin (hush B ω e).1) :
    False :=
  Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 (congrArg Sigma.fst (hush_of_notMem he ω)))

theorem rung_hush {e : ℤ × ℕ} {v : ℝ} : Rung (hush B ω) e v ↔ e ∈ B ∧ Rung ω e v := by
  by_cases he : e ∈ B
  · have h1 : Rung (hush B ω) e v ↔ Rung ω e v := by
      unfold Rung
      rw [hush_of_mem he ω]
    exact h1.trans (and_iff_right he).symm
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h.1 he⟩
    obtain ⟨i, _⟩ := h
    exact (no_ring_of_notMem he ω i).elim

theorem blocks_hush (B : Set (ℤ × ℕ)) (ω : Clocks) : blocks (hush B ω) = hush B (blocks ω) := by
  funext e
  by_cases he : e ∈ B
  · rw [hush_of_mem he (blocks ω)]
    change (⟨(hush B ω e).1, fun j ↦ (hush B ω e).2 j - (e.2 : ℝ)⟩ : Reading) =
      ⟨(ω e).1, fun j ↦ (ω e).2 j - (e.2 : ℝ)⟩
    rw [hush_of_mem he ω]
  · rw [hush_of_notMem he (blocks ω)]
    change (⟨(hush B ω e).1, fun j ↦ (hush B ω e).2 j - (e.2 : ℝ)⟩ : Reading) =
      ⟨0, fun i ↦ i.elim0⟩
    rw [hush_of_notMem he ω]
    exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ i.elim0))

/-- The clocks from the time `j` on. -/
def since (j : ℕ) : Set (ℤ × ℕ) :=
  {e | j ≤ e.2}

end Silent

/-! ### The list of the rings -/

section Record

variable {s : Finset ℤ} {N : ℕ} {L : ℝ × Bool → Clocks → List s} {ω : Clocks}

theorem recorded_hush (h : Recorded N L ω) (B : Set (ℤ × ℕ)) : Recorded N L (hush B ω) := by
  refine ⟨h.record, ⟨fun e ↦ ?_, fun e e' v h1 h2 ↦
    h.simple.one e e' v (rung_hush.1 h1).2 (rung_hush.1 h2).2⟩, fun e i ↦ ?_⟩
  · by_cases he : e ∈ B
    · rw [hush_of_mem he ω]
      exact h.simple.inj e
    · exact fun i _ _ ↦ (no_ring_of_notMem he ω i).elim
  · obtain ⟨_, j, hj⟩ := rung_hush.1 (⟨i, rfl⟩ : Rung (hush B ω) e ((hush B ω e).2 i))
    rw [← hj]
    exact h.unit e j

/-- The list is the same at two moments with the same rings before them. -/
theorem record_congr (h : Recorded N L ω) {c c' : ℝ × Bool}
    (hc : ∀ e ∈ s ×ˢ Finset.range N, ∀ v, Rung ω e v → (Before c v ↔ Before c' v)) :
    L c ω = L c' ω := by
  rcases none_or_last (s ×ˢ Finset.range N) c ω with h1 | ⟨e, v, h1⟩
  · have h2 := h.record.none c' ω h.simple fun e he v hv hb ↦ h1 e he v hv ((hc e he v hv).2 hb)
    exact (h.record.none c ω h.simple h1).trans h2.symm
  · have h2 : IsLast (s ×ˢ Finset.range N) c' ω e v :=
      ⟨h1.mem, h1.rung, (hc e h1.mem v h1.rung).1 h1.before, fun e' he' w hw hb ↦
        h1.le e' he' w hw ((hc e' he' w hw).2 hb)⟩
    exact (h.record.last c ω h.simple e v h1).trans (h.record.last c' ω h.simple e v h2).symm

/-- The last ring stands at the end of the list. -/
theorem record_last (h : Recorded N L ω) {c : ℝ × Bool} {e : ℤ × ℕ} {w : ℝ}
    (h1 : IsLast (s ×ˢ Finset.range N) c ω e w) (he : e.1 ∈ s) :
    L c ω = L (w, false) ω ++ [⟨e.1, he⟩] :=
  (h.record.last c ω h.simple e w h1).trans (note_mem ⟨e.1, he⟩ _)

theorem record_zero (h : Recorded N L ω) : L (((0 : ℕ) : ℝ), true) ω = [] := by
  refine h.record.none _ ω h.simple fun e _ w hw hb ↦ ?_
  obtain ⟨i, hi⟩ := hw
  have h2 := (h.unit e i).1
  have h3 : w ≤ ((0 : ℕ) : ℝ) := before_true.1 hb
  rw [Nat.cast_zero] at h3
  have h4 : (0 : ℝ) ≤ (e.2 : ℝ) := Nat.cast_nonneg _
  linarith

/-- **First the rings up to the time `j`, then the rings after it.** -/
theorem record_split (h : Recorded N L ω) (j : ℕ) (c : ℝ × Bool) :
    (∀ w : ℝ, w ≤ j → Before c w) →
      L c ω = L ((j : ℝ), true) ω ++ L c (hush (since j) ω) := by
  have h' := recorded_hush h (since j)
  refine ring_induction (s ×ˢ Finset.range N) ω (motive := fun c ↦
    (∀ w : ℝ, w ≤ j → Before c w) → L c ω = L ((j : ℝ), true) ω ++ L c (hush (since j) ω))
      (fun c ih hc ↦ ?_) c
  rcases none_or_last (s ×ˢ Finset.range N) c ω with h1 | ⟨e, w, h1⟩
  · have h2 : L ((j : ℝ), true) ω = [] := h.record.none _ ω h.simple fun e he v hv hb ↦
      h1 e he v hv (hc v (before_true.1 hb))
    have h3 : L c (hush (since j) ω) = [] := h.record.none c _ h'.simple fun e he v hv hb ↦
      h1 e he v (rung_hush.1 hv).2 hb
    rw [h.record.none c ω h.simple h1, h2, h3, List.append_nil]
  · rcases le_or_gt w (j : ℝ) with hw | hw
    · have h2 : L c ω = L ((j : ℝ), true) ω := record_congr h fun e' he' w' hw' ↦
        ⟨fun hb ↦ before_true.2 ((h1.le e' he' w' hw' hb).trans hw), fun hb ↦
          hc w' (before_true.1 hb)⟩
      have h3 : L c (hush (since j) ω) = [] := by
        refine h.record.none c _ h'.simple fun e' he' w' hw' hb ↦ ?_
        obtain ⟨h4, i, hi⟩ := rung_hush.1 hw'
        have h6 := (h.unit e' i).1
        rw [hi] at h6
        have h7 : (j : ℝ) ≤ (e'.2 : ℝ) := Nat.cast_le.2 h4
        have h8 := h1.le e' he' w' ⟨i, hi⟩ hb
        linarith
      rw [h2, h3, List.append_nil]
    · have he : e.1 ∈ s := (Finset.mem_product.1 h1.mem).1
      have h2 : e ∈ since j := by
        obtain ⟨i, hi⟩ := h1.rung
        have h3 := (h.unit e i).2
        rw [hi] at h3
        exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hw.trans_le h3))
      have h3 : IsLast (s ×ˢ Finset.range N) c (hush (since j) ω) e w :=
        ⟨h1.mem, rung_hush.2 ⟨h2, h1.rung⟩, h1.before, fun e' he' w' hw' hb ↦
          h1.le e' he' w' (rung_hush.1 hw').2 hb⟩
      have h6 := ih e h1.mem w h1.rung h1.before fun w' hw' ↦ before_false.2 (hw'.trans_lt hw)
      rw [record_last h h1 he, record_last h' h3 he, h6, List.append_assoc]

/-- **Rings of silent places are taken out of the list.** -/
theorem record_filter (h : Recorded N L ω) (T : Finset ℤ) (c : ℝ × Bool) :
    L c (hush (columns T) ω) = (L c ω).filter fun i : s ↦ decide ((i : ℤ) ∈ T) := by
  have h' := recorded_hush h (columns T)
  refine ring_induction (s ×ˢ Finset.range N) ω (motive := fun c ↦
    L c (hush (columns T) ω) = (L c ω).filter fun i : s ↦ decide ((i : ℤ) ∈ T))
      (fun c ih ↦ ?_) c
  rcases none_or_last (s ×ˢ Finset.range N) c ω with h1 | ⟨e, w, h1⟩
  · rw [h.record.none c ω h.simple h1, List.filter_nil]
    exact h.record.none c _ h'.simple fun e he v hv hb ↦ h1 e he v (rung_hush.1 hv).2 hb
  · have he : e.1 ∈ s := (Finset.mem_product.1 h1.mem).1
    have h2 := ih e h1.mem w h1.rung h1.before
    by_cases hT : e.1 ∈ T
    · have h3 : IsLast (s ×ˢ Finset.range N) c (hush (columns T) ω) e w :=
        ⟨h1.mem, rung_hush.2 ⟨hT, h1.rung⟩, h1.before, fun e' he' w' hw' hb ↦
          h1.le e' he' w' (rung_hush.1 hw').2 hb⟩
      have h4 : [(⟨e.1, he⟩ : s)].filter (fun i : s ↦ decide ((i : ℤ) ∈ T)) = [⟨e.1, he⟩] := by
        simp [hT]
      rw [record_last h h1 he, record_last h' h3 he, h2, List.filter_append, h4]
    · have h3 : L c (hush (columns T) ω) = L (w, false) (hush (columns T) ω) := by
        refine record_congr h' fun e' he' w' hw' ↦ ⟨fun hb ↦ before_false.2 ?_, fun hb ↦
          h1.before.trans hb⟩
        obtain ⟨h4, h5⟩ := rung_hush.1 hw'
        refine lt_of_le_of_ne (h1.le e' he' w' h5 hb) fun h6 ↦ hT ?_
        rw [h6] at h5
        rw [← h.simple.one e' e w h5 h1.rung]
        exact h4
      have h4 : [(⟨e.1, he⟩ : s)].filter (fun i : s ↦ decide ((i : ℤ) ∈ T)) = [] := by
        simp [hT]
      rw [h3, record_last h h1 he, h2, List.filter_append, h4, List.append_nil]

/-- Every place in the list has a ring. -/
theorem mem_record (h : Recorded N L ω) (c : ℝ × Bool) :
    ∀ i ∈ L c ω, ∃ (u : ℕ) (v : ℝ), Rung ω ((i : ℤ), u) v ∧ Before c v := by
  refine ring_induction (s ×ˢ Finset.range N) ω (motive := fun c ↦
    ∀ i ∈ L c ω, ∃ (u : ℕ) (v : ℝ), Rung ω ((i : ℤ), u) v ∧ Before c v) (fun c ih i hi ↦ ?_) c
  rcases none_or_last (s ×ˢ Finset.range N) c ω with h1 | ⟨e, w, h1⟩
  · rw [h.record.none c ω h.simple h1] at hi
    exact absurd hi List.not_mem_nil
  · have he : e.1 ∈ s := (Finset.mem_product.1 h1.mem).1
    rw [record_last h h1 he] at hi
    rcases List.mem_append.1 hi with h2 | h2
    · obtain ⟨u, v, h3, h4⟩ := ih e h1.mem w h1.rung h1.before i h2
      exact ⟨u, v, h3, h1.before.trans h4⟩
    · rw [List.mem_singleton.1 h2]
      exact ⟨e.2, w, h1.rung, h1.before⟩

end Record

/-! ### Prices with clocks that are silent at first -/

section Costs

variable {a b : ℝ} {j k m n : ℕ}

/-- Without rings a way pays only for its steps. -/
theorem cost_of_silent (ha : 0 ≤ a) (hb : 0 ≤ b) {ω : Blocks}
    (h : ∀ i : ℤ, ∀ k < n, (ω (i, m + k)).1 = 0) (x y : ℤ) :
    cost a b Set.univ ω m n x y = ENNReal.ofReal (toll a b x y) := by
  have h1 := cost_ne_top (a := a) (b := b) mem_all ω m n x y
  refine le_antisymm ?_ (toll_le_cost ha hb _ ω m n x y)
  rw [← ENNReal.ofReal_toReal h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := price_le_stay (A := Set.univ) (m := m) (n := n) (z := x) ha hb
    (fun _ _ ↦ Set.mem_univ _) ω x y
  have h3 : heard ω x m n = 0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [h x k (Finset.mem_range.1 hk)]
    exact Nat.cast_zero
  have h4 := toll_self a b x
  have h5 : price a b Set.univ ω m n x y ≤ toll a b x y := by linarith
  exact h5

/-- If all clocks are silent before the time `j`, a way may begin at the time `j` as well. -/
theorem price_since (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (hjk : j ≤ k) (x y : ℤ) :
    price a b Set.univ (hush (since j) ω) 0 k x y = price a b Set.univ ω j (k - j) x y := by
  refine congrArg ENNReal.toReal ?_
  have h1 : j + (k - j) = k := by omega
  have h2 : ∀ u, cost a b Set.univ (hush (since j) ω) 0 j x u = ENNReal.ofReal (toll a b x u) := by
    refine cost_of_silent ha hb (fun i n hn ↦ ?_) x
    exact congrArg Sigma.fst
      (hush_of_notMem (fun h : j ≤ 0 + n ↦ by omega : ((i, 0 + n) : ℤ × ℕ) ∉ since j) ω)
  have h3 : ∀ u, cost a b Set.univ (hush (since j) ω) j (k - j) u y =
      cost a b Set.univ ω j (k - j) u y := fun u ↦
    cost_congr_between a b u (fun i n hn _ ↦ hush_of_mem (hn : ((i, n) : ℤ × ℕ) ∈ since j) ω) y
  have h4 := cost_add ha hb Set.univ (hush (since j) ω) 0 j (k - j) x y
  rw [h1, Nat.zero_add] at h4
  rw [h4]
  refine le_antisymm (iInf_le_of_le x (le_of_eq ?_)) (le_iInf fun u ↦ ?_)
  · rw [h2, h3, toll_self, ENNReal.ofReal_zero, zero_add]
  · rw [h2, h3]
    exact cost_le_toll_add ha hb _ ω j (k - j) x u y

end Costs

end KExclusionFlux.KExclusion.Price

namespace KExclusionFlux.KExclusion.Noisy

open Finset (Icc)
open Growth Growth.Rings
open Growth.Line (Rung before_true)
open Price

variable {a b : ℝ} {lo hi : ℤ} {m N : ℕ}

theorem startAt_eq_toll (a b : ℝ) (z : ℤ) : startAt a b z 0 = toll a b z :=
  funext fun _ ↦ zero_add _

/-! ### Old and fresh places -/

/-- The places up to `hi` are the old ones, and the `m` places after them are fresh. -/
noncomputable def toFresh (m : ℕ) (h : lo ≤ hi + 1) :
    ↥(Icc lo (hi + m)) ≃ ↥(Icc lo hi) ⊕ Fin m :=
  (number m h le_rfl).symm

theorem toFresh_of_mem (h : lo ≤ hi + 1) {i : ↥(Icc lo (hi + m))} (hi' : (i : ℤ) ∈ Icc lo hi) :
    toFresh m h i = Sum.inl ⟨i, hi'⟩ := by
  unfold toFresh
  rw [Equiv.symm_apply_eq]
  refine Subtype.ext ?_
  have h1 : (i : ℤ) = if (i : ℤ) ≤ hi then (i : ℤ) else (i : ℤ) + m :=
    (if_pos (Finset.mem_Icc.1 hi').2).symm
  exact h1

theorem toFresh_of_notMem (h : lo ≤ hi + 1) {i : ↥(Icc lo (hi + m))}
    (hi' : (i : ℤ) ∉ Icc lo hi) : ∃ j, toFresh m h i = Sum.inr j := by
  rcases h1 : toFresh m h i with i' | j
  · exfalso
    unfold toFresh at h1
    rw [Equiv.symm_apply_eq] at h1
    have h2 : (i : ℤ) = place hi m (Sum.inl i') := congrArg Subtype.val h1
    rw [place_inl, if_pos (Finset.mem_Icc.1 i'.2).2] at h2
    rw [h2] at hi'
    exact hi' i'.2
  · exact ⟨j, rfl⟩

/-- The old prices don't hear the fresh clocks. -/
theorem oldRun_map (a b : ℝ) (h : lo ≤ hi + 1) (v : List ↥(Icc lo (hi + m))) : ∀ A : ℤ → ℝ,
    oldRun a b (v.map (toFresh m h)) A = (prices a b (Icc lo (hi + m))).run A
      (v.filter fun i : ↥(Icc lo (hi + m)) ↦ decide ((i : ℤ) ∈ Icc lo hi)) := by
  induction v with
  | nil => exact fun _ ↦ rfl
  | cons i v ih =>
    intro A
    rw [List.map_cons, oldRun_cons]
    by_cases hi' : (i : ℤ) ∈ Icc lo hi
    · rw [toFresh_of_mem h hi', List.filter_cons_of_pos (by simpa using hi')]
      exact ih (pay a b i A)
    · obtain ⟨j, hj⟩ := toFresh_of_notMem h hi'
      rw [hj, List.filter_cons_of_neg (by simpa using hi')]
      exact ih A

/-! ### The list, cut at whole times -/

/-- `W k` lists the rings up to the time `k`.  Between the times `j` and `k` there are the rings of
one more list, and the fare of a way through this list is the price of a way from `j` to `k`. -/
structure Segmented (a b : ℝ) (η : Blocks) (N : ℕ) (W : ℕ → List (↥(Icc lo hi) ⊕ Fin m)) :
    Prop where
  zero : W 0 = []
  split : ∀ j k, j ≤ k → k ≤ N → ∃ w, W k = W j ++ w ∧
    ∀ z y, fare a b w z y = price a b Set.univ η j (k - j) z y

/-- Between the times `j` and `k` only old clocks ring. -/
def Quiet (W : ℕ → List (↥(Icc lo hi) ⊕ Fin m)) (j k : ℕ) : Prop :=
  ∀ w, W k = W j ++ w → ∀ e ∈ w, ∃ i, e = Sum.inl i

variable {L : ℝ × Bool → Clocks → List ↥(Icc lo (hi + m))} {ω : Clocks}

/-- All rings up to the time `k`, with the names of old and fresh places. -/
noncomputable def listed (L : ℝ × Bool → Clocks → List ↥(Icc lo (hi + m))) (h : lo ≤ hi + 1)
    (ω : Clocks) (k : ℕ) : List (↥(Icc lo hi) ⊕ Fin m) :=
  (L ((k : ℝ), true) ω).map (toFresh m h)

theorem listed_split (h : lo ≤ hi + 1) (hL : Recorded N L ω) {j k : ℕ} (hjk : j ≤ k) :
    listed L h ω k = listed L h ω j ++ listed L h (hush (since j) ω) k := by
  have h1 := record_split hL j ((k : ℝ), true) fun w hw ↦
    before_true.2 (hw.trans (Nat.cast_le.2 hjk))
  unfold listed
  rw [h1, List.map_append]

theorem fare_listed (ha : 0 ≤ a) (hb : 0 ≤ b) (h : lo ≤ hi + 1) (hL : Recorded N L ω) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ N) (z y : ℤ) :
    fare a b (listed L h (hush (since j) ω) k) z y =
      price a b Set.univ (hush (columns (Icc lo hi)) (blocks ω)) j (k - j) z y := by
  have hj := recorded_hush hL (since j)
  have h1 := recorded_hush hj (columns (Icc lo hi))
  have h2 : fare a b (listed L h (hush (since j) ω) k) z y =
      state a b (toll a b z) L (hush (columns (Icc lo hi)) (hush (since j) ω)) ((k : ℝ), true)
        y := by
    unfold fare listed state
    rw [oldRun_map, record_filter hj (Icc lo hi), startAt_eq_toll]
  have h3 := ofReal_state ha hb h1 (fair_toll ha hb z) (toll_nonneg ha hb z) k hk y
  have h4 : state a b (toll a b z) L (hush (columns (Icc lo hi)) (hush (since j) ω))
      ((k : ℝ), true) y = best a b (toll a b z) (hush (columns (Icc lo (hi + m)))
        (blocks (hush (columns (Icc lo hi)) (hush (since j) ω)))) k y := by
    unfold best
    rw [← h3]
    exact (ENNReal.toReal_ofReal
      (state_nonneg (fair_toll ha hb z) (toll_nonneg ha hb z) L _ _ y)).symm
  have h5 : hush (columns (Icc lo (hi + m)))
      (blocks (hush (columns (Icc lo hi)) (hush (since j) ω))) =
        hush (since j) (hush (columns (Icc lo hi)) (blocks ω)) := by
    rw [blocks_hush, blocks_hush, hush_hush, hush_hush, hush_hush]
    refine congrArg (fun B ↦ hush B (blocks ω)) (Set.ext fun e ↦ ⟨fun h6 ↦ ?_, fun h6 ↦ ?_⟩)
    · exact ⟨h6.2, h6.1.2⟩
    · have h7 : e.1 ∈ Icc lo hi := h6.2
      have h8 := Finset.mem_Icc.1 h7
      have h9 : e.1 ∈ Icc lo (hi + m) := Finset.mem_Icc.2 ⟨h8.1, by omega⟩
      exact ⟨⟨h9, h7⟩, h6.1⟩
  rw [h2, h4, best_toll ha hb, h5]
  exact price_since ha hb _ hjk z y

/-- **The list of all rings can be cut at whole times.** -/
theorem segmented_listed (ha : 0 ≤ a) (hb : 0 ≤ b) (h : lo ≤ hi + 1) (hL : Recorded N L ω) :
    Segmented a b (hush (columns (Icc lo hi)) (blocks ω)) N (listed L h ω) where
  zero := by
    unfold listed
    rw [record_zero hL, List.map_nil]
  split _ _ hjk hk := ⟨_, listed_split h hL hjk, fare_listed ha hb h hL hjk hk⟩

/-- **While the fresh clocks are silent, only old clocks ring.** -/
theorem quiet_listed (h : lo ≤ hi + 1) (hL : Recorded N L ω) {j k : ℕ} (hjk : j ≤ k)
    (hf : ∀ i : ℤ, hi < i → i ≤ hi + m → ∀ u, j ≤ u → u < k → (ω (i, u)).1 = 0) :
    Quiet (listed L h ω) j k := by
  intro w hw e he
  rw [listed_split h hL hjk] at hw
  rw [← List.append_cancel_left hw] at he
  obtain ⟨i, hi1, hi2⟩ := List.mem_map.1 he
  obtain ⟨u, v, h1, h2⟩ := mem_record (recorded_hush hL (since j)) _ i hi1
  obtain ⟨h3, n, hn⟩ := rung_hush.1 h1
  have h4 := (hL.unit ((i : ℤ), u) n).1
  rw [hn] at h4
  have h5 : u < k := Nat.cast_lt.1 (h4.trans_le (before_true.1 h2))
  by_cases h6 : (i : ℤ) ∈ Icc lo hi
  · exact ⟨_, hi2.symm.trans (toFresh_of_mem h h6)⟩
  · have h7 := Finset.mem_Icc.1 i.2
    have h8 : hi < (i : ℤ) := by
      by_contra h9
      exact h6 (Finset.mem_Icc.2 ⟨h7.1, not_lt.1 h9⟩)
    exact absurd (lt_of_lt_of_eq n.2 (hf i h8 h7.2 u h3 h5)) (Nat.not_lt_zero _)

end KExclusionFlux.KExclusion.Noisy
