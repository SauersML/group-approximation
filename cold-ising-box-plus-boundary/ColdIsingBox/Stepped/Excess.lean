/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Diag
public import ColdIsingBox.Ising.Walls.Energy

/-!
# The excess of a field, time by time

Lemma L7 of `DESIGN-P7.md`.  Each bad piece of a field has a time.  The *excess at the time `t`*
is the number of additional plaquettes over the bad pieces of that time, minus one.  It is never
negative, and if it vanishes then the field is the field of one step of a path at the times `t`
and `t + 1`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose

variable {s : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col}

/-- The time of a piece. -/
def ptime (s : ℤ) : Piece 2 → ℤ
  | .cell x => tm s x
  | .face x i => tm s x - if i = 0 then 0 else 1

@[simp] theorem ptime_cell (x : Cell 2) : ptime s (.cell x) = tm s x := rfl

@[simp] theorem ptime_zero (x : Cell 2) : ptime s (.face x 0) = tm s x := by
  simp [ptime]

@[simp] theorem ptime_one (x : Cell 2) : ptime s (.face x 1) = tm s x - 1 := by
  simp [ptime]

/-- The additional plaquettes over the piece `p`. -/
noncomputable def pexc (a : Cell 2 → Col) (p : Piece 2) : ℤ :=
  (platesOver a p : ℤ) - flatCount p

/-- The bad pieces of the time `t`. -/
def tpieces (s : ℤ) (a : Cell 2 → Col) (t : ℤ) : Set (Piece 2) :=
  {p | p ∈ bad a ∧ ptime s p = t}

/-- A field with columns which is that of a function `σ` (a path, far away) at all but finitely
many cells. -/
structure NearPath (s : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col) : Prop where
  column : ∀ x, IsColumn (a x)
  finite : {x | a x ≠ diag s σ x}.Finite

theorem pexc_face (x : Cell 2) (i : Fin 2) :
    pexc a (.face x i) = platesOver a (.face x i) := sub_zero _

theorem one_le_pexc (h : NearPath s σ a) {p : Piece 2} (hp : p ∈ bad a) : 1 ≤ pexc a p := by
  cases p with
  | cell x =>
    have h1 : ¬ Regular (a x) := hp
    have h2 := three_le_jumps (h.column x) h1
    have h3 : flatCount (Piece.cell x) = 1 := rfl
    rw [pexc, over_cell, h3]
    omega
  | face x i =>
    have := one_le_over h.column hp
    rw [pexc_face]
    exact_mod_cast this

theorem two_le_pexc_cell (h : NearPath s σ a) {x : Cell 2} (hp : Piece.cell x ∈ bad a) :
    2 ≤ pexc a (.cell x) := by
  have h1 : ¬ Regular (a x) := hp
  have h2 := three_le_jumps (h.column x) h1
  have h3 : flatCount (Piece.cell x) = 1 := rfl
  rw [pexc, over_cell, h3]
  omega

theorem finite_tpieces (h : NearPath s σ a) (t : ℤ) : (tpieces s a t).Finite := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℤ → Cell 2, ∀ u m, c u m = ![u + s + m, m] :=
    ⟨_, fun _ _ ↦ rfl⟩
  have tc : ∀ u m, tm s (c u m) = u := fun u m ↦ by
    rw [hc]
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have mc : ∀ u m, sm (c u m) = u + s + 2 * m + 1 := fun u m ↦ by
    rw [hc]
    simp only [sm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have back : ∀ x u, tm s x = u → x = c u (x 1) := fun x u e ↦ by
    rw [hc]
    conv_lhs => rw [cell_eta x]
    unfold tm at e
    congr 1
    omega
  have c0 : ∀ u m, c u m + dir 0 = c (u + 1) m := fun u m ↦ by
    rw [hc, hc, add_dir_zero]
    congr 1
    ring
  have c1 : ∀ u m, c (u + 1) m + dir 1 = c u (m + 1) := fun u m ↦ by
    rw [hc, hc, add_dir_one]
    congr 1
    ring
  have far : ∀ u, ∃ N : ℤ, ∀ m, (N ≤ m → a (c u m) = flat 0) ∧ (m ≤ -N → a (c u m) = flat 1) := by
    intro u
    have inj : Function.Injective (c u) := fun p q e ↦ by
      have := congrFun e 1
      rw [hc, hc] at this
      simpa using this
    have f : (c u ⁻¹' {x | a x ≠ diag s σ x}).Finite := h.finite.preimage inj.injOn
    obtain ⟨hi, hhi⟩ := f.bddAbove
    obtain ⟨lo, hlo⟩ := f.bddBelow
    refine ⟨|hi| + |lo| + |σ u| + |u| + |s| + 2, fun m ↦ ?_⟩
    have b₁ := abs_le.1 (le_refl |hi|)
    have b₂ := abs_le.1 (le_refl |lo|)
    have b₃ := abs_le.1 (le_refl |σ u|)
    have b₄ := abs_le.1 (le_refl |u|)
    have b₅ := abs_le.1 (le_refl |s|)
    have n₁ := abs_nonneg hi
    have n₂ := abs_nonneg lo
    have n₃ := abs_nonneg (σ u)
    have n₄ := abs_nonneg u
    have n₅ := abs_nonneg s
    have eq : m < lo ∨ hi < m → a (c u m) = diag s σ (c u m) := by
      intro o
      by_contra ne
      have x : m ≤ hi := hhi ne
      have y : lo ≤ m := hlo ne
      omega
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · rw [eq (Or.inr (by omega))]
      change flat (diagH s σ (c u m)) = _
      unfold diagH
      rw [tc, mc, if_pos (by omega)]
    · rw [eq (Or.inl (by omega))]
      change flat (diagH s σ (c u m)) = _
      unfold diagH
      rw [tc, mc, if_neg (by omega)]
  obtain ⟨N, hN⟩ := far t
  obtain ⟨N', hN'⟩ := far (t + 1)
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = |N| + |N'| + 1 := ⟨_, rfl⟩
  have big : (⋃ m ∈ Set.Icc (-M) M, ({Piece.cell (c t m), Piece.face (c t m) 0,
      Piece.face (c (t + 1) m) 1} : Set (Piece 2))).Finite :=
    (Set.finite_Icc _ _).biUnion fun m _ ↦ Set.toFinite _
  refine big.subset fun p hp ↦ Set.mem_iUnion₂.2 ?_
  obtain ⟨hb, ht⟩ := hp
  have b₁ := abs_le.1 (le_refl |N|)
  have b₂ := abs_le.1 (le_refl |N'|)
  have n₁ := abs_nonneg N
  have n₂ := abs_nonneg N'
  cases p with
  | cell x =>
    rw [ptime_cell] at ht
    have ex := back x t ht
    refine ⟨x 1, ?_, by rw [← ex]; exact Set.mem_insert _ _⟩
    rw [Set.mem_Icc]
    by_contra out
    refine hb ?_
    rw [ex]
    rcases le_total 0 (x 1) with sg | sg
    · exact ⟨0, (hN _).1 (by omega)⟩
    · exact ⟨1, (hN _).2 (by omega)⟩
  | face x i =>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [ptime_zero] at ht
      have ex := back x t ht
      refine ⟨x 1, ?_, by rw [← ex]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
      rw [Set.mem_Icc]
      by_contra out
      refine hb ?_
      rw [ex, c0]
      rcases le_total 0 (x 1) with sg | sg
      · rw [(hN _).1 (by omega), (hN' _).1 (by omega)]
      · rw [(hN _).2 (by omega), (hN' _).2 (by omega)]
    · rw [ptime_one] at ht
      have ex := back x (t + 1) (by omega)
      refine ⟨x 1, ?_, by
        rw [← ex]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)⟩
      rw [Set.mem_Icc]
      by_contra out
      refine hb ?_
      rw [ex, c1]
      rcases le_total 0 (x 1) with sg | sg
      · rw [(hN' _).1 (by omega), (hN _).1 (by omega)]
      · rw [(hN' _).2 (by omega), (hN _).2 (by omega)]

/-- **The excess at the time `t`.** -/
noncomputable def texc (s : ℤ) (a : Cell 2 → Col) (t : ℤ) : ℤ :=
  (∑ᶠ p ∈ tpieces s a t, pexc a p) - 1

theorem texc_eq (h : NearPath s σ a) (t : ℤ) :
    texc s a t = (∑ p ∈ (finite_tpieces h t).toFinset, pexc a p) - 1 := by
  rw [texc, finsum_mem_eq_finite_toFinset_sum _ (finite_tpieces h t)]

theorem mem_toFinset_tpieces (h : NearPath s σ a) (t : ℤ) (p : Piece 2) :
    p ∈ (finite_tpieces h t).toFinset ↔ p ∈ bad a ∧ ptime s p = t :=
  (finite_tpieces h t).mem_toFinset

/-- A set of bad pieces of the time `t` carries at most the whole excess of that time. -/
theorem sum_le_texc (h : NearPath s σ a) (t : ℤ) {T : Finset (Piece 2)}
    (hT : ∀ p ∈ T, p ∈ bad a ∧ ptime s p = t) : ∑ p ∈ T, pexc a p ≤ texc s a t + 1 := by
  rw [texc_eq h, sub_add_cancel]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ (mem_toFinset_tpieces h t p).2 (hT p hp)) fun p hp _ ↦ ?_
  exact zero_le_one.trans (one_le_pexc h ((mem_toFinset_tpieces h t p).1 hp).1)

/-- Each time has a bad face. -/
theorem exists_face (h : NearPath s σ a) (t : ℤ) :
    ∃ x i, Piece.face x i ∈ bad a ∧ ptime s (.face x i) = t := by
  obtain ⟨x, hx | hx⟩ := strip_bad h.finite t
  · exact ⟨x, 0, hx.2, by rw [ptime_zero, hx.1]⟩
  · exact ⟨x, 1, hx.2, by rw [ptime_one, hx.1, add_sub_cancel_right]⟩

theorem texc_nonneg (h : NearPath s σ a) (t : ℤ) : 0 ≤ texc s a t := by
  obtain ⟨x, i, hb, ht⟩ := exists_face h t
  have := sum_le_texc h t (T := {Piece.face x i}) fun p hp ↦ by
    rw [Finset.mem_singleton.1 hp]
    exact ⟨hb, ht⟩
  rw [Finset.sum_singleton] at this
  have := one_le_pexc h hb
  omega

/-- A bad cell makes the excess of its time at least `2`. -/
theorem two_le_texc_of_cell (h : NearPath s σ a) {x : Cell 2} (hx : Piece.cell x ∈ bad a) :
    2 ≤ texc s a (tm s x) := by
  obtain ⟨y, i, hb, ht⟩ := exists_face h (tm s x)
  have := sum_le_texc h (tm s x) (T := {Piece.face y i, Piece.cell x}) fun p hp ↦ by
    rcases Finset.mem_insert.1 hp with e | e
    · rw [e]
      exact ⟨hb, ht⟩
    · rw [Finset.mem_singleton.1 e]
      exact ⟨hx, rfl⟩
  rw [Finset.sum_pair (fun e ↦ by cases e)] at this
  have := one_le_pexc h hb
  have := two_le_pexc_cell h hx
  omega

/-! ## Straight times -/

/-- At the time `t` the field is the field of a path which is at `u`. -/
def AtTime (s : ℤ) (a : Cell 2 → Col) (t u : ℤ) : Prop :=
  (u + t + s) % 2 = 0 ∧ ∀ x, tm s x = t → a x = flat (if u < sm x then 0 else 1)

/-- The value at a time is determined by the field. -/
theorem AtTime.unique {t u v : ℤ} (hu : AtTime s a t u) (hv : AtTime s a t v) : u = v := by
  have key : ∀ u v : ℤ, AtTime s a t u → AtTime s a t v → ¬u < v := by
    intro u v hu hv lt
    have pu := hu.1
    have pv := hv.1
    obtain ⟨x, hx⟩ : ∃ x : Cell 2, x = ![(v - 2 + t + s) / 2, (v - 2 - t - s) / 2] := ⟨_, rfl⟩
    have x0 : x 0 = (v - 2 + t + s) / 2 := by rw [hx]; rfl
    have x1 : x 1 = (v - 2 - t - s) / 2 := by rw [hx]; rfl
    have tx : tm s x = t := by
      unfold tm
      rw [x0, x1]
      omega
    have mx : sm x = v - 1 := by
      unfold sm
      rw [x0, x1]
      omega
    have e := facts.flat_inj ((hu.2 x tx).symm.trans (hv.2 x tx))
    rw [mx, if_pos (show u < v - 1 by omega), if_neg (show ¬v < v - 1 by omega)] at e
    exact zero_ne_one e
  exact le_antisymm (not_lt.1 (key v u hv hu)) (not_lt.1 (key u v hu hv))

/-- **A time without excess is straight.** -/
theorem straight_of_texc (h : NearPath s σ a) {t : ℤ} (hz : texc s a t = 0) :
    ∃ u v, (v = u + 1 ∨ v = u - 1) ∧ AtTime s a t u ∧ AtTime s a (t + 1) v := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ → Cell 2, ∀ k, c k = ![t + s + (k + 1) / 2, k / 2] :=
    ⟨_, fun _ ↦ rfl⟩
  have c0 : ∀ k, c k 0 = t + s + (k + 1) / 2 := fun k ↦ by rw [hc]; rfl
  have c1 : ∀ k, c k 1 = k / 2 := fun k ↦ by rw [hc]; rfl
  have tc : ∀ k, tm s (c k) = t + k % 2 := fun k ↦ by
    unfold tm
    rw [c0, c1]
    omega
  have mc : ∀ k, sm (c k) = t + s + k + 1 := fun k ↦ by
    unfold sm
    rw [c0, c1]
    omega
  obtain ⟨d, hd⟩ : ∃ d : ℤ → Fin 2, ∀ k, d k = if k % 2 = 0 then 0 else 1 :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ → Piece 2, ∀ k,
      e k = if k % 2 = 0 then .face (c k) 0 else .face (c k) 1 := ⟨_, fun _ ↦ rfl⟩
  have te : ∀ k, ptime s (e k) = t := fun k ↦ by
    rw [he]
    split_ifs with hk
    · rw [ptime_zero, tc, hk, add_zero]
    · rw [ptime_one, tc]
      omega
  have nxt : ∀ k, (k % 2 = 0 → c (k + 1) = c k + dir 0) ∧
      (¬k % 2 = 0 → c (k + 1) = c k + dir 1) := by
    intro k
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · rw [hc k, add_dir_zero, hc]
      congr 1
      · omega
      · congr 1
        omega
    · rw [hc k, add_dir_one, hc]
      congr 1
      · omega
      · congr 1
        omega
  have ch : ∀ k, a (c k) ≠ a (c (k + 1)) → e k ∈ bad a := by
    intro k ne
    rw [he]
    split_ifs with hk
    · rw [(nxt k).1 hk] at ne
      exact ne
    · rw [(nxt k).2 hk] at ne
      exact ne
  have einj : Function.Injective e := by
    intro p q hpq
    rw [he, he] at hpq
    split_ifs at hpq with hp hq hq
    · have := congrFun (Piece.face.inj hpq).1 1
      rw [c1, c1] at this
      omega
    · exact absurd (Piece.face.inj hpq).2 (by decide)
    · exact absurd (Piece.face.inj hpq).2 (by decide)
    · have := congrFun (Piece.face.inj hpq).1 1
      rw [c1, c1] at this
      omega
  have total : ∀ p q : Piece 2, p ∈ bad a → q ∈ bad a → ptime s p = t → ptime s q = t →
      p = q := by
    intro p q hp hq tp tq
    by_contra ne
    have := sum_le_texc h t (T := {p, q}) fun r hr ↦ by
      rcases Finset.mem_insert.1 hr with er | er
      · rw [er]
        exact ⟨hp, tp⟩
      · rw [Finset.mem_singleton.1 er]
        exact ⟨hq, tq⟩
    rw [Finset.sum_pair ne] at this
    have := one_le_pexc h hp
    have := one_le_pexc h hq
    omega
  -- far from the path the field is that of the path
  have far : ∃ N : ℤ, ∀ k, (N ≤ k → a (c k) = flat 0) ∧ (k ≤ -N → a (c k) = flat 1) := by
    have inj : Function.Injective c := fun p q e ↦ by
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      rw [c0, c0] at e0
      rw [c1, c1] at e1
      omega
    have f : (c ⁻¹' {x | a x ≠ diag s σ x}).Finite := h.finite.preimage inj.injOn
    obtain ⟨hi, hhi⟩ := f.bddAbove
    obtain ⟨lo, hlo⟩ := f.bddBelow
    refine ⟨|hi| + |lo| + |σ t| + |σ (t + 1)| + |t| + |s| + 4, fun k ↦ ?_⟩
    have b₁ := abs_le.1 (le_refl |hi|)
    have b₂ := abs_le.1 (le_refl |lo|)
    have b₃ := abs_le.1 (le_refl |σ t|)
    have b₃' := abs_le.1 (le_refl |σ (t + 1)|)
    have b₄ := abs_le.1 (le_refl |t|)
    have b₅ := abs_le.1 (le_refl |s|)
    have n₁ := abs_nonneg hi
    have n₂ := abs_nonneg lo
    have n₃ := abs_nonneg (σ t)
    have n₃' := abs_nonneg (σ (t + 1))
    have n₄ := abs_nonneg t
    have n₅ := abs_nonneg s
    have eq : k < lo ∨ hi < k → a (c k) = diag s σ (c k) := by
      intro o
      by_contra ne
      have u : k ≤ hi := hhi ne
      have l : lo ≤ k := hlo ne
      omega
    have tt : σ (tm s (c k)) = σ t ∨ σ (tm s (c k)) = σ (t + 1) := by
      rw [tc]
      rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> rw [hk]
      · exact Or.inl (by rw [add_zero])
      · exact Or.inr rfl
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · rw [eq (Or.inr (by omega))]
      change flat (diagH s σ (c k)) = _
      unfold diagH
      rw [mc, if_pos (by omega)]
    · rw [eq (Or.inl (by omega))]
      change flat (diagH s σ (c k)) = _
      unfold diagH
      rw [mc, if_neg (by omega)]
  obtain ⟨N, hN⟩ := far
  obtain ⟨x, i, hx, tx⟩ := exists_face h t
  have ex : ∃ k, a (c k) ≠ a (c (k + 1)) := by
    by_contra none
    push Not at none
    have const : ∀ k, a (c k) = a (c 0) := by
      intro k
      induction k using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [← none, ih]
      | pred n ih =>
        have := none (-(n : ℤ) - 1)
        rw [sub_add_cancel] at this
        rw [this, ih]
    have : flat 0 = flat 1 := by
      rw [← (hN (max N (-N))).1 (le_max_left _ _), ← (hN (min N (-N))).2 (min_le_right _ _),
        const, const (min N (-N))]
    exact zero_ne_one (facts.flat_inj this)
  obtain ⟨k₀, hk₀⟩ := ex
  have only : ∀ k, k ≠ k₀ → a (c k) = a (c (k + 1)) := by
    intro k ne
    by_contra n
    exact ne (einj (total _ _ (ch k n) (ch k₀ hk₀) (te k) (te k₀)))
  have below : ∀ n : ℕ, a (c (k₀ - n)) = a (c k₀) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, sub_zero]
    | succ n ih =>
      have := only (k₀ - (n + 1 : ℕ)) (by omega)
      rw [show k₀ - ((n + 1 : ℕ) : ℤ) + 1 = k₀ - n by push_cast; ring] at this
      rw [this, ih]
  have above : ∀ n : ℕ, a (c (k₀ + 1 + n)) = a (c (k₀ + 1)) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih =>
      have := only (k₀ + 1 + n) (by omega)
      rw [show k₀ + 1 + (n : ℤ) + 1 = k₀ + 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this
      rw [← this, ih]
  have lowv : a (c k₀) = flat 1 := by
    have := (hN (k₀ - (k₀ + N).toNat)).2 (by omega)
    rwa [below] at this
  have highv : a (c (k₀ + 1)) = flat 0 := by
    have := (hN (k₀ + 1 + (N - k₀).toNat)).1 (by omega)
    rwa [above] at this
  have val : ∀ k, a (c k) = flat (if k₀ < k then 0 else 1) := by
    intro k
    split_ifs with hk
    · have := above (k - k₀ - 1).toNat
      rw [show k₀ + 1 + (((k - k₀ - 1).toNat : ℕ) : ℤ) = k by omega] at this
      rw [this, highv]
    · have := below (k₀ - k).toNat
      rw [show k₀ - (((k₀ - k).toNat : ℕ) : ℤ) = k by omega] at this
      rw [this, lowv]
  have cellk : ∀ (x : Cell 2) (j : ℤ), (j = 0 ∨ j = 1) → tm s x = t + j →
      x = c (2 * x 1 + j) := by
    intro x j hj tx
    rw [hc]
    conv_lhs => rw [cell_eta x]
    unfold tm at tx
    congr 1
    · omega
    · congr 1
      omega
  have side : ∀ (j : ℤ), (j = 0 ∨ j = 1) →
      AtTime s a (t + j) (t + s + k₀ + 1 + (k₀ + j + 1) % 2) := by
    intro j hj
    refine ⟨by omega, fun x tx ↦ ?_⟩
    have ex := cellk x j hj tx
    have mx : sm x = t + s + (2 * x 1 + j) + 1 := by
      conv_lhs => rw [ex]
      exact mc _
    conv_lhs => rw [ex]
    rw [val, mx]
    congr 1
    refine if_congr ?_ rfl rfl
    omega
  refine ⟨t + s + k₀ + 1 + (k₀ + 1) % 2, t + s + k₀ + 1 + (k₀ + 1 + 1) % 2, by omega, ?_,
    side 1 (Or.inr rfl)⟩
  have := side 0 (Or.inl rfl)
  rwa [add_zero, add_zero] at this

/-- **A straight time has no excess.** -/
theorem texc_of_straight (h : NearPath s σ a) {t u v : ℤ} (uv : v = u + 1 ∨ v = u - 1)
    (hu : AtTime s a t u) (hv : AtTime s a (t + 1) v) : texc s a t = 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤ → ℤ, ∀ w, τ w = if w ≤ t then u + (t - w) else v + (w - t - 1) :=
    ⟨_, fun _ ↦ rfl⟩
  have tt : τ t = u := by
    rw [hτ, if_pos le_rfl, sub_self, add_zero]
  have tt1 : τ (t + 1) = v := by
    rw [hτ, if_neg (by omega), show t + 1 - t - 1 = 0 by ring, add_zero]
  have path : IsPath τ := by
    intro w
    rw [hτ w, hτ (w + 1)]
    split_ifs <;> omega
  have even : (τ 0 + s) % 2 = 0 := by
    have := hu.1
    rw [hτ]
    split_ifs <;> omega
  have agree : ∀ x, tm s x = t ∨ tm s x = t + 1 → a x = diag s τ x := by
    rintro x (e | e)
    · rw [hu.2 x e]
      change _ = flat (diagH s τ x)
      unfold diagH
      rw [e, tt]
    · rw [hv.2 x e]
      change _ = flat (diagH s τ x)
      unfold diagH
      rw [e, tt1]
  have iff : ∀ p, ptime s p = t → (p ∈ bad a ↔ p ∈ bad (diag s τ)) := by
    intro p hp
    cases p with
    | cell x =>
      rw [ptime_cell] at hp
      change ¬Regular (a x) ↔ ¬Regular (diag s τ x)
      rw [agree x (Or.inl hp)]
    | face x i =>
      change a x ≠ a (x + dir i) ↔ diag s τ x ≠ diag s τ (x + dir i)
      have hx' : x = ![x 0, x 1] := cell_eta x
      have two : (tm s x = t ∨ tm s x = t + 1) ∧
          (tm s (x + dir i) = t ∨ tm s (x + dir i) = t + 1) := by
        fin_cases i
        · change ptime s (.face x 0) = t at hp
          rw [ptime_zero] at hp
          have e' : tm s (x + dir 0) = t + 1 := by
            conv_lhs => rw [hx', add_dir_zero]
            simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
            unfold tm at hp
            omega
          exact ⟨Or.inl hp, Or.inr e'⟩
        · change ptime s (.face x 1) = t at hp
          rw [ptime_one] at hp
          have e' : tm s (x + dir 1) = t := by
            conv_lhs => rw [hx', add_dir_one]
            simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
            unfold tm at hp
            omega
          exact ⟨Or.inr (by omega), Or.inl e'⟩
      rw [agree x two.1, agree _ two.2]
  have single : tpieces s a t = {gam s τ t} := by
    have gt : ptime s (gam s τ t) = t := by
      have w := wpt_eq path even t
      unfold gam
      split_ifs <;> simp only [ptime_zero, ptime_one, tm, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> omega
    ext p
    constructor
    · rintro ⟨hb, hp⟩
      have hd := (iff p hp).1 hb
      rw [bad_diag path even] at hd
      obtain ⟨w, rfl⟩ := hd
      have : ptime s (gam s τ w) = w := by
        have := wpt_eq path even w
        unfold gam
        split_ifs <;> simp only [ptime_zero, ptime_one, tm, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> omega
      rw [this] at hp
      rw [hp]
      exact rfl
    · intro hp
      rw [Set.mem_singleton_iff.1 hp]
      refine ⟨(iff _ gt).2 ?_, gt⟩
      rw [bad_diag path even]
      exact ⟨t, rfl⟩
  have one : pexc a (gam s τ t) = 1 := by
    have mem : gam s τ t ∈ tpieces s a t := by
      rw [single]
      exact rfl
    obtain ⟨x, i, e⟩ : ∃ x i, gam s τ t = .face x i := by
      unfold gam
      split_ifs <;> exact ⟨_, _, rfl⟩
    have hb : Piece.face x i ∈ bad a := e ▸ mem.1
    have hp : ptime s (.face x i) = t := e ▸ mem.2
    have hd := (iff _ hp).1 hb
    have flats : ∀ y, ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ diag s τ y = flat m := fun y ↦ by
      refine ⟨diagH s τ y, ?_, rfl⟩
      unfold diagH
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have two : a x = diag s τ x ∧ a (x + dir i) = diag s τ (x + dir i) := by
      have hx' : x = ![x 0, x 1] := cell_eta x
      fin_cases i
      · change ptime s (.face x 0) = t at hp
        rw [ptime_zero] at hp
        have e' : tm s (x + dir 0) = t + 1 := by
          conv_lhs => rw [hx', add_dir_zero]
          simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
          unfold tm at hp
          omega
        exact ⟨agree x (Or.inl hp), agree _ (Or.inr e')⟩
      · change ptime s (.face x 1) = t at hp
        rw [ptime_one] at hp
        have e' : tm s (x + dir 1) = t := by
          conv_lhs => rw [hx', add_dir_one]
          simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
          unfold tm at hp
          omega
        exact ⟨agree x (Or.inr (by omega)), agree _ (Or.inl e')⟩
    have ne : diag s τ x ≠ diag s τ (x + dir i) := hd
    obtain ⟨m, hm, em⟩ := flats x
    obtain ⟨n, hn, en⟩ := flats (x + dir i)
    have gaps : {z | a x z ≠ a (x + dir i) z} = {0} := by
      rw [two.1, two.2, em, en]
      have mn : m ≠ n := fun c ↦ ne (by rw [em, en, c])
      ext z
      change flat m z ≠ flat n z ↔ z = 0
      unfold flat
      rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
        first | exact absurd rfl mn | (split_ifs <;> omega)
    rw [e, pexc_face, over_face, gaps, Set.ncard_singleton, Nat.cast_one]
  rw [texc, single, finsum_mem_singleton, one, sub_self]

end ColdIsing.Stepped
