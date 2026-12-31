/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Explore

/-!
# What the exploration reveals (Proposition 8.1 of chapter 1)

For delays without ties, every cell near the map is revealed, the labels are right, and the contents
of the cells arrive at their places.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Law ProximityRoutesKPZ.Relabel
open ProximityRoutesKPZ.Cut
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Explore

variable (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ) (S : Sources)
  (c : ℤ × ℤ → Law.Config)

/-- The points of the revealed cells. -/
def seen (R : Finset (ℤ × ℤ)) : Set ℂ := Law.glue fun q => if q ∈ R then c q else none'

/-- The steps of the exploration of the contents `c`. -/
noncomputable def log : ℕ → List ((ℤ × ℤ) × Bool)
  | 0 => []
  | m + 1 => log m ++ [choice E N μ K S (seen c (srcs (log m))) (srcs (log m))]

/-- The step `m`. -/
noncomputable def item (m : ℕ) : (ℤ × ℤ) × Bool :=
  choice E N μ K S (seen c (srcs (log E N μ K S c m))) (srcs (log E N μ K S c m))

/-- The cells revealed before the step `m`. -/
noncomputable def revealed (m : ℕ) : Finset (ℤ × ℤ) := srcs (log E N μ K S c m)

lemma log_succ (m : ℕ) : log E N μ K S c (m + 1) = log E N μ K S c m ++ [item E N μ K S c m] :=
  rfl

lemma log_length : ∀ m, (log E N μ K S c m).length = m
  | 0 => rfl
  | m + 1 => by rw [log_succ, List.length_append, log_length m]; rfl

lemma log_getElem : ∀ (m i : ℕ) (hi : i < (log E N μ K S c m).length),
    (log E N μ K S c m)[i] = item E N μ K S c i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, hi => by
    have len := log_length E N μ K S c m
    simp only [log_succ]
    by_cases h : i < m
    · rw [List.getElem_append_left (by omega)]
      exact log_getElem m i (by omega)
    · have e : i = m := by
        rw [log_length] at hi
        omega
      subst e
      rw [List.getElem_append_right (by omega)]
      simp [len]

lemma revealed_succ (m : ℕ) : revealed E N μ K S c (m + 1)
    = insert (item E N μ K S c m).1 (revealed E N μ K S c m) := by
  ext w
  simp [revealed, srcs, log_succ, or_comm]

lemma revealed_mono {m n : ℕ} (h : m ≤ n) : revealed E N μ K S c m ⊆ revealed E N μ K S c n := by
  induction n, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih =>
    rw [revealed_succ]
    exact ih.trans (Finset.subset_insert _ _)

lemma item_notMem (m : ℕ) : (item E N μ K S c m).1 ∉ revealed E N μ K S c m :=
  choice_notMem E N μ K S _ _

lemma item_mem {m n : ℕ} (h : m < n) : (item E N μ K S c m).1 ∈ revealed E N μ K S c n := by
  refine revealed_mono E N μ K S c h ?_
  rw [revealed_succ]
  exact Finset.mem_insert_self _ _

lemma item_inj {m n : ℕ} (h : (item E N μ K S c m).1 = (item E N μ K S c n).1) : m = n := by
  rcases lt_trichotomy m n with a | a | a
  · exact absurd (h ▸ item_mem E N μ K S c a) (item_notMem E N μ K S c n)
  · exact a
  · exact absurd (h.symm ▸ item_mem E N μ K S c a) (item_notMem E N μ K S c m)

lemma exists_item {w : ℤ × ℤ} {m : ℕ} (h : w ∈ revealed E N μ K S c m) :
    ∃ k, (item E N μ K S c k).1 = w := by
  induction m with
  | zero => exact absurd h (Finset.notMem_empty w)
  | succ m ih =>
    rw [revealed_succ, Finset.mem_insert] at h
    rcases h with h | h
    · exact ⟨m, h.symm⟩
    · exact ih h

/-! ### The exploration as a strategy -/

/-- The contents revealed in the first `m` steps. -/
noncomputable def hist (m : ℕ) : Fin m → Law.Config := fun i => c (item E N μ K S c i).1

lemma glue_cfill (m : ℕ) :
    Law.glue (cfill (log E N μ K S c m) (hist E N μ K S c m))
      = seen c (revealed E N μ K S c m) := by
  refine congrArg Law.glue (funext fun q => ?_)
  unfold cfill hist
  have len : ((log E N μ K S c m).map Prod.fst).length = m := by
    rw [List.length_map, log_length]
  have iff : ((log E N μ K S c m).map Prod.fst).idxOf q < m ↔ q ∈ revealed E N μ K S c m := by
    rw [revealed, srcs, List.mem_toFinset, ← List.idxOf_lt_length_iff, len]
  by_cases h : q ∈ revealed E N μ K S c m
  · rw [dif_pos (iff.2 h), if_pos h]
    refine congrArg c ?_
    have lt : ((log E N μ K S c m).map Prod.fst).idxOf q
        < ((log E N μ K S c m).map Prod.fst).length := len.symm ▸ iff.2 h
    have e := List.getElem_idxOf lt
    rw [List.getElem_map, log_getElem] at e
    exact e
  · rw [dif_neg (mt iff.1 h), if_neg h]

lemma slog_hist : ∀ m, slog E N μ K S m (hist E N μ K S c m) = log E N μ K S c m
  | 0 => rfl
  | m + 1 => by
    have e : (fun i : Fin m => hist E N μ K S c (m + 1) i.castSucc) = hist E N μ K S c m := rfl
    rw [slog, e, slog_hist m, log_succ]
    refine congrArg (fun x => log E N μ K S c m ++ [x]) ?_
    unfold pick item
    rw [glue_cfill]
    rfl

lemma strat_hist (m : ℕ) : strat E N μ K S m (hist E N μ K S c m)
    = ((item E N μ K S c m).1, some (place (item E N μ K S c m))) := by
  have e : pick E N μ K S (slog E N μ K S m (hist E N μ K S c m)) (hist E N μ K S c m)
      = item E N μ K S c m := by
    rw [slog_hist]
    unfold pick item
    rw [glue_cfill]
    rfl
  unfold strat
  rw [e]

lemma trace_strat (m : ℕ) : trace (strat E N μ K S) c m
    = ((item E N μ K S c m).1, some (place (item E N μ K S c m))) := by
  rw [← strat_hist]
  refine trace_eq c m _ _ fun i => ?_
  have e : (fun k => hist E N μ K S c m (Fin.castLE i.isLt.le k)) = hist E N μ K S c i.val := rfl
  rw [e, strat_hist]
  rfl

/-- **The content of a cell arrives at its place** if no earlier cell has the same place. -/
lemma final_item (z : ℤ × ℤ → Law.Config) (m : ℕ)
    (first : ∀ k < m, place (item E N μ K S c k) ≠ place (item E N μ K S c m)) :
    final (strat E N μ K S) c z (place (item E N μ K S c m)) = c (item E N μ K S c m).1 :=
  final_first _ c z (trace_strat E N μ K S c m) fun k hk h => by
    rw [trace_strat] at h
    exact first k hk (Option.some.inj h)

/-- A cell of the second source keeps its place, if the cell below is not of the first source. -/
lemma final_same (z : ℤ × ℤ → Law.Config) {v : ℤ × ℤ} {m : ℕ}
    (h : item E N μ K S c m = (v, false))
    (below : ∀ k, item E N μ K S c k ≠ (v - (0, 1), true)) :
    final (strat E N μ K S) c z v = c v := by
  have pm : place (item E N μ K S c m) = v := by
    rw [h]
    rfl
  have e := final_item E N μ K S c z m fun k hk e => by
    rw [pm] at e
    rcases hk' : item E N μ K S c k with ⟨u, b⟩
    rw [hk'] at e
    cases b
    · have e' : u = v := e
      have : (item E N μ K S c k).1 = (item E N μ K S c m).1 := by rw [hk', h, e']
      exact absurd (item_inj E N μ K S c this) hk.ne
    · have e' : u + (0, 1) = v := e
      exact below k (by rw [hk', ← e', add_sub_cancel_right])
  rw [pm, h] at e
  exact e

/-- A cell of the first source moves up, if the cell above is not of the second source. -/
lemma final_above (z : ℤ × ℤ → Law.Config) {v : ℤ × ℤ} {m : ℕ}
    (h : item E N μ K S c m = (v, true))
    (above : ∀ k, item E N μ K S c k ≠ (v + (0, 1), false)) :
    final (strat E N μ K S) c z (v + (0, 1)) = c v := by
  have pm : place (item E N μ K S c m) = v + (0, 1) := by
    rw [h]
    rfl
  have e := final_item E N μ K S c z m fun k hk e => by
    rw [pm] at e
    rcases hk' : item E N μ K S c k with ⟨u, b⟩
    rw [hk'] at e
    cases b
    · have e' : u = v + (0, 1) := e
      exact above k (by rw [hk', e'])
    · have e' : u + (0, 1) = v + (0, 1) := e
      have : (item E N μ K S c k).1 = (item E N μ K S c m).1 := by
        rw [hk', h]
        exact add_right_cancel e'
      exact absurd (item_inj E N μ K S c this) hk.ne
  rw [pm, h] at e
  exact e

/-! ### The known cells -/

/-- What is assumed of the contents and of the delays. -/
structure Nice : Prop where
  valid : Valid (mapOf E N μ K ∅)
  rule : IsNetworkRule E
  width : 0 < N
  occ : ∀ q, ∃ s : ℕ, 10 ≤ s ∧ Occ (Law.glue c) q s
  conn : Connected (mapOf E N μ K (Law.glue c))
  side₁ : S.o₁.re = 0
  side₂ : S.o₂.re = 0
  tie : ∀ (F F' : Finset (ℤ × ℤ)) (q q' : ℤ × ℤ),
    alpha (mapOf E N μ K (Law.glue c)) F S.o₁ q ≠ ⊤ →
      alpha (mapOf E N μ K (Law.glue c)) F' S.o₂ q' ≠ ⊤ →
        (alpha (mapOf E N μ K (Law.glue c)) F S.o₁ q).toReal
          - (alpha (mapOf E N μ K (Law.glue c)) F' S.o₂ q').toReal ≠ S.c₂ - S.c₁

variable {E N μ K S c}

lemma Nice.valid' (h : Nice E N μ K S c) (V : Set ℂ) : Valid (mapOf E N μ K V) :=
  ⟨h.valid.one_le_μ, h.valid.one_le_K, h.valid.n_nonneg⟩

/-- The scale of a cell. -/
noncomputable def s0 (h : Nice E N μ K S c) (q : ℤ × ℤ) : ℕ :=
  open Classical in Nat.find (h.occ q)

lemma s0_spec (h : Nice E N μ K S c) (q : ℤ × ℤ) :
    10 ≤ s0 h q ∧ Occ (Law.glue c) q (s0 h q) := by
  classical
  exact Nat.find_spec (h.occ q)

lemma s0_le (h : Nice E N μ K S c) {q : ℤ × ℤ} {s : ℕ} (hs : 10 ≤ s)
    (occ : Occ (Law.glue c) q s) : s0 h q ≤ s := by
  classical
  exact Nat.find_min' (h.occ q) ⟨hs, occ⟩

lemma seen_subset (R : Finset (ℤ × ℤ)) : seen c R ⊆ Law.glue c := by
  intro v hv
  change v - corner (tileOf v) ∈ (if tileOf v ∈ R then c (tileOf v) else none').1 at hv
  split at hv
  · exact hv
  · exact absurd hv (notMem_empty _)

lemma seen_agree {R : Finset (ℤ × ℤ)} {q : ℤ × ℤ} {r : ℝ} (h : nbr q r ⊆ R) :
    seen c R ∩ ball (xc q) r = Law.glue c ∩ ball (xc q) r := by
  refine Subset.antisymm (inter_subset_inter_left _ (seen_subset R)) fun v hv => ⟨?_, hv.2⟩
  have m : tileOf v ∈ R := h (tileOf_mem_nbr (mem_ball.1 hv.2))
  change v - corner (tileOf v) ∈ (if tileOf v ∈ R then c (tileOf v) else none').1
  rw [if_pos m]
  exact hv.1

lemma s0_pos (h : Nice E N μ K S c) (q : ℤ × ℤ) : (0 : ℝ) < s0 h q := by
  have : 0 < s0 h q := lt_of_lt_of_le (by norm_num) (s0_spec h q).1
  exact_mod_cast this

lemma seen_occ (h : Nice E N μ K S c) {R : Finset (ℤ × ℤ)} {q : ℤ × ℤ}
    (sub : nbr q (22 * s0 h q) ⊆ R) : Occ (seen c R) q (s0 h q) :=
  (occ_iff_of_agree (s0_pos h q) (seen_agree sub)).2 (s0_spec h q).2

/-- A cell is known when all cells near it, on its scale, are revealed. -/
lemma known_iff (h : Nice E N μ K S c) (R : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    Known (seen c R) R q ↔ nbr q (22 * s0 h q) ⊆ R := by
  constructor
  · rintro ⟨s, s10, occ, sub⟩
    have s00 : (0 : ℝ) < s := by
      have : 0 < s := by omega
      exact_mod_cast this
    have t : Occ (Law.glue c) q s := (occ_iff_of_agree s00 (seen_agree sub)).1 occ
    have le : (s0 h q : ℝ) ≤ s := by exact_mod_cast s0_le h s10 t
    exact (nbr_mono q (by linarith)).trans sub
  · exact fun sub => ⟨_, (s0_spec h q).1, seen_occ h sub, sub⟩

lemma mem_known (h : Nice E N μ K S c) {R : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ known (seen c R) R ↔ nbr q (22 * s0 h q) ⊆ R := by
  classical
  unfold known
  rw [Finset.mem_filter, known_iff h]
  refine ⟨And.right, fun sub => ⟨sub (mem_nbr.2 ?_), sub⟩⟩
  rw [dist_self]
  have := s0_pos h q
  linarith

/-- The edges which meet a known cell are seen. -/
lemma onEdge_known (h : Nice E N μ K S c) {R : Finset (ℤ × ℤ)} {k : ℤ × ℤ}
    (sub : nbr k (22 * s0 h k) ⊆ R) {a b : ℂ} (ha : a ∈ csq k) :
    OnEdge (mapOf E N μ K (seen c R)) a b ↔ OnEdge (mapOf E N μ K (Law.glue c)) a b := by
  have s10 : (10 : ℝ) ≤ s0 h k := by exact_mod_cast (s0_spec h k).1
  have s00 := s0_pos h k
  have ag := seen_agree (c := c) sub
  have occ := seen_occ h sub
  have za := dist_le_of_csq ha
  constructor
  · rintro ⟨x, y, hx, hy, e, pa, pb⟩
    exact ⟨x, y, seen_subset R hx, seen_subset R hy, adj_of_agree h.rule s10 occ ag e pa za,
      pa, pb⟩
  · rintro ⟨x, y, hx, hy, e, pa, pb⟩
    have near := (s0_spec h k).2.near s10 h.rule e pa za
    have inside : ∀ v ∈ Law.glue c, dist v (xc k) ≤ 7 * s0 h k → v ∈ seen c R := by
      intro v hv d
      have m : v ∈ Law.glue c ∩ ball (xc k) (22 * s0 h k) := ⟨hv, mem_ball.2 (by linarith)⟩
      exact (ag.symm ▸ m).1
    exact ⟨x, y, inside x hx near.1, inside y hy near.2,
      adj_of_agree h.rule s10 (s0_spec h k).2 ag.symm e pa za, pa, pb⟩

lemma step_known (h : Nice E N μ K S c) {R : Finset (ℤ × ℤ)} {F : Finset (ℤ × ℤ)}
    (hF : ∀ k ∈ F, nbr k (22 * s0 h k) ⊆ R) {a b : ℂ} (w : (a, b) ∈ within F) :
    (Step (mapOf E N μ K (seen c R)) a b ↔ Step (mapOf E N μ K (Law.glue c)) a b) ∧
      stepCost (mapOf E N μ K (seen c R)) a b = stepCost (mapOf E N μ K (Law.glue c)) a b := by
  obtain ⟨k, hk, ha, -⟩ := mem_within.1 w
  have e := onEdge_known h (hF k hk) (b := b) ha
  refine ⟨and_congr Iff.rfl (and_congr Iff.rfl (or_congr e Iff.rfl)), ?_⟩
  by_cases c' : OnEdge (mapOf E N μ K (Law.glue c)) a b
  · unfold stepCost
    rw [if_pos (e.2 c'), if_pos c']
    rfl
  · unfold stepCost
    rw [if_neg (mt e.1 c'), if_neg c']
    rfl

lemma alpha_known (h : Nice E N μ K S c) {R : Finset (ℤ × ℤ)} {F : Finset (ℤ × ℤ)}
    (hF : ∀ k ∈ F, nbr k (22 * s0 h k) ⊆ R) (o : ℂ) (q : ℤ × ℤ) :
    alpha (mapOf E N μ K (seen c R)) F o q = alpha (mapOf E N μ K (Law.glue c)) F o q := by
  have key : ∀ (b : ℂ) (l : List ℂ), l.IsChain (fun a c => (a, c) ∈ within F) →
      (l.IsChain (Step (mapOf E N μ K (seen c R)))
        ↔ l.IsChain (Step (mapOf E N μ K (Law.glue c)))) ∧
      cost (mapOf E N μ K (seen c R)) l = cost (mapOf E N μ K (Law.glue c)) l := by
    intro b l
    induction l with
    | nil => exact fun _ => ⟨by simp, rfl⟩
    | cons x l ih =>
      cases l with
      | nil => exact fun _ => ⟨by simp, rfl⟩
      | cons y l =>
        intro w
        rw [List.isChain_cons_cons] at w
        obtain ⟨i1, i2⟩ := ih w.2
        obtain ⟨s1, s2⟩ := step_known h hF w.1
        refine ⟨?_, ?_⟩
        · rw [List.isChain_cons_cons, List.isChain_cons_cons, s1, i1]
        · simp only [cost]
          rw [s2, i2]
  have iff : ∀ s : ℚ, WithinT (mapOf E N μ K (seen c R)) (within F) (endIn q) o 0 s
      ↔ WithinT (mapOf E N μ K (Law.glue c)) (within F) (endIn q) o 0 s := by
    intro s
    refine exists_congr fun b => and_congr Iff.rfl (exists_congr fun l => ?_)
    constructor
    · rintro ⟨w, ch, le⟩
      obtain ⟨k1, k2⟩ := key b l ch
      exact ⟨⟨k1.1 w.chain, w.head, w.last⟩, ch, k2 ▸ le⟩
    · rintro ⟨w, ch, le⟩
      obtain ⟨k1, k2⟩ := key b l ch
      exact ⟨⟨k1.2 w.chain, w.head, w.last⟩, ch, k2.symm ▸ le⟩
  unfold alpha
  simp only [iff]

/-! ### Leaving the known cells -/

/-- **A walk which ends in an unknown cell enters an unknown cell through the known ones.** -/
lemma exit_known {M : Map} (hv : Valid M) (F : Finset (ℤ × ℤ)) (q : ℤ × ℤ) (q0 : 0 ≤ q.1)
    (qN : q.1 < N) (qF : q ∉ F) : ∀ (l : List ℂ) (o y : ℂ), Walk M o y l →
      l.IsChain (Fine N) → y ∈ csq q → ∃ q1 : ℤ × ℤ, (0 ≤ q1.1 ∧ q1.1 < N ∧ q1 ∉ F) ∧
        ∃ z ∈ csq q1, ∃ l', Walk M o z l' ∧ (l'.IsChain fun a b => (a, b) ∈ within F) ∧
          cost M l' ≤ cost M l
  | [], o, _, w, _, _ => absurd w.head (by simp)
  | [a], o, y, w, _, hy => by
    have h1 := w.head
    have h2 := w.last
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    refine ⟨q, ⟨q0, qN, qF⟩, y, hy, [a], w, List.isChain_singleton _, le_rfl⟩
  | a :: b :: r, o, y, w, fine, hy => by
    have hx := w.head
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    have c1 := List.isChain_cons_cons.1 w.chain
    have f1 := List.isChain_cons_cons.1 fine
    obtain ⟨k, k0, kN, ak, bk⟩ := f1.1
    by_cases kF : k ∈ F
    swap
    · refine ⟨k, ⟨k0, kN, kF⟩, a, ak, [a], ⟨List.isChain_singleton _, rfl, rfl⟩,
        List.isChain_singleton _, ?_⟩
      exact cost_nonneg hv _
    have wr : Walk M b y (b :: r) := ⟨c1.2, rfl, by simpa using w.last⟩
    obtain ⟨q1, h1, z, hz, l', w', ch, le⟩ :=
      exit_known hv F q q0 qN qF (b :: r) b y wr f1.2 hy
    obtain ⟨t, rfl⟩ : ∃ t, l' = b :: t := by
      rcases l' with _ | ⟨x, t⟩
      · exact absurd w'.head (by simp)
      · have := w'.head
        simp only [List.head?_cons, Option.some.injEq] at this
        exact ⟨t, by rw [this]⟩
    refine ⟨q1, h1, z, hz, a :: b :: t,
      ⟨List.isChain_cons_cons.2 ⟨c1.1, w'.chain⟩, rfl, by simpa using w'.last⟩,
      List.isChain_cons_cons.2 ⟨mem_within.2 ⟨k, kF, ak, bk⟩, ch⟩, ?_⟩
    simp only [cost] at le ⊢
    exact add_le_add le_rfl le

lemma exit_known' {M : Map} (hv : Valid M) (hN : 0 < N) (hn : M.n = N) (F : Finset (ℤ × ℤ))
    {q : ℤ × ℤ} (q0 : 0 ≤ q.1) (qN : q.1 < N) (qF : q ∉ F) {l : List ℂ} {o y : ℂ}
    (w : Walk M o y l) (hy : y ∈ csq q) :
    ∃ q1 : ℤ × ℤ, (0 ≤ q1.1 ∧ q1.1 < N ∧ q1 ∉ F) ∧
      alpha M F o q1 ≤ ENNReal.ofReal (cost M l) := by
  obtain ⟨l1, w1, c1, f1⟩ := refine_walk hv hN hn l o y w
  obtain ⟨q1, h1, z, hz, l', w', ch, le⟩ := exit_known hv F q q0 qN qF l1 o y w1 f1 hy
  exact ⟨q1, h1, (alpha_le hv w' ch hz).trans (ENNReal.ofReal_le_ofReal (le.trans c1))⟩

/-- A cell which is reached through known cells is near them or near the source. -/
lemma reach {M : Map} {F : Finset (ℤ × ℤ)} {o : ℂ} {q : ℤ × ℤ} (h : alpha M F o q ≠ ⊤) :
    q ∈ (F.biUnion fun k => nbr k 2) ∪ nbr (tileOf o) 2 := by
  obtain ⟨b, hb, l, w, ch, -⟩ := exists_of_alpha_lt (lt_top_iff_ne_top.2 h)
  have near : ∀ k : ℤ × ℤ, b ∈ csq k → q ∈ nbr k 2 := by
    intro k bk
    rw [mem_nbr]
    have h1 := dist_le_of_csq hb
    have h2 := dist_le_of_csq bk
    have := dist_triangle (xc q) b (xc k)
    rw [dist_comm (xc q) b] at this
    linarith
  rw [Finset.mem_union, Finset.mem_biUnion]
  rcases l with _ | ⟨x, l⟩
  · exact absurd w.head (by simp)
  rcases List.eq_nil_or_concat l with rfl | ⟨r, y, rfl⟩
  · have h1 := w.head
    have h2 := w.last
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    have e : o = b := h1.symm.trans h2
    exact Or.inr (near _ (e ▸ tile_subset_csq (tileOf o) rfl))
  · have last := w.last
    rw [List.concat_eq_append, ← List.cons_append, List.getLast?_concat] at last
    cases last
    rw [List.concat_eq_append, ← List.cons_append] at ch
    obtain ⟨u, hu⟩ : ∃ u, (x :: r).getLast? = some u :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    have s := (List.isChain_append.1 ch).2.2 u hu b rfl
    obtain ⟨k, hk, -, bk⟩ := mem_within.1 s
    exact Or.inl ⟨k, hk, near k bk⟩

/-! ### The unknown cell which is reached first -/

lemma timeA_eq (h : Nice E N μ K S c) (R : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    timeA E N μ K S (seen c R) R q
      = alpha (mapOf E N μ K (Law.glue c)) (known (seen c R) R) S.o₁ q + lag₁ S := by
  unfold timeA
  rw [alpha_known h fun k hk => (mem_known h).1 hk]

lemma timeB_eq (h : Nice E N μ K S c) (R : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    timeB E N μ K S (seen c R) R q
      = alpha (mapOf E N μ K (Law.glue c)) (known (seen c R) R) S.o₂ q + lag₂ S := by
  unfold timeB
  rw [alpha_known h fun k hk => (mem_known h).1 hk]

lemma onMap_side (h : Nice E N μ K S c) {o : ℂ} (ho : o.re = 0) :
    OnMap (mapOf E N μ K (Law.glue c)) o :=
  ⟨⟨ho.ge, ho.le.trans h.valid.n_nonneg⟩, Or.inr (Or.inl ho)⟩

lemma exists_best (h : Nice E N μ K S c) (R : Finset (ℤ × ℤ)) :
    ∃ q, Best E N μ K S (seen c R) R q := by
  classical
  set F := known (seen c R) R with hF
  set M := mapOf E N μ K (Law.glue c) with hM
  have hv : Valid M := h.valid' _
  -- some unknown cell is reached
  have some : ∃ q, Unknown N (seen c R) R q ∧ val E N μ K S (seen c R) R q ≠ ⊤ := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, ∀ k ∈ F, k.2 < t := by
      obtain ⟨t, ht⟩ := (F.image Prod.snd).exists_le
      exact ⟨t + 1, fun k hk => lt_of_le_of_lt (ht _ (Finset.mem_image_of_mem _ hk))
        (lt_add_one _)⟩
    have far : ((0 : ℤ), t) ∉ F := fun c' => lt_irrefl _ (ht _ c')
    set y : ℂ := ⟨0, (t : ℝ) + 1 / 2⟩ with hy
    have yq : y ∈ csq (0, t) := by
      refine ⟨by simp [hy], by simp [hy], ?_, ?_⟩
      · change (t : ℝ) ≤ (t : ℝ) + 1 / 2
        linarith
      · change (t : ℝ) + 1 / 2 ≤ (t : ℝ) + 1
        linarith
    obtain ⟨l, hl⟩ := h.conn S.o₁ y (onMap_side h h.side₁) (onMap_side h (o := y) rfl)
    have N0 : (0 : ℤ) < N := by exact_mod_cast h.width
    obtain ⟨q1, ⟨a, b, d⟩, le⟩ := exit_known' (N := N) hv h.width rfl F (q := (0, t)) le_rfl N0
      far hl yq
    refine ⟨q1, ⟨a, b, d⟩, ne_top_of_le_ne_top ?_ (min_le_left _ _)⟩
    rw [timeA_eq h]
    exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.ofReal_ne_top⟩
  set Z := (((F.biUnion fun k => nbr k 2) ∪ nbr (tileOf S.o₁) 2) ∪
      ((F.biUnion fun k => nbr k 2) ∪ nbr (tileOf S.o₂) 2)).filter
    fun q => Unknown N (seen c R) R q ∧ val E N μ K S (seen c R) R q ≠ ⊤ with hZ
  have mem : ∀ q, Unknown N (seen c R) R q → val E N μ K S (seen c R) R q ≠ ⊤ → q ∈ Z := by
    intro q u t
    refine Finset.mem_filter.2 ⟨Finset.mem_union.2 ?_, u, t⟩
    by_cases a : timeA E N μ K S (seen c R) R q = ⊤
    · have b : timeB E N μ K S (seen c R) R q ≠ ⊤ := fun b => t (by rw [val, a, b, min_self])
      rw [timeB_eq h] at b
      exact Or.inr (reach (ENNReal.add_ne_top.1 b).1)
    · rw [timeA_eq h] at a
      exact Or.inl (reach (ENNReal.add_ne_top.1 a).1)
  obtain ⟨q1, u1, t1⟩ := some
  obtain ⟨q, hq, low⟩ := Z.exists_min_image
    (fun q => toLex (val E N μ K S (seen c R) R q, Encodable.encode q)) ⟨q1, mem q1 u1 t1⟩
  obtain ⟨-, u, t⟩ := Finset.mem_filter.1 hq
  refine ⟨q, u, t, fun q' u' => ?_⟩
  by_cases t' : val E N μ K S (seen c R) R q' = ⊤
  · exact Or.inl (t' ▸ lt_top_iff_ne_top.2 t)
  exact Prod.Lex.toLex_le_toLex.1 (low q' (mem q' u' t'))

/-- **The type of a cell which is reached first.** -/
lemma strict (h : Nice E N μ K S c) (F : Finset (ℤ × ℤ)) {o o' : ℂ} (os : o.re = 0)
    (os' : o'.re = 0) (t t' : ℝ≥0∞) (tt : t' ≠ ⊤) {q : ℤ × ℤ} (q0 : 0 ≤ q.1) (qN : q.1 < N)
    (qF : q ∉ F) (fin : alpha (mapOf E N μ K (Law.glue c)) F o q + t ≠ ⊤)
    (low : ∀ q1 : ℤ × ℤ, 0 ≤ q1.1 → q1.1 < N → q1 ∉ F →
      alpha (mapOf E N μ K (Law.glue c)) F o q + t
          ≤ alpha (mapOf E N μ K (Law.glue c)) F o' q1 + t' ∧
        alpha (mapOf E N μ K (Law.glue c)) F o q + t
          ≠ alpha (mapOf E N μ K (Law.glue c)) F o' q1 + t') :
    ∃ y ∈ csq q, OnMap (mapOf E N μ K (Law.glue c)) y ∧
      ENNReal.ofReal (d (mapOf E N μ K (Law.glue c)) o y) + t
        < ENNReal.ofReal (d (mapOf E N μ K (Law.glue c)) o' y) + t' := by
  classical
  set M := mapOf E N μ K (Law.glue c) with hM
  have hv : Valid M := h.valid' _
  set a := alpha M F o q + t with ha
  -- the other source reaches every unknown cell later, by a definite amount
  set G := (((F.biUnion fun k => nbr k 2) ∪ nbr (tileOf o') 2)).filter
    fun q1 => (0 ≤ q1.1 ∧ q1.1 < N ∧ q1 ∉ F) ∧ alpha M F o' q1 + t' ≠ ⊤ with hG
  set m := G.inf fun q1 => alpha M F o' q1 + t' with hm
  have am : a < m := by
    rw [hm, Finset.lt_inf_iff (lt_top_iff_ne_top.2 fin)]
    intro q1 hq1
    obtain ⟨-, ⟨a1, a2, a3⟩, -⟩ := Finset.mem_filter.1 hq1
    exact lt_of_le_of_ne (low q1 a1 a2 a3).1 (low q1 a1 a2 a3).2
  have later : ∀ q1 : ℤ × ℤ, 0 ≤ q1.1 → q1.1 < N → q1 ∉ F → m ≤ alpha M F o' q1 + t' := by
    intro q1 a1 a2 a3
    by_cases e : alpha M F o' q1 + t' = ⊤
    · exact e ▸ le_top
    exact Finset.inf_le (Finset.mem_filter.2
      ⟨reach (ENNReal.add_ne_top.1 e).1, ⟨a1, a2, a3⟩, e⟩)
  have at_t : t ≠ ⊤ := (ENNReal.add_ne_top.1 fin).2
  have lt : alpha M F o q < m - t := ENNReal.lt_sub_iff_add_lt.2 am
  obtain ⟨y, hy, l, w, ch, hl⟩ := exists_of_alpha_lt lt
  have my : OnMap M y := onMap_of_walk w.reverse (onMap_side h os)
  refine ⟨y, hy, my, ?_⟩
  have up : ENNReal.ofReal (d M o y) + t < m :=
    (add_le_add (ENNReal.ofReal_le_ofReal (d_le_cost hv w)) le_rfl).trans_lt
      (ENNReal.lt_sub_iff_add_lt.1 hl)
  refine up.trans_le ?_
  have walks : ∀ l, Walk M o' y l → m ≤ ENNReal.ofReal (cost M l) + t' := by
    intro l hl
    obtain ⟨q1, ⟨a1, a2, a3⟩, le⟩ := exit_known' (N := N) hv h.width rfl F q0 qN qF hl hy
    exact (later q1 a1 a2 a3).trans (add_le_add le le_rfl)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨l, hl, lt⟩ := exists_walk_lt (h.conn o' y (onMap_side h os') my) hε'
  refine (walks l hl).trans ?_
  have le : ENNReal.ofReal (cost M l) ≤ ENNReal.ofReal (d M o' y) + ε := by
    refine (ENNReal.ofReal_le_ofReal lt.le).trans ?_
    rw [ENNReal.ofReal_add (d_nonneg hv _ _) hε'.le, ENNReal.ofReal_coe_nnreal]
  calc ENNReal.ofReal (cost M l) + t' ≤ ENNReal.ofReal (d M o' y) + ε + t' :=
        add_le_add le le_rfl
    _ = ENNReal.ofReal (d M o' y) + t' + ε := by rw [add_right_comm]

lemma lag_lt (h : Valid (mapOf E N μ K ∅)) (x y : ℂ) (V : Set ℂ)
    (lt : ENNReal.ofReal (d (mapOf E N μ K V) S.o₁ x) + lag₁ S
      < ENNReal.ofReal (d (mapOf E N μ K V) S.o₂ y) + lag₂ S) :
    d (mapOf E N μ K V) S.o₁ x + S.c₁ < d (mapOf E N μ K V) S.o₂ y + S.c₂ := by
  have hv : Valid (mapOf E N μ K V) := ⟨h.one_le_μ, h.one_le_K, h.n_nonneg⟩
  have a := d_nonneg hv S.o₁ x
  have b := d_nonneg hv S.o₂ y
  unfold lag₁ lag₂ at lt
  rw [← ENNReal.ofReal_add a (le_max_right _ _), ← ENNReal.ofReal_add b (le_max_right _ _),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg a (le_max_right _ _))] at lt
  have e : max (S.c₁ - S.c₂) 0 - max (S.c₂ - S.c₁) 0 = S.c₁ - S.c₂ := by
    rcases le_total S.c₁ S.c₂ with c' | c'
    · rw [max_eq_right (sub_nonpos.2 c'), max_eq_left (sub_nonneg.2 c')]
      ring
    · rw [max_eq_left (sub_nonneg.2 c'), max_eq_right (sub_nonpos.2 c'), sub_zero]
  linarith

lemma lag_lt' (h : Valid (mapOf E N μ K ∅)) (x y : ℂ) (V : Set ℂ)
    (lt : ENNReal.ofReal (d (mapOf E N μ K V) S.o₂ y) + lag₂ S
      < ENNReal.ofReal (d (mapOf E N μ K V) S.o₁ x) + lag₁ S) :
    d (mapOf E N μ K V) S.o₂ y + S.c₂ < d (mapOf E N μ K V) S.o₁ x + S.c₁ :=
  lag_lt (S := S.swap) h y x V lt

/-- **The labels are right.** -/
lemma labelled (h : Nice E N μ K S c) (m : ℕ) :
    ∃ q : ℤ × ℤ, 0 ≤ q.1 ∧ q.1 < N ∧ (item E N μ K S c m).1 ∈ nbr q (22 * s0 h q) ∧
      ∃ y ∈ csq q, OnMap (mapOf E N μ K (Law.glue c)) y ∧
        (((item E N μ K S c m).2 = true ∧
            d (mapOf E N μ K (Law.glue c)) S.o₁ y + S.c₁
              < d (mapOf E N μ K (Law.glue c)) S.o₂ y + S.c₂) ∨
          ((item E N μ K S c m).2 = false ∧
            d (mapOf E N μ K (Law.glue c)) S.o₂ y + S.c₂
              < d (mapOf E N μ K (Law.glue c)) S.o₁ y + S.c₁)) := by
  classical
  set R := revealed E N μ K S c m with hR
  obtain ⟨q, best⟩ := exists_best h R
  have it : item E N μ K S c m = (near R q, decide
      (timeA E N μ K S (seen c R) R q ≤ timeB E N μ K S (seen c R) R q)) := by
    refine (choice_of_best E N μ K S best).trans (Prod.ext rfl ?_)
    exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff])
  obtain ⟨⟨q0, qN, qk⟩, fin, low⟩ := best
  have nsub : ¬ nbr q (22 * s0 h q) ⊆ R := fun c' => qk ((mem_known h).2 c')
  obtain ⟨w, hw, wR⟩ := Finset.not_subset.1 nsub
  have nm : near R q ∈ nbr q (22 * s0 h q) := by
    rw [mem_nbr] at hw ⊢
    exact (near_le wR).trans_lt hw
  refine ⟨q, q0, qN, it ▸ nm, ?_⟩
  set F := known (seen c R) R with hF
  set M := mapOf E N μ K (Law.glue c) with hM
  have minv : ∀ q1 : ℤ × ℤ, 0 ≤ q1.1 → q1.1 < N → q1 ∉ F →
      val E N μ K S (seen c R) R q ≤ val E N μ K S (seen c R) R q1 := by
    intro q1 a1 a2 a3
    rcases low q1 ⟨a1, a2, a3⟩ with c' | ⟨c', -⟩
    exacts [c'.le, c'.le]
  have ne : ∀ q1 q2 : ℤ × ℤ, alpha M F S.o₁ q1 + lag₁ S ≠ ⊤ →
      alpha M F S.o₁ q1 + lag₁ S ≠ alpha M F S.o₂ q2 + lag₂ S := by
    intro q1 q2 f e
    have f2 : alpha M F S.o₂ q2 + lag₂ S ≠ ⊤ := e ▸ f
    have a1 := (ENNReal.add_ne_top.1 f).1
    have a2 := (ENNReal.add_ne_top.1 f2).1
    refine h.tie F F q1 q2 a1 a2 ?_
    have e' := congrArg ENNReal.toReal e
    unfold lag₁ lag₂ at e'
    rw [ENNReal.toReal_add a1 ENNReal.ofReal_ne_top, ENNReal.toReal_add a2 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)] at e'
    have d : max (S.c₁ - S.c₂) 0 - max (S.c₂ - S.c₁) 0 = S.c₁ - S.c₂ := by
      rcases le_total S.c₁ S.c₂ with c' | c'
      · rw [max_eq_right (sub_nonpos.2 c'), max_eq_left (sub_nonneg.2 c')]
        ring
      · rw [max_eq_left (sub_nonneg.2 c'), max_eq_right (sub_nonpos.2 c'), sub_zero]
    linarith
  have eA : ∀ q1, timeA E N μ K S (seen c R) R q1 = alpha M F S.o₁ q1 + lag₁ S :=
    fun q1 => timeA_eq h R q1
  have eB : ∀ q1, timeB E N μ K S (seen c R) R q1 = alpha M F S.o₂ q1 + lag₂ S :=
    fun q1 => timeB_eq h R q1
  by_cases ab : timeA E N μ K S (seen c R) R q ≤ timeB E N μ K S (seen c R) R q
  · have va : val E N μ K S (seen c R) R q = alpha M F S.o₁ q + lag₁ S :=
      (min_eq_left ab).trans (eA q)
    have f : alpha M F S.o₁ q + lag₁ S ≠ ⊤ := va ▸ fin
    obtain ⟨y, hy, my, lt⟩ := strict h F h.side₁ h.side₂ (lag₁ S) (lag₂ S) ENNReal.ofReal_ne_top
      q0 qN qk f fun q1 a1 a2 a3 => by
        refine ⟨?_, ne q q1 f⟩
        rw [← va, ← eB]
        exact (minv q1 a1 a2 a3).trans (min_le_right _ _)
    refine ⟨y, hy, my, Or.inl ⟨?_, lag_lt h.valid _ _ _ lt⟩⟩
    rw [it]
    exact decide_eq_true ab
  · have ba := (not_le.1 ab).le
    have vb : val E N μ K S (seen c R) R q = alpha M F S.o₂ q + lag₂ S :=
      (min_eq_right ba).trans (eB q)
    have f : alpha M F S.o₂ q + lag₂ S ≠ ⊤ := vb ▸ fin
    obtain ⟨y, hy, my, lt⟩ := strict h F h.side₂ h.side₁ (lag₂ S) (lag₁ S) ENNReal.ofReal_ne_top
      q0 qN qk f fun q1 a1 a2 a3 => by
        have le : alpha M F S.o₂ q + lag₂ S ≤ alpha M F S.o₁ q1 + lag₁ S := by
          rw [← vb, ← eA]
          exact (minv q1 a1 a2 a3).trans (min_le_left _ _)
        exact ⟨le, fun e => ne q1 q (e ▸ f) e.symm⟩
    refine ⟨y, hy, my, Or.inr ⟨?_, lag_lt' h.valid _ _ _ lt⟩⟩
    rw [it]
    exact decide_eq_false ab

/-- **Every cell near the map is known after finitely many steps.** -/
lemma eventually_known (h : Nice E N μ K S c) {q : ℤ × ℤ} (q0 : 0 ≤ q.1) (qN : q.1 < N)
    {y : ℂ} (hy : y ∈ csq q) (my : OnMap (mapOf E N μ K (Law.glue c)) y) :
    ∃ m, nbr q (22 * s0 h q) ⊆ revealed E N μ K S c m := by
  classical
  by_contra never
  rw [not_exists] at never
  set M := mapOf E N μ K (Law.glue c) with hM
  have hv : Valid M := h.valid' _
  have μ0 : 0 < M.μ := lt_of_lt_of_le one_pos hv.one_le_μ
  obtain ⟨l, hl⟩ := h.conn S.o₁ y (onMap_side h h.side₁) my
  set T : ℝ≥0∞ := ENNReal.ofReal (cost M l) + lag₁ S with hT
  have Tt : T ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  set D : ℝ := M.μ * (T.toReal + 1) with hD
  set Z := nbr (tileOf S.o₁) (D + 3) ∪ nbr (tileOf S.o₂) (D + 3) with hZ
  have chosen : ∀ m, (item E N μ K S c m).1 ∈ Z.biUnion fun z => nbr z (22 * s0 h z) := by
    intro m
    set R := revealed E N μ K S c m with hR
    set F := known (seen c R) R with hF
    obtain ⟨z, best⟩ := exists_best h R
    have it : (item E N μ K S c m).1 = near R z :=
      congrArg Prod.fst (choice_of_best E N μ K S best)
    obtain ⟨⟨-, -, zk⟩, -, low⟩ := best
    have nsub : ¬ nbr z (22 * s0 h z) ⊆ R := fun c' => zk ((mem_known h).2 c')
    obtain ⟨w, hw, wR⟩ := Finset.not_subset.1 nsub
    have nm : near R z ∈ nbr z (22 * s0 h z) := by
      rw [mem_nbr] at hw ⊢
      exact (near_le wR).trans_lt hw
    have qF : q ∉ F := fun c' => never m ((mem_known h).1 c')
    obtain ⟨q1, ⟨a1, a2, a3⟩, le⟩ := exit_known' (N := N) hv h.width rfl F q0 qN qF hl hy
    have zT : val E N μ K S (seen c R) R z ≤ T := by
      have le1 : val E N μ K S (seen c R) R q1 ≤ T := by
        refine (min_le_left _ _).trans ?_
        rw [timeA_eq h]
        exact add_le_add le le_rfl
      rcases low q1 ⟨a1, a2, a3⟩ with c' | ⟨c', -⟩
      exacts [c'.le.trans le1, c'.le.trans le1]
    have src : ∀ o : ℂ, alpha M F o z ≤ T → z ∈ nbr (tileOf o) (D + 3) := by
      intro o le
      have lt : alpha M F o z < T + 1 :=
        le.trans_lt (ENNReal.lt_add_right Tt one_ne_zero)
      obtain ⟨b, hb, l', w', -, hc⟩ := exists_of_alpha_lt lt
      have c1 : cost M l' < T.toReal + 1 := by
        have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.2 ⟨Tt, ENNReal.one_ne_top⟩)).2 hc
        rwa [ENNReal.toReal_ofReal (cost_nonneg hv _), ENNReal.toReal_add Tt ENNReal.one_ne_top,
          ENNReal.toReal_one] at this
      have c2 := dist_le_cost hv l' o b w'.head w'.last
      have c3 : dist o b ≤ D := by
        have := (div_le_iff₀ μ0).1 (c2.trans c1.le)
        linarith [mul_comm M.μ (T.toReal + 1)]
      rw [mem_nbr]
      have h1 := dist_le_of_csq hb
      have h2 := dist_le_of_csq (tile_subset_csq (tileOf o) rfl)
      have := dist_triangle4 (xc z) b o (xc (tileOf o))
      rw [dist_comm (xc z) b, dist_comm b o] at this
      linarith
    have zZ : z ∈ Z := by
      rw [hZ, Finset.mem_union]
      rcases min_le_iff.1 zT with a | a
      · rw [timeA_eq h] at a
        exact Or.inl (src _ (le_self_add.trans a))
      · rw [timeB_eq h] at a
        exact Or.inr (src _ (le_self_add.trans a))
    rw [it]
    exact Finset.mem_biUnion.2 ⟨z, zZ, nm⟩
  have inj : Function.Injective fun m => (item E N μ K S c m).1 :=
    fun a b e => item_inj E N μ K S c e
  refine (infinite_range_of_injective inj) (Set.Finite.subset
    (Z.biUnion fun z => nbr z (22 * s0 h z)).finite_toSet ?_)
  rintro _ ⟨m, rfl⟩
  exact chosen m

end Explore
end ProximityRoutesKPZ
