/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.LocalErrors

/-!
# Chapter 2, §1: the event `N_a(x)`

`Full`: there are vertices everywhere in a disc of radius about `C a`. `Joined`: two vertices of the
disc of radius `B a` are joined inside the disc of radius `C a / 2` by a route of linear cost. Both
are decided by the points within `C a` of the centre, and they fail with probability at most
`D a ^ 4 exp (-c a)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear ProximityRoutesKPZ.Good
  ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V V' : Set ℂ} {x : ℂ} {a B C K : ℝ}

/-- Every square of side `a / 300` which meets the disc holds a vertex. -/
def Full (V : Set ℂ) (x : ℂ) (a C : ℝ) : Prop :=
  ∀ w ∈ ball x ((C - 1 / 100) * a), ∃ v ∈ V, idx (a / 300) (v - x) = idx (a / 300) (w - x)

/-- Vertices near `x` are joined near `x` at linear cost. -/
def Joined (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (x : ℂ) (a B C K : ℝ) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, dist u x ≤ B * a → dist v x ≤ B * a →
    ∃ l, Connects E V {u} {v} l ∧ (∀ w ∈ l, dist w x ≤ C * a / 2) ∧
      pathLength l ≤ K * (dist u v + a)

/-- The event `N_a(x)`. -/
def Nev (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (x : ℂ) (a B C K : ℝ) : Prop :=
  Full V x a C ∧ Joined E V x a B C K

lemma Full.near (h : Full V x a C) (ha : 0 < a) {c : ℂ} (hc : dist c x < (C - 1 / 100) * a) :
    ∃ v ∈ V, dist v c < a / 200 := by
  obtain ⟨v, hv, e⟩ := h c (mem_ball.2 hc)
  have := dist_of_idx_eq (show 0 < a / 300 by positivity) e
  exact ⟨v, hv, by linarith⟩

/-! ### Locality -/

lemma full_of_agree (ha : 0 < a) (hC : 1 ≤ C) (e : V ∩ ball x (C * a) = V' ∩ ball x (C * a))
    (h : Full V x a C) : Full V' x a C := by
  intro w hw
  obtain ⟨v, hv, ev⟩ := h w hw
  have hd : dist v w < 3 / 2 * (a / 300) := dist_of_idx_eq (by positivity) ev
  have : v ∈ V ∩ ball x (C * a) := by
    refine ⟨hv, mem_ball.2 ?_⟩
    have := dist_triangle v w x
    have := mem_ball.1 hw
    linarith
  rw [e] at this
  exact ⟨v, this.1, ev⟩

lemma ball_subset_region {S : Set ℂ} (hS : IsTemplate S) {u v : ℂ} (huv : u ≠ v) :
    ball ((u + v) / 2) (dist u v / 2) ⊆ region S u v := by
  intro w hw
  have h0 : (v - u) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 huv.symm) two_ne_zero
  refine ⟨(w - (u + v) / 2) / ((v - u) / 2), hS.disc_subset ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h0), ← dist_eq_norm, norm_div,
      ← dist_eq_norm v u, dist_comm v u, Complex.norm_two]
    exact mem_ball.1 hw
  · change (u + v) / 2 + (v - u) / 2 * ((w - (u + v) / 2) / ((v - u) / 2)) = w
    rw [mul_div_cancel₀ _ h0]
    ring

/-- One direction of the locality of edges. -/
lemma adj_local_aux (hE : IsNetworkRule E) (ha : 0 < a) (hC : 1 ≤ C)
    (e : V ∩ ball x (C * a) = V' ∩ ball x (C * a)) (h : Full V x a C) {u v : ℂ}
    (hu : dist u x ≤ C * a / 2) (hv : dist v x ≤ C * a / 2) (huv : E V u v) : E V' u v := by
  have same : ∀ w, dist w x < C * a → w ∈ V' → w ∈ V := fun w hw hw' =>
    (e.symm ▸ ⟨hw', mem_ball.2 hw⟩ : w ∈ V ∩ ball x (C * a)).1
  have hCa : a ≤ C * a := le_mul_of_one_le_left ha.le hC
  have hrad : (C - 1 / 100) * a = C * a - a / 100 := by ring
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · have small : dist u v < a / 50 := by
      by_contra hcon
      rw [not_lt] at hcon
      have hm : dist ((u + v) / 2) x ≤ C * a / 2 := by
        have e' : (u + v) / 2 - x = (u - x) / 2 + (v - x) / 2 := by ring
        rw [dist_eq_norm, e']
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, norm_div, Complex.norm_two, ← dist_eq_norm, ← dist_eq_norm]
        linarith
      obtain ⟨w, hw, hwm⟩ := h.near ha (c := (u + v) / 2) (by rw [hrad]; linarith)
      refine Set.disjoint_left.1 huv.2 (ball_subset_region hS huv.1 (mem_ball.2 ?_)) hw
      linarith
    refine ⟨huv.1, Set.disjoint_left.2 fun w hw hw' => Set.disjoint_left.1 huv.2 hw (same w ?_ hw')⟩
    have lune := region_subset_lune hS huv.1 hw
    have h1 := mem_ball.1 lune.1
    have := dist_triangle w u x
    linarith
  · obtain ⟨hne, o, ρ, hou, hov, hd⟩ := huv
    have small : ρ < a / 100 := by
      by_contra hcon
      rw [not_lt] at hcon
      have ρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hcon
      set θ : ℝ := a / 100 / ρ with hθ
      have θ0 : 0 ≤ θ := by positivity
      have θ1 : θ ≤ 1 := by rwa [hθ, div_le_one ρ0]
      set c := AffineMap.lineMap u o θ with hc
      have huo : dist u o = ρ := by rw [dist_comm, hou]
      have hθρ : θ * ρ = a / 100 := by rw [hθ, div_mul_cancel₀ _ ρ0.ne']
      have cu : dist c u = a / 100 := by
        rw [hc, dist_lineMap_left, Real.norm_of_nonneg θ0, huo, hθρ]
      have co : dist c o = ρ - a / 100 := by
        rw [hc, dist_lineMap_right, Real.norm_of_nonneg (by linarith), huo, sub_mul, one_mul, hθρ]
      have cx : dist c x < (C - 1 / 100) * a := by
        have := dist_triangle c u x
        rw [hrad]
        linarith
      obtain ⟨w, hw, hwc⟩ := h.near ha cx
      refine Set.disjoint_left.1 hd (mem_ball.2 ?_) hw
      have := dist_triangle w c o
      linarith
    refine ⟨hne, o, ρ, hou, hov, Set.disjoint_left.2 fun w hw hw' =>
      Set.disjoint_left.1 hd hw (same w ?_ hw')⟩
    have h1 := mem_ball.1 hw
    have := dist_triangle4 w o u x
    rw [hou] at this
    linarith

/-- **The roads near `x` are decided by the points within `C a`.** -/
lemma adj_local (hE : IsNetworkRule E) (ha : 0 < a) (hC : 1 ≤ C)
    (e : V ∩ ball x (C * a) = V' ∩ ball x (C * a)) (h : Full V x a C) {u v : ℂ}
    (hu : dist u x ≤ C * a / 2) (hv : dist v x ≤ C * a / 2) : E V u v ↔ E V' u v :=
  ⟨adj_local_aux hE ha hC e h hu hv,
    adj_local_aux hE ha hC e.symm (full_of_agree ha hC e h) hu hv⟩

/-- A route inside the disc stays a route when points outside the disc of radius `C a` change. -/
lemma connects_local (hE : IsNetworkRule E) (ha : 0 < a) (hC : 1 ≤ C)
    (e : V ∩ ball x (C * a) = V' ∩ ball x (C * a)) (h : Full V x a C) {s t : Set ℂ} {l : List ℂ}
    (hl : Connects E V s t l) (hin : ∀ w ∈ l, dist w x ≤ C * a / 2) : Connects E V' s t l := by
  have hCa : 0 < C * a := mul_pos (one_pos.trans_le hC) ha
  refine ⟨fun w hw => ?_, ?_, hl.head, hl.last⟩
  · have : w ∈ V ∩ ball x (C * a) := ⟨hl.mem w hw, mem_ball.2 (by linarith [hin w hw])⟩
    rw [e] at this
    exact this.1
  · refine hl.chain.imp_of_mem_imp fun u v hu hv huv => ?_
    exact (adj_local hE ha hC e h (hin u hu) (hin v hv)).1 huv

lemma nev_of_agree (hE : IsNetworkRule E) (ha : 0 < a) (hC : 1 ≤ C) (hBC : B ≤ C / 2)
    (e : V ∩ ball x (C * a) = V' ∩ ball x (C * a)) (h : Nev E V x a B C K) :
    Nev E V' x a B C K := by
  refine ⟨full_of_agree ha hC e h.1, fun u hu v hv du dv => ?_⟩
  have hCa : 0 < C * a := mul_pos (one_pos.trans_le hC) ha
  have hBa : B * a ≤ C / 2 * a := mul_le_mul_of_nonneg_right hBC ha.le
  have back : ∀ w, dist w x ≤ B * a → w ∈ V' → w ∈ V := fun w hw hw' =>
    (e.symm ▸ ⟨hw', mem_ball.2 (by linarith)⟩ : w ∈ V ∩ ball x (C * a)).1
  obtain ⟨l, hl, hin, hlen⟩ := h.2 u (back u du hu) v (back v dv hv) du dv
  exact ⟨l, connects_local hE ha hC e h.1 hl hin, hin, hlen⟩

/-- **`N_a(x)` is decided by the points within `C a` of `x`.** -/
theorem nev_iff_of_agree (hE : IsNetworkRule E) (ha : 0 < a) (hC : 1 ≤ C) (hBC : B ≤ C / 2)
    (e : V ∩ ball x (C * a) = V' ∩ ball x (C * a)) :
    Nev E V x a B C K ↔ Nev E V' x a B C K :=
  ⟨nev_of_agree hE ha hC hBC e, nev_of_agree hE ha hC hBC e.symm⟩

/-! ### Measurability -/

lemma measurableSet_full (h : IsPoissonProcess P ω) (x : ℂ) (ha : 0 < a) (C : ℝ) :
    MeasurableSet {o | Full (ω o) x a C} := by
  have hs : 0 < a / 300 := by positivity
  set I : Set (ℤ × ℤ) := (fun w => idx (a / 300) (w - x)) '' ball x ((C - 1 / 100) * a) with hI
  have e : {o | Full (ω o) x a C}
      = ⋂ i ∈ I, {o | ∃ v ∈ ω o, v ∈ {v | idx (a / 300) (v - x) = i}} := by
    ext o
    simp only [mem_iInter]
    constructor
    · rintro g i ⟨w, hw, rfl⟩
      exact g w hw
    · intro g w hw
      exact g _ ⟨w, hw, rfl⟩
  rw [e]
  refine MeasurableSet.biInter (to_countable I) fun i _ => ?_
  have hr : Meas.RandomPoints ω := ⟨h.locallyFinite, h.measurable_count⟩
  have hm : MeasurableSet {v : ℂ | idx (a / 300) (v - x) = i} :=
    (measurableSet_square hs i).preimage (measurable_id.sub_const _)
  exact hr.meas_exists (f := id) measurable_id (G := Prod.snd ⁻¹' _) (hm.preimage measurable_snd)

/-- The events that two given points are joined inside a disc at a bounded cost. -/
lemma measurableSet_joinedPair (h : Meas.RandomPoints ω) (hE : IsNetworkRule E) (x : ℂ)
    (R : ℝ) {α : Type u} [MeasurableSpace α] {f : α → Ω} (hf : Measurable f) {u v : α → ℂ}
    (hu : Measurable u) (hv : Measurable v) {b : α → ℝ} (hb : Measurable b) :
    MeasurableSet {p | u p ∈ ω (f p) ∧ ∃ l, Connects E (ω (f p)) {u p} {v p} l ∧
      (∀ w ∈ l, dist w x ≤ R) ∧ pathLength l ≤ b p} := by
  classical
  have hF : (∅ : Set ℂ).Finite := finite_empty
  set G : (k : ℕ) → Set (α × (Fin (k + 1) → ℂ)) := fun k =>
    (⋂ i : Fin k, {q | E (ω (f q.1) ∪ ∅) (q.2 i.castSucc) (q.2 i.succ)}) ∩
    {q | q.2 0 = u q.1} ∩ {q | q.2 (Fin.last k) = v q.1} ∩
    (⋂ i : Fin (k + 1), {q | dist (q.2 i) x ≤ R}) ∩
    {q | pathLength (List.ofFn q.2) ≤ b q.1} with hG
  have hGm : ∀ k, MeasurableSet (G k) := by
    intro k
    have c : ∀ i : Fin (k + 1), Measurable fun q : α × (Fin (k + 1) → ℂ) => q.2 i := fun i =>
      (measurable_pi_apply i).comp measurable_snd
    refine ((((MeasurableSet.iInter fun i => ?_).inter ?_).inter ?_).inter
      (MeasurableSet.iInter fun i => ?_)).inter ?_
    · exact Meas.meas_adj h hF hE (f := fun q : α × (Fin (k + 1) → ℂ) => f q.1)
        (hf.comp measurable_fst) (c _) (c _)
    · exact measurableSet_eq_fun (c 0) (hu.comp measurable_fst)
    · exact measurableSet_eq_fun (c _) (hv.comp measurable_fst)
    · exact measurableSet_le ((c i).dist measurable_const) measurable_const
    · exact measurableSet_le ((Meas.meas_pathLength (k + 1)).comp measurable_snd)
        (hb.comp measurable_fst)
  have e : {p | u p ∈ ω (f p) ∧ ∃ l, Connects E (ω (f p)) {u p} {v p} l ∧
        (∀ w ∈ l, dist w x ≤ R) ∧ pathLength l ≤ b p}
      = ⋃ k : ℕ, {p | ∃ y : Fin (k + 1) → ℂ, (∀ i, y i ∈ ω (f p) ∪ ∅) ∧ (p, y) ∈ G k} := by
    have chain : ∀ (p : α) (k : ℕ) (y : Fin (k + 1) → ℂ), (List.ofFn y).IsChain (E (ω (f p))) ↔
        ∀ i : Fin k, E (ω (f p)) (y i.castSucc) (y i.succ) := by
      intro p k y
      rw [List.isChain_iff_getElem]
      simp only [List.length_ofFn, List.getElem_ofFn]
      constructor
      · exact fun hc i => hc i.1 (by omega)
      · exact fun hc i hi => hc ⟨i, by omega⟩
    have hhead : ∀ (k : ℕ) (y : Fin (k + 1) → ℂ), (List.ofFn y).head? = some (y 0) := by
      intro k y
      rw [List.ofFn_succ]
      rfl
    have hlast : ∀ (k : ℕ) (y : Fin (k + 1) → ℂ),
        (List.ofFn y).getLast? = some (y (Fin.last k)) := by
      intro k y
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn]
      rfl
    ext p
    simp only [mem_setOf_eq, mem_iUnion, union_empty]
    constructor
    · rintro ⟨-, l, hl, hin, hlen⟩
      obtain ⟨s, hs, hsh⟩ := hl.head
      have h0 : l.length ≠ 0 := by
        intro h0
        rw [List.length_eq_zero_iff] at h0
        simp [h0] at hsh
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      obtain ⟨y, rfl⟩ : ∃ y : Fin (k + 1) → ℂ, l = List.ofFn y := by
        refine ⟨fun i => l[i.1]'(by omega), ?_⟩
        refine List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_
        exact (List.getElem_ofFn h2).symm
      have hy : ∀ i, y i ∈ ω (f p) := fun i => hl.mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      refine ⟨k, y, hy, ?_⟩
      simp only [hG, mem_inter_iff, mem_iInter, mem_setOf_eq, union_empty]
      refine ⟨⟨⟨⟨(chain p k y).1 hl.chain, ?_⟩, ?_⟩,
        fun i => hin _ (List.mem_ofFn.2 ⟨i, rfl⟩)⟩, hlen⟩
      · rw [hhead] at hsh
        cases hsh
        exact hs
      · obtain ⟨t, ht, htl⟩ := hl.last
        rw [hlast] at htl
        cases htl
        exact ht
    · rintro ⟨k, y, hy, hmem⟩
      simp only [hG, mem_inter_iff, mem_iInter, mem_setOf_eq, union_empty] at hmem
      obtain ⟨⟨⟨⟨hc, h0⟩, h1⟩, hin⟩, hlen⟩ := hmem
      refine ⟨h0 ▸ hy 0, List.ofFn y, ⟨fun w hw => ?_, (chain p k y).2 hc, ⟨y 0, h0, hhead k y⟩,
        ⟨y (Fin.last k), h1, hlast k y⟩⟩, fun w hw => ?_, hlen⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
        exact hy i
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
        exact hin i
  rw [e]
  exact MeasurableSet.iUnion fun k => h.meas_tuple hF (k + 1) hf (hGm k)

lemma measurableSet_joined (h : Meas.RandomPoints ω) (hE : IsNetworkRule E) (x : ℂ)
    (a B C K : ℝ) : MeasurableSet {o | Joined E (ω o) x a B C K} := by
  have hF : (∅ : Set ℂ).Finite := finite_empty
  -- pairs of places which do not violate the condition
  set G : Set ((Ω × ℂ) × ℂ) := {q | dist q.1.2 x ≤ B * a → dist q.2 x ≤ B * a →
    q.1.2 ∈ ω q.1.1 ∧ ∃ l, Connects E (ω q.1.1) {q.1.2} {q.2} l ∧
      (∀ w ∈ l, dist w x ≤ C * a / 2) ∧ pathLength l ≤ K * (dist q.1.2 q.2 + a)} with hG
  have m1 : Measurable fun q : (Ω × ℂ) × ℂ => q.1.2 := measurable_snd.comp measurable_fst
  have m2 : Measurable fun q : (Ω × ℂ) × ℂ => q.2 := measurable_snd
  have hGm : MeasurableSet G := by
    have j := measurableSet_joinedPair h hE x (C * a / 2) (f := fun q : (Ω × ℂ) × ℂ => q.1.1)
      (measurable_fst.comp measurable_fst) m1 m2 (b := fun q => K * (dist q.1.2 q.2 + a))
      (((m1.dist m2).add_const a).const_mul K)
    have d1 : MeasurableSet {q : (Ω × ℂ) × ℂ | dist q.1.2 x ≤ B * a} :=
      measurableSet_le (m1.dist measurable_const) measurable_const
    have d2 : MeasurableSet {q : (Ω × ℂ) × ℂ | dist q.2 x ≤ B * a} :=
      measurableSet_le (m2.dist measurable_const) measurable_const
    have e : G = {q | dist q.1.2 x ≤ B * a}ᶜ ∪ {q | dist q.2 x ≤ B * a}ᶜ ∪
        {q | q.1.2 ∈ ω q.1.1 ∧ ∃ l, Connects E (ω q.1.1) {q.1.2} {q.2} l ∧
          (∀ w ∈ l, dist w x ≤ C * a / 2) ∧ pathLength l ≤ K * (dist q.1.2 q.2 + a)} := by
      ext q
      simp only [hG, mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact (d1.compl.union d2.compl).union j
  have inner := h.meas_forallV hF (f := fun p : Ω × ℂ => p.1) measurable_fst hGm
  have outer := h.meas_forallV hF (f := fun o : Ω => o) measurable_id inner
  have e : {o | Joined E (ω o) x a B C K}
      = {o | ∀ u ∈ ω o ∪ ∅, (o, u) ∈ {p : Ω × ℂ | ∀ v ∈ ω p.1 ∪ ∅, (p, v) ∈ G}} := by
    ext o
    simp only [mem_setOf_eq, union_empty, hG]
    constructor
    · intro j u hu v hv du dv
      exact ⟨hu, j u hu v hv du dv⟩
    · intro j u hu v hv du dv
      exact (j u hu v hv du dv).2
  rw [e]
  exact outer

lemma measurableSet_nev (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (x : ℂ) (ha : 0 < a)
    (B C K : ℝ) : MeasurableSet {o | Nev E (ω o) x a B C K} :=
  (measurableSet_full h x ha C).inter
    (measurableSet_joined ⟨h.locallyFinite, h.measurable_count⟩ hE x a B C K)

/-! ### Probability -/

/-- The indices of the squares of side one which meet a square of half side `n`. -/
noncomputable def sqr (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

lemma card_box (n : ℕ) : (box n).card = (2 * n + 1) ^ 2 := by
  have c1 : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  rw [sqr, Finset.card_product, c1, pow_two]

lemma mem_box {n : ℕ} {i : ℤ × ℤ} (h1 : -(n : ℝ) - 1 < i.1) (h2 : (i.1 : ℝ) < n + 1)
    (h3 : -(n : ℝ) - 1 < i.2) (h4 : (i.2 : ℝ) < n + 1) : i ∈ box n := by
  have key : ∀ k : ℤ, -(n : ℝ) - 1 < k → (k : ℝ) < n + 1 → k ∈ Finset.Icc (-(n : ℤ)) n := by
    intro k a1 a2
    have b1 : -(n : ℤ) - 1 < k := by exact_mod_cast a1
    have b2 : k < (n : ℤ) + 1 := by exact_mod_cast a2
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  exact Finset.mem_product.2 ⟨key _ h1 h2, key _ h3 h4⟩

lemma measure_not_full [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) (x : ℂ) (ha : 0 < a)
    (hC : 1 ≤ C) : P {o | ¬ Full (ω o) x a C}
      ≤ ENNReal.ofReal ((600 * C + 5) ^ 2 * exp (-(a / 300) ^ 2)) := by
  set s : ℝ := a / 300 with hs'
  have hs : 0 < s := by positivity
  set n : ℕ := ⌈300 * C⌉₊ with hn
  set A : ℤ × ℤ → Set ℂ := fun i => {v | idx s (v - x) = i} with hA
  have hsub : {o | ¬ Full (ω o) x a C} ⊆ ⋃ i ∈ box n, {o | (ω o ∩ A i).ncard = 0} := by
    intro o ho
    by_contra hcon
    simp only [mem_iUnion, mem_setOf_eq, not_exists] at hcon
    refine ho fun w hw => ?_
    have key : ∀ t : ℝ, |t| < (C - 1 / 100) * a →
        -(n : ℝ) - 1 < (⌊t / s⌋ : ℝ) ∧ (⌊t / s⌋ : ℝ) < n + 1 := by
      intro t ht
      have hnr : 300 * C ≤ n := Nat.le_ceil _
      have h1 : |t / s| ≤ n := by
        rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, hs']
        have := mul_le_mul_of_nonneg_right hnr ha.le
        nlinarith
      have h2 := abs_le.1 h1
      have h3 := Int.floor_le (t / s)
      have h4 := Int.lt_floor_add_one (t / s)
      constructor <;> linarith [h2.1, h2.2]
    have d : ‖w - x‖ < (C - 1 / 100) * a := by
      rw [← dist_eq_norm]
      exact mem_ball.1 hw
    have k1 := key _ ((Complex.abs_re_le_norm _).trans_lt d)
    have k2 := key _ ((Complex.abs_im_le_norm _).trans_lt d)
    have mem : idx s (w - x) ∈ box n := mem_box k1.1 k1.2 k2.1 k2.2
    obtain ⟨v, hv⟩ := nonempty_of_ncard_ne_zero (hcon _ mem)
    exact ⟨v, hv.1, hv.2⟩
  have one : ∀ i : ℤ × ℤ, P {o | (ω o ∩ A i).ncard = 0} = ENNReal.ofReal (exp (-s ^ 2)) := by
    intro i
    have e : A i = (fun v => v + -x) ⁻¹' {p | idx s p = i} := by
      ext v
      simp [hA, sub_eq_add_neg]
    have m : MeasurableSet (A i) :=
      e ▸ (measurableSet_square hs i).preimage (measurable_add_const (-x))
    have b : Bornology.IsBounded (A i) := by
      obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 (isBounded_square hs i)
      refine (isBounded_iff_subset_closedBall x).2 ⟨R, fun v hv => ?_⟩
      have := hR (show v - x ∈ {p | idx s p = i} from hv)
      rw [mem_closedBall_zero_iff] at this
      rwa [mem_closedBall, dist_eq_norm]
    rw [h.void m b, e, measure_preimage_add_right, volume_square hs,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [one, Finset.sum_const, nsmul_eq_mul]
  rw [card_box, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  have h1 : (n : ℝ) < 300 * C + 1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- **`N_a(x)` fails with probability at most `D a ^ 4 exp (-c a)`.** -/
theorem exists_nev_bound : ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B → ∃ C c D : ℝ,
    1 ≤ C ∧ 2 * B + 2 * K * (2 * B + 1) < C ∧ 0 < c ∧ 0 < D ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ (x : ℂ) (a : ℝ), 1 ≤ a →
        P {o | ¬ Nev E (ω o) x a B C K} ≤ ENNReal.ofReal (D * a ^ 4 * exp (-c * a)) := by
  obtain ⟨K, B0, c0, hK, hB0, hc0, hb⟩ := Linear.exists_linear_route_all.{u}
  refine ⟨3 * K, by positivity, fun B hB => ?_⟩
  set C : ℝ := 2 * B + 2 * (3 * K) * (2 * B + 1) + 1 with hC'
  have hC : 1 ≤ C := by
    have h1 : 0 ≤ 2 * (3 * K) * (2 * B + 1) := by
      have : (0 : ℝ) ≤ 2 * B + 1 := by linarith
      positivity
    linarith
  set c : ℝ := min c0 (1 / 90000) with hc'
  have hc : 0 < c := lt_min hc0 (by norm_num)
  set D : ℝ := (600 * C + 5) ^ 2 + (2 * B + 4) ^ 4 * B0 with hD
  refine ⟨C, c, D, hC, by linarith, hc, by positivity, fun Ω _ P _ ω hω E hE x a ha => ?_⟩
  have ha0 : 0 < a := one_pos.trans_le ha
  set n : ℕ := ⌈B * a⌉₊ with hn
  set z : ℤ × ℤ → ℂ := fun i => x + ⟨i.1, i.2⟩ with hz
  set F : (ℤ × ℤ) × (ℤ × ℤ) → Set Ω := fun p => {o | ¬ ∀ y1 z1 : ℂ,
    (y1 = z p.1 ∨ y1 ∈ ω o ∧ dist (z p.1) y1 ≤ 1) →
    (z1 = z p.2 ∨ z1 ∈ ω o ∧ dist (z p.2) z1 ≤ 1) →
      ∃ l, Connects E (ω o) (nearest (ω o) y1) (nearest (ω o) z1) l ∧
        pathLength l ≤ K * (dist (z p.1) (z p.2) + a)} with hF
  have near : ∀ v : ℂ, dist v x ≤ B * a → ∃ i ∈ box n, dist (z i) v ≤ 1 := by
    intro v hv
    set i : ℤ × ℤ := (round (v - x).re, round (v - x).im) with hi
    have hvx : ‖v - x‖ ≤ B * a := by rwa [← dist_eq_norm]
    have hρn : B * a ≤ n := Nat.le_ceil _
    have key : ∀ r : ℝ, |r| ≤ B * a →
        -(n : ℝ) - 1 < (round r : ℝ) ∧ (round r : ℝ) < n + 1 := by
      intro r hr
      obtain ⟨h1, h2⟩ := abs_le.1 hr
      have h3 := abs_le.1 (abs_sub_round r)
      constructor <;> linarith [h3.1, h3.2]
    have k1 := key _ ((Complex.abs_re_le_norm _).trans hvx)
    have k2 := key _ ((Complex.abs_im_le_norm _).trans hvx)
    refine ⟨i, mem_box k1.1 k1.2 k2.1 k2.2, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (v - z i).re = (v - x).re - round (v - x).re := by
      simp [hz, hi]
      ring
    have e2 : (v - z i).im = (v - x).im - round (v - x).im := by
      simp [hz, hi]
      ring
    rw [e1, e2]
    linarith [abs_sub_round (v - x).re, abs_sub_round (v - x).im]
  have sub : {o | ¬ Nev E (ω o) x a B C (3 * K)}
      ⊆ {o | ¬ Full (ω o) x a C} ∪ ⋃ p ∈ box n ×ˢ box n, F p := by
    intro o ho
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    refine ho ⟨not_not.1 h1, fun u hu v hv du dv => ?_⟩
    obtain ⟨i, hi, hiu⟩ := near u du
    obtain ⟨j, hj, hjv⟩ := near v dv
    have hnot : o ∉ F (i, j) := fun h =>
      h2 (mem_iUnion₂.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, h⟩)
    rw [hF, mem_setOf_eq, not_not] at hnot
    obtain ⟨l, hl, hlen⟩ := hnot u v (Or.inr ⟨hu, hiu⟩) (Or.inr ⟨hv, hjv⟩)
    rw [nearest_self hu, nearest_self hv] at hl
    have hd : dist (z i) (z j) ≤ dist u v + 2 := by
      have := dist_triangle4 (z i) u v (z j)
      rw [dist_comm v (z j)] at this
      linarith
    have len : pathLength l ≤ 3 * K * (dist u v + a) := by
      refine hlen.trans ?_
      rw [show 3 * K * (dist u v + a) = K * (3 * (dist u v + a)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hK.le
      linarith [dist_nonneg (x := u) (y := v)]
    refine ⟨l, hl, fun w hw => ?_, len⟩
    obtain ⟨s, hs, hsh⟩ := hl.head
    rw [mem_singleton_iff] at hs
    subst hs
    have h3 := dist_le_pathLength_of_mem l s w hsh hw
    have duv : dist s v ≤ 2 * (B * a) := by
      have := dist_triangle s x v
      rw [dist_comm x v] at this
      linarith
    have h4 : 3 * K * (dist s v + a) ≤ 3 * K * ((2 * B + 1) * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 := dist_triangle w s x
    rw [dist_comm w s] at h5
    have h6 : C * a / 2 = B * a + 3 * K * ((2 * B + 1) * a) + a / 2 := by
      rw [hC']
      ring
    linarith
  have hfull : P {o | ¬ Full (ω o) x a C}
      ≤ ENNReal.ofReal ((600 * C + 5) ^ 2 * (a ^ 4 * exp (-c * a))) := by
    refine (measure_not_full hω x ha0 hC).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : exp (-(a / 300) ^ 2) ≤ exp (-c * a) := by
      refine exp_le_exp.2 ?_
      have h2 : c * a ≤ 1 / 90000 * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha0.le
      have h3 : a ≤ a ^ 2 := le_self_pow₀ ha two_ne_zero
      nlinarith
    exact h1.trans (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ ha))
  have hpairs : P (⋃ p ∈ box n ×ˢ box n, F p)
      ≤ ENNReal.ofReal ((2 * B + 4) ^ 4 * B0 * (a ^ 4 * exp (-c * a))) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (ENNReal.ofReal (B0 * exp (-c0 * a))) fun p _ => hb Ω P ω hω E hE _ _ a ha).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn1 : (n : ℝ) < B * a + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : ((2 * n + 1 : ℕ) : ℝ) ≤ (2 * B + 4) * a := by
      push_cast
      nlinarith
    have h2 : (((box n ×ˢ box n).card : ℕ) : ℝ) ≤ (2 * B + 4) ^ 4 * a ^ 4 := by
      rw [Finset.card_product, card_box, ← pow_two, ← pow_mul, Nat.cast_pow, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
    have h3 : exp (-c0 * a) ≤ exp (-c * a) := by
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right (min_le_left c0 (1 / 90000)) ha0.le
      rw [← hc'] at this
      linarith
    refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 hB0.le) (by positivity)
      (by positivity)).trans (le_of_eq (by ring))
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hfull hpairs).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hD]
  ring

end Ch2
end ProximityRoutesKPZ
