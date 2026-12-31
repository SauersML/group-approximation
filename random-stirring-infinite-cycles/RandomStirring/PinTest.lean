/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.Clocks
public import RandomStirring.Yard
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Finset.Sort

/-!
# The pin test

The stirring in the cube is coupled with a finite product of independent swaps on a grid of times
that contains all pin times. When no two rings are closer than the mesh, the two agree.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset Filter Topology
open Equiv (Perm)

namespace RandomStirring

variable {d N : ℕ}

/-! ### The flow when the rings are apart -/

/-- All rings in the cube are at distinct times in `(0, 1)`, at distance more than `δ`. -/
def Apart (ω : Rings d) (N : ℕ) (δ : ℝ) : Prop :=
  (∀ e : BoxEdge d N, ∀ i < (ω e.edge).1, (ω e.edge).2 i ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ e : BoxEdge d N, ∀ i < (ω e.edge).1, ∀ e' : BoxEdge d N, ∀ i' < (ω e'.edge).1,
      |(ω e.edge).2 i - (ω e'.edge).2 i'| ≤ δ → e = e' ∧ i = i'

lemma mem_boxRings {ω : Rings d} {u : ℝ} {r : Σ _ : BoxEdge d N, ℕ} :
    r ∈ boxRings ω N u ↔ r.2 < (ω r.1.edge).1 ∧ 0 < ringTime ω r ∧ ringTime ω r ≤ u := by
  unfold boxRings
  rw [mem_filter, mem_sigma, mem_range]
  simp

lemma flow_zero (ω : Rings d) : flow ω N 0 = 1 := by
  have : boxRings ω N 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun r hr => ?_
    obtain ⟨-, h1, h2⟩ := mem_boxRings.1 hr
    exact absurd h1 (not_lt.2 h2)
  unfold flow
  rw [this]
  simp

section Sorted

variable (ω : Rings d)

/-- The rings up to time `u`, in the order of their times. -/
noncomputable def ringList (N : ℕ) (u : ℝ) : List (Σ _ : BoxEdge d N, ℕ) :=
  (boxRings ω N u).toList.mergeSort fun r s => decide (ringTime ω r ≤ ringTime ω s)

lemma flow_eq_ringList (u : ℝ) :
    flow ω N u = (ringList ω N u).foldl (fun σ r => r.1.swap * σ) 1 := rfl

lemma ringList_perm (u : ℝ) : (ringList ω N u).Perm (boxRings ω N u).toList :=
  List.mergeSort_perm _ _

lemma ringList_sorted (u : ℝ) :
    (ringList ω N u).Pairwise fun r s => ringTime ω r ≤ ringTime ω s := by
  have := List.pairwise_mergeSort (le := fun r s : Σ _ : BoxEdge d N, ℕ =>
    decide (ringTime ω r ≤ ringTime ω s))
    (fun a b c h1 h2 => by
      simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (boxRings ω N u).toList
  exact this.imp fun h => of_decide_eq_true h

lemma flow_add_ring {δ : ℝ} (h : Apart ω N δ) (hδ : 0 ≤ δ) {u v : ℝ} (huv : u ≤ v)
    (r : Σ _ : BoxEdge d N, ℕ) (hr : r.2 < (ω r.1.edge).1) (hu : u < ringTime ω r)
    (hv : ringTime ω r ≤ v)
    (only : ∀ s ∈ boxRings ω N v, u < ringTime ω s → s = r) :
    flow ω N v = r.1.swap * flow ω N u := by
  classical
  have pos : 0 < ringTime ω r := (h.1 r.1 r.2 hr).1
  have hset : boxRings ω N v = insert r (boxRings ω N u) := by
    ext s
    rw [mem_insert]
    constructor
    · intro hs
      obtain ⟨h1, h2, h3⟩ := mem_boxRings.1 hs
      by_cases hsu : ringTime ω s ≤ u
      · exact Or.inr (mem_boxRings.2 ⟨h1, h2, hsu⟩)
      · exact Or.inl (only s hs (not_le.1 hsu))
    · rintro (rfl | hs)
      · exact mem_boxRings.2 ⟨hr, pos, hv⟩
      · obtain ⟨h1, h2, h3⟩ := mem_boxRings.1 hs
        exact mem_boxRings.2 ⟨h1, h2, h3.trans huv⟩
  have hnot : r ∉ boxRings ω N u := fun c => absurd (mem_boxRings.1 c).2.2 (not_le.2 hu)
  have hl : ringList ω N v = ringList ω N u ++ [r] := by
    refine List.Perm.eq_of_pairwise (le := fun a b => ringTime ω a ≤ ringTime ω b)
      ?_ (ringList_sorted ω v) ?_ ?_
    · intro a b ha hb hab hba
      have mem : ∀ c ∈ ringList ω N v, c.2 < (ω c.1.edge).1 := fun c hc =>
        (mem_boxRings.1 (mem_toList.1 ((ringList_perm ω v).mem_iff.1 hc))).1
      have mem' : ∀ c ∈ ringList ω N u ++ [r], c.2 < (ω c.1.edge).1 := by
        intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact (mem_boxRings.1 (mem_toList.1 ((ringList_perm ω u).mem_iff.1 hc))).1
        · rw [List.mem_singleton.1 hc]; exact hr
      have e : ringTime ω a = ringTime ω b := le_antisymm hab hba
      obtain ⟨e1, e2⟩ := h.2 a.1 a.2 (mem a ha) b.1 b.2 (mem' b hb)
        (by
          have : (ω a.1.edge).2 a.2 - (ω b.1.edge).2 b.2 = 0 := sub_eq_zero.2 e
          rw [this, abs_zero]; exact hδ)
      exact Sigma.ext e1 (heq_of_eq e2)
    · rw [List.pairwise_append]
      refine ⟨ringList_sorted ω u, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.1 hb]
      have := (mem_boxRings.1 (mem_toList.1 ((ringList_perm ω u).mem_iff.1 ha))).2.2
      exact this.trans hu.le
    · refine (ringList_perm ω v).trans ?_
      rw [hset]
      refine (toList_insert hnot).trans ?_
      exact ((ringList_perm ω u).symm.cons r).trans (List.perm_append_singleton r _).symm
  rw [flow_eq_ringList, flow_eq_ringList, hl, List.foldl_append]
  rfl

lemma flow_no_ring {u v : ℝ} (huv : u ≤ v) (none : ∀ s ∈ boxRings ω N v, ringTime ω s ≤ u) :
    flow ω N v = flow ω N u := by
  have : boxRings ω N v = boxRings ω N u := by
    ext s
    constructor
    · intro hs
      obtain ⟨h1, h2, -⟩ := mem_boxRings.1 hs
      exact mem_boxRings.2 ⟨h1, h2, none s hs⟩
    · intro hs
      obtain ⟨h1, h2, h3⟩ := mem_boxRings.1 hs
      exact mem_boxRings.2 ⟨h1, h2, h3.trans huv⟩
  unfold flow
  rw [this]

end Sorted

/-! ### The product of the factors on one copy -/

lemma foldl_local {Z J : Type*} [DecidableEq J] (f : J → Perm Z) (C : Set Z) (j0 : J)
    (hfix : ∀ j ≠ j0, ∀ z ∈ C, f j z = z) (hinv : ∀ z ∈ C, f j0 z ∈ C)
    (l : List J) (hl : l.Nodup) (z : Z) (hz : z ∈ C) :
    (l.foldl (fun σ j => f j * σ) 1) z = if j0 ∈ l then f j0 z else z := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.nodup_append] at hl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Perm.mul_apply, ih hl.1]
    by_cases ha : a = j0
    · subst ha
      have : a ∉ l := fun c => hl.2.2 a c a (List.mem_singleton_self a) rfl
      simp [this]
    · have mem : (j0 ∈ l ++ [a]) ↔ j0 ∈ l := by simp [Ne.symm ha]
      simp only [mem]
      split
      · exact hfix a ha _ (hinv z hz)
      · exact hfix a ha _ hz

/-! ### The grid of times -/

section Grid

variable (G : Finset ℝ)

/-- The times of the grid in increasing order, with `1` at the end. -/
noncomputable def pt (c : ℕ) : ℝ :=
  if h : c < G.card then G.orderEmbOfFin rfl ⟨c, h⟩ else 1

variable {G}

/-- A grid: times in `[0, 1)`, among them `0`. -/
def IsGrid (G : Finset ℝ) : Prop := (0 : ℝ) ∈ G ∧ ∀ t ∈ G, t ∈ Set.Ico (0 : ℝ) 1

lemma IsGrid.card_pos (hG : IsGrid G) : 0 < G.card := Finset.card_pos.2 ⟨0, hG.1⟩

lemma pt_mem {c : ℕ} (h : c < G.card) : pt G c ∈ G := by
  rw [pt, dif_pos h]; exact orderEmbOfFin_mem _ _ _

lemma pt_card : pt G G.card = 1 := by rw [pt, dif_neg (lt_irrefl _)]

lemma exists_pt {t : ℝ} (ht : t ∈ G) : ∃ c < G.card, pt G c = t := by
  have h : t ∈ Set.range (G.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]; exact ht
  obtain ⟨⟨c, hc⟩, e⟩ := h
  exact ⟨c, hc, by rw [pt, dif_pos hc]; exact e⟩

lemma pt_strictMono (hG : IsGrid G) {c c' : ℕ} (h : c < c') (h' : c' ≤ G.card) :
    pt G c < pt G c' := by
  have hc : c < G.card := by omega
  rcases h'.eq_or_lt with e | e
  · rw [e, pt_card]; exact (hG.2 _ (pt_mem hc)).2
  · rw [pt, pt, dif_pos hc, dif_pos e]
    exact (G.orderEmbOfFin rfl).strictMono (by exact h)

lemma pt_le_iff (hG : IsGrid G) {c c' : ℕ} (h : c ≤ G.card) (h' : c' ≤ G.card) :
    pt G c ≤ pt G c' ↔ c ≤ c' := by
  constructor
  · intro hle
    by_contra hn
    exact absurd (pt_strictMono hG (not_le.1 hn) h) (not_lt.2 hle)
  · intro hle
    rcases hle.eq_or_lt with e | e
    · rw [e]
    · exact (pt_strictMono hG e h').le

lemma pt_zero (hG : IsGrid G) : pt G 0 = 0 := by
  obtain ⟨c, hc, e⟩ := exists_pt hG.1
  have h0 := hG.card_pos
  refine le_antisymm ?_ (hG.2 _ (pt_mem h0)).1
  rw [← e]
  exact (pt_le_iff hG h0.le hc.le).2 (Nat.zero_le _)

lemma pt_nonneg (hG : IsGrid G) {c : ℕ} (h : c ≤ G.card) : 0 ≤ pt G c := by
  rw [← pt_zero hG]
  exact (pt_le_iff hG (Nat.zero_le _) h).2 (Nat.zero_le _)

lemma pt_le_one (hG : IsGrid G) {c : ℕ} (h : c ≤ G.card) : pt G c ≤ 1 := by
  rw [← pt_card (G := G)]
  exact (pt_le_iff hG h le_rfl).2 h

/-- The cell after the grid time `c`. -/
noncomputable def cell (G : Finset ℝ) (c : ℕ) : Set ℝ := Set.Ioc (pt G c) (pt G (c + 1))

lemma disjoint_cells (hG : IsGrid G) :
    Pairwise (Function.onFun Disjoint fun c : Fin G.card => cell G c) := by
  have aux : ∀ c c' : Fin G.card, c < c' → Disjoint (cell G c) (cell G c') := by
    intro c c' h
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 : pt G (c.val + 1) ≤ pt G c'.val :=
      (pt_le_iff hG (by omega) (by omega)).2 h
    exact absurd (hx.2.trans h1) (not_le.2 hx'.1)
  intro c c' h
  rcases lt_or_gt_of_ne h with h | h
  · exact aux c c' h
  · exact (aux c' c h).symm

/-- Every time in `(0, 1]` lies in a cell. -/
lemma exists_cell (hG : IsGrid G) {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) :
    ∃ c < G.card, u ∈ cell G c := by
  have hex : ∃ c, u ≤ pt G c := ⟨G.card, by rwa [pt_card]⟩
  classical
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ G.card := Nat.find_le (by rwa [pt_card])
  have hpos : 0 < Nat.find hex := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, pt_zero hG] at hspec
    exact absurd hspec (not_le.2 h0)
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · exact not_le.1 (Nat.find_min hex (by omega))
  · rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega]

/-- The cells are short when the grid contains all multiples of `1 / L`. -/
lemma cell_length (hG : IsGrid G) {L : ℕ} (hL : 0 < L) (hGL : ∀ k < L, (k : ℝ) / L ∈ G)
    {c : ℕ} (hc : c < G.card) : pt G (c + 1) - pt G c ≤ 1 / L := by
  by_contra h
  push Not at h
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have a0 := pt_nonneg hG (c := c) hc.le
  have b1 := pt_le_one hG (c := c + 1) hc
  set k := ⌊pt G c * L⌋₊ + 1 with hk
  have k1 : pt G c < (k : ℝ) / L := by
    rw [lt_div_iff₀ hLR, hk]; push_cast; exact Nat.lt_floor_add_one _
  have k2 : (k : ℝ) / L < pt G (c + 1) := by
    have : (k : ℝ) / L ≤ pt G c + 1 / L := by
      rw [div_le_iff₀ hLR, add_mul, one_div_mul_cancel hLR.ne', hk]
      push_cast
      have := Nat.floor_le (mul_nonneg a0 hLR.le)
      linarith
    linarith
  have kL : k < L := by
    have : (k : ℝ) / L < 1 := lt_of_lt_of_le k2 b1
    rw [div_lt_one hLR] at this
    exact_mod_cast this
  obtain ⟨c', hc', e⟩ := exists_pt (hGL k kL)
  rw [← e] at k1 k2
  have u1 : c < c' := by
    by_contra hn
    exact absurd ((pt_le_iff hG hc'.le hc.le).2 (not_lt.1 hn)) (not_le.2 k1)
  have u2 : c' < c + 1 := by
    by_contra hn
    exact absurd ((pt_le_iff hG (show c + 1 ≤ G.card by omega) hc'.le).2 (not_lt.1 hn))
      (not_le.2 k2)
  omega

end Grid

/-! ### The yard of a grid -/

section Coupling

variable (G : Finset ℝ) (ω : Rings d) (N)

/-- The swaps: one for each cell and edge. -/
abbrev Slots := Fin G.card × BoxEdge d N

/-- The number of swaps. -/
abbrev nSlots : ℕ := Fintype.card (Slots (d := d) N G)

/-- The swap with number `j`. -/
noncomputable def slot (j : Fin (nSlots (d := d) N G)) : Slots (d := d) N G :=
  (Fintype.equivFin _).symm j

/-- The move to the next grid time. -/
def shift (n : ℕ) [NeZero n] : Perm (Box d N × Fin n) :=
  Equiv.prodCongr (Equiv.refl _) (finRotate n)

variable [NeZero G.card]

/-- The fixed permutations of the factors: trivial except for the last, which moves to the next
grid time. -/
noncomputable def yg : Fin (nSlots (d := d) N G + 1) → Perm (Box d N × Fin G.card) :=
  Fin.snoc (fun _ => 1) (shift N G.card)

/-- The first entrance of factor `j`. -/
noncomputable def ya (p0 : Box d N × Fin G.card) :
    Fin (nSlots (d := d) N G + 1) → Box d N × Fin G.card :=
  Fin.snoc (fun j => ((slot N G j).2.1.1, (slot N G j).1)) p0

/-- The second entrance of factor `j`. -/
noncomputable def yb (p0 : Box d N × Fin G.card) :
    Fin (nSlots (d := d) N G + 1) → Box d N × Fin G.card :=
  Fin.snoc (fun j => (⟨edgeHead (slot N G j).2.edge, (slot N G j).2.2⟩, (slot N G j).1)) p0

open Classical in
/-- The coins of the picture `ω`: does the edge ring in the cell? -/
noncomputable def coins : Fin (nSlots (d := d) N G + 1) → Bool :=
  Fin.snoc (fun j => decide (ω (slot N G j).2.edge ∈ Occ (cell G (slot N G j).1))) false

/-- The probabilities of the coins. -/
noncomputable def yw (β : ℝ) : Fin (nSlots (d := d) N G + 1) → ℝ :=
  Fin.snoc (fun j => 1 - Real.exp (-((β / 2).toNNReal : ℝ) *
    unif.real (cell G (slot (d := d) N G j).1))) 0

lemma yw_mem (β : ℝ) (j) : yw (d := d) N G β j ∈ Set.Icc (0 : ℝ) 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [yw]
  · simp only [yw, Fin.snoc_castSucc, Set.mem_Icc]
    have h1 : Real.exp (-((β / 2).toNNReal : ℝ) *
        unif.real (cell G (slot (d := d) N G j).1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        rw [neg_mul, neg_nonpos]
        exact mul_nonneg (NNReal.coe_nonneg _) measureReal_nonneg)
    constructor
    · linarith
    · linarith [Real.exp_pos (-((β / 2).toNNReal : ℝ) *
        unif.real (cell G (slot (d := d) N G j).1))]

variable {N G ω}

/-- On a copy of the cube, the swaps of one cell give the flow across the cell. -/
lemma yard_step (hG : IsGrid G) {L : ℕ} (hL : 0 < L) (hGL : ∀ k < L, (k : ℝ) / L ∈ G)
    (h : Apart ω N (1 / L)) (p0 : Box d N × Fin G.card) (z : Box d N) (c : Fin G.card) :
    yardPerm (yg N G) (ya N G p0) (yb N G p0) (coins N G ω) (flow ω N (pt G c) z, c)
      = (flow ω N (pt G (c.val + 1)) z, finRotate _ c) := by
  classical
  have hδ : (0 : ℝ) ≤ 1 / L := by positivity
  set f : Fin (nSlots (d := d) N G) → Perm (Box d N × Fin G.card) := fun j =>
    if coins N G ω j.castSucc
    then Equiv.swap (ya N G p0 j.castSucc) (yb N G p0 j.castSucc) else 1 with hf
  have split : yardPerm (yg N G) (ya N G p0) (yb N G p0) (coins N G ω)
      = shift N G.card * (List.finRange _).foldl (fun σ j => f j * σ) 1 := by
    unfold yardPerm
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 1
    · simp [yg, coins]
    · congr 1
      funext σ j
      simp [yg, hf]
  rw [split, Perm.mul_apply]
  have fval : ∀ j, f j = if ω (slot N G j).2.edge ∈ Occ (cell G (slot N G j).1)
      then Equiv.swap ((slot N G j).2.1.1, (slot N G j).1)
        (⟨edgeHead (slot N G j).2.edge, (slot N G j).2.2⟩, (slot N G j).1) else 1 := by
    intro j
    simp only [hf, coins, ya, yb, Fin.snoc_castSucc, decide_eq_true_eq]
  set C : Set (Box d N × Fin G.card) := {q | q.2 = c} with hC
  have keeps : ∀ j, (slot N G j).1 ≠ c → ∀ q ∈ C, f j q = q := by
    intro j hj q hq
    rw [fval]
    split
    · refine Equiv.swap_apply_of_ne_of_ne (fun e => hj ?_) (fun e => hj ?_)
      · exact (congrArg Prod.snd e).symm.trans hq
      · exact (congrArg Prod.snd e).symm.trans hq
    · rfl
  have hstep : pt G c.val ≤ pt G (c.val + 1) :=
    (pt_strictMono hG (Nat.lt_succ_self _) c.isLt).le
  have inbox : ∀ s ∈ boxRings ω N (pt G (c.val + 1)), pt G c < ringTime ω s →
      ω s.1.edge ∈ Occ (cell G c) := by
    intro s hs hlt
    obtain ⟨h1, -, h3⟩ := mem_boxRings.1 hs
    exact ⟨s.2, h1, hlt, h3⟩
  suffices main : (List.finRange _).foldl (fun σ j => f j * σ) 1 (flow ω N (pt G c) z, c)
      = (flow ω N (pt G (c.val + 1)) z, c) by
    rw [main]; rfl
  have hz : ((flow ω N (pt G c) z, c) : Box d N × Fin G.card) ∈ C := rfl
  by_cases hex : ∃ r : Σ _ : BoxEdge d N, ℕ, r.2 < (ω r.1.edge).1 ∧ ringTime ω r ∈ cell G c
  · obtain ⟨r, hr, hcell⟩ := hex
    have only : ∀ s : Σ _ : BoxEdge d N, ℕ, s.2 < (ω s.1.edge).1 → ringTime ω s ∈ cell G c →
        s = r := by
      intro s hs hsc
      have hlen := cell_length hG hL hGL c.isLt
      have : |(ω s.1.edge).2 s.2 - (ω r.1.edge).2 r.2| ≤ 1 / L := by
        rw [abs_le]
        obtain ⟨a1, a2⟩ := hsc
        obtain ⟨b1, b2⟩ := hcell
        unfold ringTime at a1 a2 b1 b2
        constructor <;> linarith
      obtain ⟨e1, e2⟩ := h.2 s.1 s.2 hs r.1 r.2 hr this
      exact Sigma.ext e1 (heq_of_eq e2)
    set j0 := Fintype.equivFin (Slots (d := d) N G) (c, r.1) with hj0
    have sj0 : slot N G j0 = (c, r.1) := by simp [slot, hj0]
    have others : ∀ j ≠ j0, ∀ q ∈ C, f j q = q := by
      intro j hj q hq
      by_cases hc : (slot N G j).1 = c
      swap
      · exact keeps j hc q hq
      rw [fval, if_neg, Perm.one_apply]
      rintro ⟨i, hi, hm⟩
      rw [hc] at hm
      have := only ⟨(slot N G j).2, i⟩ hi hm
      apply hj
      have e : slot N G j = (c, r.1) := Prod.ext hc (congrArg Sigma.fst this)
      rw [hj0, ← e]
      simp [slot]
    have f0 : f j0 = Equiv.swap (r.1.1.1, c) (⟨edgeHead r.1.edge, r.1.2⟩, c) := by
      rw [fval, sj0, if_pos]
      exact ⟨r.2, hr, hcell⟩
    have act : ∀ x : Box d N, f j0 (x, c) = (r.1.swap x, c) := by
      intro x
      rw [f0]
      unfold BoxEdge.swap
      by_cases h1 : x = r.1.1.1
      · subst h1; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      by_cases h2 : x = ⟨edgeHead r.1.edge, r.1.2⟩
      · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
      · exact fun e => h1 (congrArg Prod.fst e)
      · exact fun e => h2 (congrArg Prod.fst e)
    rw [foldl_local f C j0 others (fun q hq => by
      obtain ⟨x, c'⟩ := q
      have : c' = c := hq
      subst this
      rw [act]; rfl) _ (List.nodup_finRange _) _ hz, if_pos (List.mem_finRange _), act,
      flow_add_ring ω h hδ hstep r hr hcell.1 hcell.2 fun s hs hlt =>
        only s (mem_boxRings.1 hs).1 ⟨hlt, (mem_boxRings.1 hs).2.2⟩]
    rfl
  · have none : ∀ j, ∀ q ∈ C, f j q = q := by
      intro j q hq
      by_cases hc : (slot N G j).1 = c
      swap
      · exact keeps j hc q hq
      rw [fval, if_neg, Perm.one_apply]
      rintro ⟨i, hi, hm⟩
      rw [hc] at hm
      exact hex ⟨⟨(slot N G j).2, i⟩, hi, hm⟩
    have id : ∀ l : List (Fin (nSlots (d := d) N G)),
        (l.foldl (fun σ j => f j * σ) 1) (flow ω N (pt G c) z, c) = (flow ω N (pt G c) z, c) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton l a ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Perm.mul_apply, ih]
        exact none a _ hz
    rw [id, flow_no_ring ω hstep]
    intro s hs
    by_contra hn
    exact hex ⟨s, (mem_boxRings.1 hs).1, not_le.1 hn, (mem_boxRings.1 hs).2.2⟩

/-- The line of the yard after `m` grid times. -/
lemma yard_pow (hG : IsGrid G) {L : ℕ} (hL : 0 < L) (hGL : ∀ k < L, (k : ℝ) / L ∈ G)
    (h : Apart ω N (1 / L)) (p0 : Box d N × Fin G.card) (z : Box d N) (m : ℕ) :
    (yardPerm (yg N G) (ya N G p0) (yb N G p0) (coins N G ω) ^ m) (z, 0)
      = (flow ω N (pt G (m % G.card)) ((flow ω N 1 ^ (m / G.card)) z), Fin.ofNat G.card m) := by
  have hn := hG.card_pos
  induction m with
  | zero =>
    simp [pt_zero hG, flow_zero]
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    have hv : (Fin.ofNat G.card m).val = m % G.card := rfl
    have st := yard_step hG hL hGL h p0 ((flow ω N 1 ^ (m / G.card)) z) (Fin.ofNat G.card m)
    rw [hv] at st
    rw [st]
    have rot : finRotate G.card (Fin.ofNat G.card m) = Fin.ofNat G.card (m + 1) := by
      rw [finRotate_apply]
      apply Fin.ext
      simp [Fin.val_add, Fin.val_ofNat, Nat.add_mod]
    rw [rot]
    congr 1
    have hmod := Nat.mod_lt m hn
    have hdm := Nat.div_add_mod m G.card
    rcases Nat.lt_or_ge (m % G.card + 1) G.card with hlt | hge
    · have e1 : (m + 1) % G.card = m % G.card + 1 ∧ (m + 1) / G.card = m / G.card := by
        have := (Nat.div_mod_unique hn (a := m + 1) (c := m % G.card + 1)
          (d := m / G.card)).2 ⟨by omega, hlt⟩
        exact ⟨this.2, this.1⟩
      rw [e1.1, e1.2]
    · have e0 : m % G.card + 1 = G.card := by omega
      have e1 : (m + 1) % G.card = 0 ∧ (m + 1) / G.card = m / G.card + 1 := by
        have := (Nat.div_mod_unique hn (a := m + 1) (c := 0) (d := m / G.card + 1)).2
          ⟨by rw [Nat.mul_add, mul_one]; omega, hn⟩
        exact ⟨this.2, this.1⟩
      rw [e0, pt_card, e1.1, e1.2, pt_zero hG, flow_zero, Perm.one_apply, pow_succ',
        Perm.mul_apply]

/-- The probability of the coins of a grid. -/
lemma law_coins (hG : IsGrid G) (β : ℝ) (η : Fin (nSlots (d := d) N G + 1) → Bool) :
    (stirLaw d β).real {ω | coins N G ω = η} = coinProb (yw N G β) η ∨
      η (Fin.last _) = true := by
  classical
  by_cases hlast : η (Fin.last _) = true
  · exact Or.inr hlast
  left
  rw [Bool.not_eq_true] at hlast
  set η' : Slots (d := d) N G → Bool := fun s =>
    η (Fintype.equivFin (Slots (d := d) N G) s).castSucc with hη'
  set A : BoxEdge d N → Set Clock := fun e =>
    {c | ∀ i : Fin G.card, c ∈ Occ (cell G i) ↔ η' (i, e) = true} with hA
  have hinj : Function.Injective (BoxEdge.edge : BoxEdge d N → Edge d) := by
    intro e e' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  set t : Edge d → Set Clock := Function.extend BoxEdge.edge A (fun _ => Set.univ) with ht
  have te : ∀ e : BoxEdge d N, t e.edge = A e := fun e => hinj.extend_apply _ _ e
  have mA : ∀ e, MeasurableSet (A e) := by
    intro e
    have e1 : A e = ⋂ i : Fin G.card, {c | c ∈ Occ (cell G i) ↔ η' (i, e) = true} := by
      ext c; simp [hA]
    rw [e1]
    refine MeasurableSet.iInter fun i => ?_
    have m := measurableSet_occ (U := cell G i) measurableSet_Ioc
    cases hb : η' (i, e)
    · simpa [Set.compl_def] using m.compl
    · simpa using m
  have set_eq : {ω : Rings d | coins N G ω = η}
      = Set.pi (univ.image (BoxEdge.edge : BoxEdge d N → Edge d)) t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, coe_image, coe_univ, Set.image_univ,
      Set.forall_mem_range, te, hA]
    constructor
    · intro h e i
      have := congrFun h (Fintype.equivFin (Slots (d := d) N G) (i, e)).castSucc
      simp only [coins, Fin.snoc_castSucc, slot, Equiv.symm_apply_apply] at this
      rw [hη']
      simp only [← this, decide_eq_true_eq]
    · intro h
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [coins, hlast]
      · have := h (slot N G j).2 (slot N G j).1
        simp only [hη', slot, Prod.mk.eta, Equiv.apply_symm_apply] at this
        simp only [coins, Fin.snoc_castSucc, slot]
        first
          | exact decide_eq_true_iff.trans this
          | exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans this)
  have mt : ∀ x ∈ univ.image (BoxEdge.edge : BoxEdge d N → Edge d), MeasurableSet (t x) := by
    intro x hx
    obtain ⟨e, -, rfl⟩ := mem_image.1 hx
    rw [te]; exact mA e
  rw [set_eq, measureReal_def]
  unfold stirLaw
  rw [Measure.infinitePi_pi _ mt, ENNReal.toReal_prod,
    prod_image fun a _ b _ h => hinj h]
  have one : ∀ e : BoxEdge d N, (clockLaw β (t e.edge)).toReal
      = ∏ i : Fin G.card, if η' (i, e) then 1 - Real.exp (-((β / 2).toNNReal : ℝ) *
          unif.real (cell G i)) else Real.exp (-((β / 2).toNNReal : ℝ) * unif.real (cell G i)) := by
    intro e
    rw [te, ← measureReal_def]
    exact clockLaw_cells β (fun i : Fin G.card => cell G i) (fun _ => measurableSet_Ioc)
      (disjoint_cells hG) fun i => η' (i, e)
  rw [prod_congr rfl fun e _ => one e]
  unfold coinProb
  rw [Fin.prod_univ_castSucc]
  have lastf : (if η (Fin.last _) then yw (d := d) N G β (Fin.last _)
      else 1 - yw (d := d) N G β (Fin.last _)) = 1 := by
    simp [hlast, yw]
  rw [lastf, mul_one, prod_comm' (t' := univ) (s' := fun _ => univ) (by simp),
    ← Fintype.prod_prod_type']
  refine (Fintype.prod_equiv (Fintype.equivFin (Slots (d := d) N G)) _ _ fun s => ?_)
  simp only [hη', yw, Fin.snoc_castSucc, slot, Equiv.symm_apply_apply, sub_sub_cancel]

/-- The yard probability of an event is at most the probability of the same event for the coins of
the stirring. -/
lemma sum_coinProb_le (hG : IsGrid G) (β : ℝ)
    (Y : Finset (Fin (nSlots (d := d) N G + 1) → Bool)) :
    ∑ η ∈ Y, coinProb (yw N G β) η ≤ (stirLaw d β).real {ω | coins N G ω ∈ Y} := by
  classical
  have m : ∀ η : Fin (nSlots (d := d) N G + 1) → Bool,
      MeasurableSet {ω : Rings d | coins N G ω = η} := by
    intro η
    have mc : Measurable fun ω : Rings d => coins N G ω := by
      refine measurable_pi_iff.2 fun j => ?_
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [coins, Fin.snoc_last]; exact measurable_const
      · simp only [coins, Fin.snoc_castSucc]
        refine measurable_to_bool ?_
        have : (fun ω : Rings d =>
              decide (ω (slot N G j).2.edge ∈ Occ (cell G (slot N G j).1))) ⁻¹' {true}
            = (fun ω : Rings d => ω (slot N G j).2.edge) ⁻¹' Occ (cell G (slot N G j).1) := by
          ext ω; simp
        rw [this]
        exact measurable_pi_apply _ (measurableSet_occ measurableSet_Ioc)
    exact mc (measurableSet_singleton η)
  have union : {ω : Rings d | coins N G ω ∈ Y} = ⋃ η ∈ Y, {ω | coins N G ω = η} := by
    ext ω; simp
  have dj : (Y : Set (Fin (nSlots (d := d) N G + 1) → Bool)).PairwiseDisjoint
      fun η => {ω : Rings d | coins N G ω = η} :=
    fun x _ y _ h => Set.disjoint_left.2 fun ω (hx : coins N G ω = x) (hy : coins N G ω = y) =>
      h (hx.symm.trans hy)
  rw [union, measureReal_biUnion_finset dj fun η _ => m η]
  refine sum_le_sum fun η _ => ?_
  rcases law_coins hG β η with h | h
  · exact h.ge
  · have : coinProb (yw (d := d) N G β) η = 0 := by
      refine prod_eq_zero (mem_univ (Fin.last _)) ?_
      simp [h, yw]
    rw [this]; exact measureReal_nonneg

end Coupling

/-! ### The pin test -/

/-- Rings closer than `1 / L`, or outside `(0, 1)`. -/
def Close (N L : ℕ) : Set (Rings d) := {ω | ¬ Apart ω N (1 / L)}

lemma tendsto_close (N : ℕ) (β : ℝ) :
    Tendsto (fun L : ℕ => (stirLaw d β).real (Close (d := d) N L)) atTop (𝓝 0) := by
  have meas : ∀ L : ℕ, MeasurableSet (Close (d := d) N L) := by
    intro L
    have mc : ∀ e : BoxEdge d N, ∀ i : ℕ, Measurable fun ω : Rings d => i < (ω e.edge).1 := by
      intro e i
      have m : Measurable fun ω : Rings d => (ω e.edge).1 :=
        measurable_fst.comp (measurable_pi_apply e.edge)
      exact measurableSet_setOf.1 (m (measurableSet_Ioi (a := i)))
    have mio : ∀ e : BoxEdge d N, ∀ i : ℕ,
        Measurable fun ω : Rings d => (ω e.edge).2 i ∈ Set.Ioo (0 : ℝ) 1 := fun e i =>
      measurableSet_setOf.1 (measurable_ringtime _ _ measurableSet_Ioo)
    have near : ∀ e e' : BoxEdge d N, ∀ i i' : ℕ,
        Measurable fun ω : Rings d => |(ω e.edge).2 i - (ω e'.edge).2 i'| ≤ 1 / (L : ℝ) :=
      fun e e' i i' => by
        have m : Measurable fun ω : Rings d => |(ω e.edge).2 i - (ω e'.edge).2 i'| :=
          continuous_abs.measurable.comp
            ((measurable_ringtime e.edge i).sub (measurable_ringtime e'.edge i'))
        exact measurableSet_setOf.1 (measurableSet_le m measurable_const)
    have m : MeasurableSet {ω : Rings d | Apart ω N (1 / L)} :=
      measurableSet_setOf.2 <| Measurable.and
        (Measurable.forall fun e => Measurable.forall fun i => (mc e i).imp (mio e i))
        (Measurable.forall fun e => Measurable.forall fun i => (mc e i).imp <|
          Measurable.forall fun e' => Measurable.forall fun i' => (mc e' i').imp <|
            (near e e' i i').imp measurable_const)
    exact m.compl
  have anti : Antitone fun L : ℕ => Close (d := d) N (L + 1) := by
    intro L L' h ω hω hA
    refine hω ⟨hA.1, fun e i hi e' i' hi' hle => hA.2 e i hi e' i' hi' (hle.trans ?_)⟩
    gcongr
  have null : (stirLaw d β) (⋂ L : ℕ, Close (d := d) N (L + 1)) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (ae_good d β))
    intro good
    rw [Set.mem_iInter] at hω
    set R : Finset (Σ _ : BoxEdge d N, ℕ) :=
      Finset.univ.sigma fun e => Finset.range (ω e.edge).1 with hR
    have ev : ∀ᶠ L : ℕ in atTop, ∀ r ∈ R, ∀ s ∈ R, r ≠ s →
        (1 : ℝ) / (L + 1 : ℕ) < |ringTime ω r - ringTime ω s| := by
      rw [eventually_all_finset]
      intro r _
      rw [eventually_all_finset]
      intro s _
      by_cases h : r = s
      · exact Eventually.of_forall fun _ c => absurd h c
      have ne : ringTime ω r ≠ ringTime ω s := by
        intro e
        obtain ⟨e1, e2⟩ := good.2 _ _ _ _ e
        have : r.1 = s.1 := by
          have h1 := congrArg Prod.fst e1
          have h2 := congrArg Prod.snd e1
          exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
        exact h (Sigma.ext this (heq_of_eq e2))
      have t : Tendsto (fun L : ℕ => (1 : ℝ) / (L + 1 : ℕ)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      filter_upwards [t.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 ne))] with L hL _
      exact hL
    obtain ⟨L, hL⟩ := ev.exists
    refine hω L ⟨fun e i _ => good.1 _ _, fun e i hi e' i' hi' hle => ?_⟩
    by_contra c
    have m1 : (⟨e, i⟩ : Σ _ : BoxEdge d N, ℕ) ∈ R := by simp [hR, hi]
    have m2 : (⟨e', i'⟩ : Σ _ : BoxEdge d N, ℕ) ∈ R := by simp [hR, hi']
    refine absurd (hL _ m1 _ m2 fun h => c ?_) (not_lt.2 hle)
    injection h with h1 h2
    exact ⟨h1, h2⟩
  have t := tendsto_measure_iInter_atTop (μ := stirLaw d β)
    (fun L => (meas (L + 1)).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [null] at t
  have t2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  rw [← tendsto_add_atTop_iff_nat 1]
  exact t2

theorem pin_test_proof (β : ℝ) (F : Finset (Box d N × ℝ))
    (hF : ∀ q ∈ F, q.2 ∈ Set.Ico (0 : ℝ) 1) (E : Set (Box d N × ℝ))
    (hE : E = ↑F ∨ E = boundary d N ∪ ↑F) (τ : ℝ) (hτ : τ ∈ Set.Ico (0 : ℝ) 1)
    (X : Finset (Box d N)) (hX : X.Nonempty) (hXE : ∀ x ∈ X, (x, τ) ∉ E) :
    (stirLaw d β).real {ω | ∀ x ∈ X, Misses ω N E (x, τ)} ≤
      meanReturn d β N E τ X ^ X.card := by
  classical
  set μ := stirLaw d β with hμ
  set ret := fun x => μ.real {ω | ReturnsFirst ω N E τ X x} with hret
  have key : ∀ L : ℕ, 0 < L → μ.real {ω | ∀ x ∈ X, Misses ω N E (x, τ)}
      ≤ (∏ x ∈ X, (ret x + μ.real (Close (d := d) N L))) + μ.real (Close (d := d) N L) := by
    intro L hL
    set G : Finset ℝ := (range L).image (fun k : ℕ => (k : ℝ) / L) ∪ insert τ (F.image Prod.snd)
      with hGdef
    have hGL : ∀ k < L, (k : ℝ) / L ∈ G := fun k hk =>
      mem_union_left _ (mem_image.2 ⟨k, mem_range.2 hk, rfl⟩)
    have hG : IsGrid G := by
      refine ⟨by simpa using hGL 0 hL, fun t ht => ?_⟩
      rcases mem_union.1 ht with ht | ht
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
        have hLR : (0 : ℝ) < L := by exact_mod_cast hL
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one hLR]
        exact_mod_cast mem_range.1 hk
      rcases mem_insert.1 ht with rfl | ht
      · exact hτ
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 ht
        exact hF q hq
    have hn := hG.card_pos
    have : NeZero G.card := ⟨hn.ne'⟩
    obtain ⟨cτ, hcτ, ecτ⟩ := exists_pt (G := G) (t := τ)
      (mem_union_right _ (mem_insert_self _ _))
    set c0 : Fin G.card := ⟨cτ, hcτ⟩ with hc0
    set p0 : Box d N × Fin G.card := (hX.choose, c0) with hp0
    set T : Finset (Box d N × Fin G.card) := X.image fun x => (x, c0) with hT
    set S : Finset (Box d N × Fin G.card) :=
      univ.filter (fun q => (q.1, pt G q.2) ∈ E) ∪ T with hS
    have hTS : T ⊆ S := subset_union_right
    set P := fun η => yardPerm (yg N G) (ya N G p0) (yb N G p0) η with hP
    set σ := fun η t => firstReturn (P η) S t with hσ
    -- the two inclusions of events
    have line : ∀ ω : Rings d, Apart ω N (1 / L) → ∀ x : Box d N, ∀ m : ℕ,
        (P (coins N G ω) ^ m) (x, c0)
          = (flow ω N (pt G ((cτ + m) % G.card))
              ((flow ω N 1 ^ ((cτ + m) / G.card)) (label ω N (x, τ))),
            Fin.ofNat G.card (cτ + m)) := by
      intro ω h x m
      have start : (P (coins N G ω) ^ cτ) (label ω N (x, τ), 0) = (x, c0) := by
        rw [hP]
        dsimp only
        rw [yard_pow hG hL hGL h, Nat.mod_eq_of_lt hcτ, Nat.div_eq_of_lt hcτ, pow_zero,
          Perm.one_apply, ecτ]
        refine Prod.ext ?_ (Fin.ext (Nat.mod_eq_of_lt hcτ))
        simp [label]
      rw [← start, ← Perm.mul_apply, ← pow_add, add_comm m]
      exact yard_pow hG hL hGL h p0 _ _
    have miss : ∀ ω : Rings d, Apart ω N (1 / L) → (∀ x ∈ X, Misses ω N E (x, τ)) →
        ∀ t ∈ T, σ (coins N G ω) t ∈ T := by
      intro ω h hm t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      have r := Yard.ret_len (P (coins N G ω)) S (hTS ht)
      have hfr : ∃ m, 0 < m ∧ (P (coins N G ω) ^ m) (x, c0) ∈ S := ⟨_, r.1, r.2.2.1⟩
      have mem : σ (coins N G ω) (x, c0) ∈ S := by
        simp only [hσ, firstReturn, dif_pos hfr]
        exact (Nat.find_spec hfr).2
      have val : σ (coins N G ω) (x, c0) = (P (coins N G ω) ^ Nat.find hfr) (x, c0) := by
        simp only [hσ, firstReturn, dif_pos hfr]
      rcases mem_union.1 mem with hp | hp
      swap
      · exact hp
      exfalso
      rw [val, line ω h] at hp
      have hp' := (mem_filter.1 hp).2
      set m := cτ + Nat.find hfr with hm'
      refine hm x hx _ hp' ?_
      have lab : label ω N (flow ω N (pt G (m % G.card))
            ((flow ω N 1 ^ (m / G.card)) (label ω N (x, τ))), pt G (Fin.ofNat G.card m))
          = (flow ω N 1 ^ (m / G.card)) (label ω N (x, τ)) := by
        have : (Fin.ofNat G.card m).val = m % G.card := rfl
        rw [this]
        exact Equiv.symm_apply_apply _ _
      rw [lab]
      exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have back : ∀ ω : Rings d, Apart ω N (1 / L) → ∀ x ∈ X,
        σ (coins N G ω) (x, c0) ∈ T → ReturnsFirst ω N E τ X x := by
      intro ω h x hx hmem
      have htT : (x, c0) ∈ T := mem_image.2 ⟨x, hx, rfl⟩
      have r := Yard.ret_len (P (coins N G ω)) S (hTS htT)
      have hfr : ∃ m, 0 < m ∧ (P (coins N G ω) ^ m) (x, c0) ∈ S := ⟨_, r.1, r.2.2.1⟩
      have val : σ (coins N G ω) (x, c0) = (P (coins N G ω) ^ Nat.find hfr) (x, c0) := by
        simp only [hσ, firstReturn, dif_pos hfr]
      rw [val] at hmem
      obtain ⟨y, hy, ey⟩ := mem_image.1 hmem
      set m0 := Nat.find hfr with hm0
      rw [line ω h] at ey
      have copy : (cτ + m0) % G.card = cτ := by
        have := congrArg (fun q : Box d N × Fin G.card => q.2.val) ey
        exact this.symm
      set k := (cτ + m0) / G.card with hk
      have total : G.card * k + cτ = cτ + m0 := by
        have := Nat.div_add_mod (cτ + m0) G.card
        rwa [copy] at this
      have kpos : 0 < k := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        have := (Nat.find_spec hfr).1
        rw [h0, mul_zero] at total
        omega
      set z := label ω N (x, τ) with hz
      have yx : flow ω N τ ((flow ω N 1 ^ k) z) = y := by
        have := congrArg Prod.fst ey
        rw [copy, ecτ] at this
        exact this.symm
      refine ⟨k, kpos, ⟨y, hy, ?_⟩, fun e he j hj1 hj2 hje => ?_⟩
      · show _ = (flow ω N τ)⁻¹ y
        rw [← yx]; exact (Equiv.symm_apply_apply _ _).symm
      -- no yard point of the line before the return is a pin
      have free : ∀ i, cτ < i → i < cτ + m0 →
          (flow ω N (pt G (i % G.card)) ((flow ω N 1 ^ (i / G.card)) z),
            Fin.ofNat G.card i) ∉ S := by
        intro i h1 h2 hmemS
        have e1 := line ω h x (i - cτ)
        rw [show cτ + (i - cτ) = i by omega, ← hz] at e1
        rw [← e1] at hmemS
        exact Nat.find_min hfr (show i - cτ < m0 by omega) ⟨by omega, hmemS⟩
      have divmod : ∀ (j c : ℕ), c < G.card →
          (G.card * j + c) % G.card = c ∧ (G.card * j + c) / G.card = j := by
        intro j c hc
        have := (Nat.div_mod_unique hn (a := G.card * j + c) (c := c) (d := j)).2
          ⟨by omega, hc⟩
        exact ⟨this.2, this.1⟩
      -- a pin at a grid time strictly between start and return is impossible
      have nogrid : ∀ (j' c : ℕ), c < G.card → cτ < G.card * j' + c →
          G.card * j' + c < cτ + m0 →
          (flow ω N (pt G c) ((flow ω N 1 ^ j') z), pt G c) ∉ E := by
        intro j' c hc h1 h2 hmemE
        have f := free _ h1 h2
        rw [(divmod j' c hc).1, (divmod j' c hc).2] at f
        refine f (mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩))
        have : (Fin.ofNat G.card (G.card * j' + c)).val = c := (divmod j' c hc).1
        rw [this]
        exact hmemE
      have pos : flow ω N e.2 ((flow ω N 1 ^ j) z) = e.1 := by
        rw [hje]; exact Equiv.apply_symm_apply _ _
      have hτ0 := hτ.1
      have hτ1 := hτ.2
      rcases hE with hE | hE
      all_goals rw [hE] at he
      all_goals
        have pinF : e ∈ (F : Set (Box d N × ℝ)) → False := by
          intro heF
          have hFe := hF e heF
          obtain ⟨c, hc, ec⟩ := exists_pt (G := G) (t := e.2)
            (mem_union_right _ (mem_insert_of_mem (mem_image_of_mem _ heF)))
          have i1 : cτ < G.card * j + c := by
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · have : pt G cτ < pt G c := by
                rw [ecτ, ec]; simpa using hj1
              have : cτ < c := by
                by_contra hh
                exact absurd ((pt_le_iff hG hc.le hcτ.le).2 (not_lt.1 hh)) (not_le.2 this)
              omega
            · have := Nat.le_mul_of_pos_right G.card hjpos
              omega
          have i2 : G.card * j + c < cτ + m0 := by
            rw [← total]
            have hjk : j ≤ k := by
              have : (j : ℝ) < k + 1 := by linarith [hFe.1]
              exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
            rcases hjk.eq_or_lt with rfl | hlt
            · have : pt G c < pt G cτ := by
                rw [ecτ, ec]
                have := hj2
                linarith
              have : c < cτ := by
                by_contra hh
                exact absurd ((pt_le_iff hG hcτ.le hc.le).2 (not_lt.1 hh)) (not_le.2 this)
              omega
            · have h1 := Nat.mul_le_mul_left G.card (Nat.succ_le_of_lt hlt)
              rw [Nat.mul_succ] at h1
              omega
          refine nogrid j c hc i1 i2 ?_
          rw [ec, pos, hE]
          first
            | exact heF
            | exact Or.inr heF
      · exact pinF he
      rcases he with hb | heF
      swap
      · exact pinF heF
      -- the boundary: the line holds its site through a grid time
      obtain ⟨hbx, hu0, hu1⟩ := hb
      have hxE : ∀ x' ∈ X, ¬ ∃ q, |(x' : Box d N).1 q| = (N : ℤ) := by
        intro x' hx' hb'
        refine hXE x' hx' ?_
        rw [hE]
        exact Or.inl ⟨hb', hτ.1, hτ.2.le⟩
      -- a grid time `(j', c)` where the line is at the same site
      obtain ⟨j', c, hc, hsite, hlo, hhi⟩ : ∃ j' c, c < G.card ∧
          flow ω N (pt G c) ((flow ω N 1 ^ j') z) = e.1 ∧
          cτ ≤ G.card * j' + c ∧ G.card * j' + c ≤ cτ + m0 := by
        have lower : ∀ c < G.card, ∀ j' : ℕ, τ ≤ j' + pt G c → cτ ≤ G.card * j' + c := by
          intro c hc j' hle
          rcases Nat.eq_zero_or_pos j' with rfl | hjpos
          · have : pt G cτ ≤ pt G c := by rw [ecτ]; simpa using hle
            have := (pt_le_iff hG hcτ.le hc.le).1 this
            omega
          · have := Nat.le_mul_of_pos_right G.card hjpos
            omega
        have upper : ∀ c < G.card, ∀ j' : ℕ, (j' : ℝ) + pt G c ≤ τ + k →
            G.card * j' + c ≤ cτ + m0 := by
          intro c hc j' hle
          rw [← total]
          have c00 := pt_nonneg hG hc.le
          have hjk : j' ≤ k := by
            have : (j' : ℝ) < k + 1 := by linarith
            exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
          rcases hjk.eq_or_lt with rfl | hlt
          · have : pt G c ≤ pt G cτ := by rw [ecτ]; linarith
            have := (pt_le_iff hG hc.le hcτ.le).1 this
            omega
          · have h1 := Nat.mul_le_mul_left G.card (Nat.succ_le_of_lt hlt)
            rw [Nat.mul_succ] at h1
            omega
        rcases hu0.eq_or_lt with h0 | h0
        · have p0' : pt G 0 = e.2 := by rw [pt_zero hG, h0]
          refine ⟨j, 0, hn, ?_, lower 0 hn j ?_, upper 0 hn j ?_⟩
          · rw [p0']; exact pos
          · rw [p0']; exact hj1.le
          · rw [p0']; exact hj2.le
        obtain ⟨c, hc, hcell⟩ := exists_cell hG h0 hu1
        have len := cell_length hG hL hGL hc
        have step : pt G c ≤ pt G (c + 1) := (pt_strictMono hG (Nat.lt_succ_self _) hc).le
        by_cases hex : ∃ s ∈ boxRings ω N e.2, pt G c < ringTime ω s
        · obtain ⟨s, hs, hlt⟩ := hex
          obtain ⟨s1, -, s3⟩ := mem_boxRings.1 hs
          have same : flow ω N (pt G (c + 1)) = flow ω N e.2 := by
            refine flow_no_ring ω hcell.2 fun s' hs' => ?_
            obtain ⟨t1, -, t3⟩ := mem_boxRings.1 hs'
            by_contra hn'
            rw [not_le] at hn'
            have : |(ω s'.1.edge).2 s'.2 - (ω s.1.edge).2 s.2| ≤ 1 / L := by
              have a1 := hcell.1
              have a2 := hcell.2
              unfold ringTime at hlt s3 t3 hn'
              rw [abs_le]
              constructor <;> linarith
            obtain ⟨g1, g2⟩ := h.2 s'.1 s'.2 t1 s.1 s.2 s1 this
            have : s' = s := Sigma.ext g1 (heq_of_eq g2)
            rw [this] at hn'
            exact absurd s3 (not_le.2 hn')
          -- the end of the cell, possibly the start of the next round
          rcases Nat.lt_or_ge (c + 1) G.card with hc1 | hc1
          · have ub : (j : ℝ) + pt G (c + 1) ≤ τ + k := by
              by_contra hn'
              rw [not_le] at hn'
              have : τ + k = j + pt G (c + 1) ∨ True := Or.inr trivial
              have hjk : (j : ℤ) - k = 0 ∨ (j : ℤ) - k = -1 ∨ (j : ℤ) - k ≤ -2 ∨
                  1 ≤ (j : ℤ) - k := by omega
              have b1 := pt_le_one hG hc1.le
              have a0 := pt_nonneg hG hc.le
              have jk : j ≤ k := by
                have : (j : ℝ) < k + 1 := by linarith
                exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
              rcases jk.eq_or_lt with rfl | jk'
              · have q1 : pt G c < pt G cτ := by
                  rw [ecτ]; have := hcell.1; linarith
                have q2 : pt G cτ < pt G (c + 1) := by rw [ecτ]; linarith
                have r1 : c < cτ := by
                  by_contra hh
                  exact absurd ((pt_le_iff hG hcτ.le hc.le).2 (not_lt.1 hh)) (not_le.2 q1)
                have r2 : cτ < c + 1 := by
                  by_contra hh
                  exact absurd ((pt_le_iff hG hc1.le hcτ.le).2 (not_lt.1 hh)) (not_le.2 q2)
                omega
              · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast jk'
                linarith
            refine ⟨j, c + 1, hc1, ?_, lower _ hc1 j ?_, upper _ hc1 j ub⟩
            · rw [same]; exact pos
            · linarith [hcell.2]
          · have ec1 : c + 1 = G.card := by omega
            have p1 : pt G (c + 1) = 1 := by rw [ec1, pt_card]
            have e2le : e.2 ≤ 1 := hu1
            have ub : ((j + 1 : ℕ) : ℝ) + pt G 0 ≤ τ + k := by
              rw [pt_zero hG]
              push_cast
              have jk : j < k := by
                by_contra hh
                have : (k : ℝ) ≤ j := by exact_mod_cast not_lt.1 hh
                have q1 : pt G c < pt G cτ := by
                  rw [ecτ]; have := hcell.1; linarith
                have r1 : c < cτ := by
                  by_contra hh'
                  exact absurd ((pt_le_iff hG hcτ.le hc.le).2 (not_lt.1 hh')) (not_le.2 q1)
                omega
              have : (j : ℝ) + 1 ≤ k := by exact_mod_cast jk
              linarith
            refine ⟨j + 1, 0, hn, ?_, lower 0 hn _ ?_, upper 0 hn _ ub⟩
            · have e1 : flow ω N 1 = flow ω N e.2 := by rw [← p1]; exact same
              rw [pt_zero hG, flow_zero, Perm.one_apply, pow_succ', Perm.mul_apply]
              exact (congrArg (fun F : Perm (Box d N) => F ((flow ω N 1 ^ j) z)) e1).trans pos
            · rw [pt_zero hG]; push_cast; linarith
        · have same : flow ω N e.2 = flow ω N (pt G c) := by
            refine flow_no_ring ω hcell.1.le fun s hs => ?_
            by_contra hn'
            exact hex ⟨s, hs, not_le.1 hn'⟩
          have lb : τ ≤ j + pt G c := by
            by_contra hn'
            rw [not_le] at hn'
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · have q1 : pt G c < pt G cτ := by rw [ecτ]; simpa using hn'
              have q2 : pt G cτ < pt G (c + 1) := by
                rw [ecτ]
                have := hcell.2
                simp only [Nat.cast_zero, zero_add] at hj1
                linarith
              have r1 : c < cτ := by
                by_contra hh
                exact absurd ((pt_le_iff hG hcτ.le hc.le).2 (not_lt.1 hh)) (not_le.2 q1)
              have r2 : cτ < c + 1 := by
                by_contra hh
                exact absurd ((pt_le_iff hG (show c + 1 ≤ G.card by omega) hcτ.le).2
                  (not_lt.1 hh)) (not_le.2 q2)
              omega
            · have : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
              linarith [pt_nonneg hG hc.le]
          refine ⟨j, c, hc, ?_, lower c hc j lb, upper c hc j ?_⟩
          · rw [← same]; exact pos
          · linarith [hcell.1]
      -- the grid time is neither the start nor the return
      have ne1 : G.card * j' + c ≠ cτ := by
        intro hh
        have d1 := divmod j' c hc
        rw [hh, Nat.mod_eq_of_lt hcτ, Nat.div_eq_of_lt hcτ] at d1
        rw [← d1.1, ← d1.2, pow_zero, Perm.one_apply, ecτ] at hsite
        have : e.1 = x := by
          rw [← hsite, hz]; exact Equiv.apply_symm_apply _ _
        exact hxE x hx (this ▸ hbx)
      have ne2 : G.card * j' + c ≠ cτ + m0 := by
        intro hh
        have d1 := divmod j' c hc
        rw [hh, copy, ← hk] at d1
        rw [← d1.1, ← d1.2, ecτ, yx] at hsite
        exact hxE y hy (hsite ▸ hbx)
      refine nogrid j' c hc (lt_of_le_of_ne hlo (Ne.symm ne1)) (lt_of_le_of_ne hhi ne2) ?_
      rw [hE, hsite]
      exact Or.inl ⟨hbx, pt_nonneg hG hc.le, pt_le_one hG hc.le⟩
    -- probabilities
    have hw := yw_mem (d := d) N G β
    set Y := univ.filter fun η => ∀ t ∈ T, σ η t ∈ T with hY
    set Yx := fun x => univ.filter fun η => σ η (x, c0) ∈ T with hYx
    have step1 : μ.real {ω | ∀ x ∈ X, Misses ω N E (x, τ)}
        ≤ (∑ η ∈ Y, coinProb (yw N G β) η) + μ.real (Close (d := d) N L) := by
      have total : ∑ η, coinProb (yw (d := d) N G β) η = 1 := by
        unfold coinProb
        rw [← Fintype.prod_sum (fun j (b : Bool) => if b = true then yw (d := d) N G β j
          else 1 - yw (d := d) N G β j)]
        exact prod_eq_one fun j _ => by simp
      have compl := sum_coinProb_le (d := d) (N := N) hG β Yᶜ
      have sub : {ω | ∀ x ∈ X, Misses ω N E (x, τ)}
          ⊆ {ω | coins N G ω ∈ Yᶜ}ᶜ ∪ Close (d := d) N L := by
        intro ω hω
        by_cases h : Apart ω N (1 / L)
        swap
        · exact Or.inr h
        left
        have : coins N G ω ∈ Y := mem_filter.2 ⟨mem_univ _, miss ω h hω⟩
        simpa using this
      have mc : MeasurableSet {ω : Rings d | coins N G ω ∈ Yᶜ} := by
        have mc : Measurable fun ω : Rings d => coins N G ω := by
          refine measurable_pi_iff.2 fun j => ?_
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp only [coins, Fin.snoc_last]; exact measurable_const
          · simp only [coins, Fin.snoc_castSucc]
            refine measurable_to_bool ?_
            have : (fun ω : Rings d =>
                  decide (ω (slot N G j).2.edge ∈ Occ (cell G (slot N G j).1))) ⁻¹' {true}
                = (fun ω : Rings d => ω (slot N G j).2.edge)
                  ⁻¹' Occ (cell G (slot N G j).1) := by
              ext ω; simp
            rw [this]
            exact measurable_pi_apply _ (measurableSet_occ measurableSet_Ioc)
        exact mc (Finset.measurableSet _)
      have := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
      rw [probReal_compl_eq_one_sub mc] at this
      have e := sum_add_sum_compl Y (coinProb (yw (d := d) N G β))
      rw [total] at e
      linarith
    have step2 : ∀ x ∈ X, ∑ η ∈ Yx x, coinProb (yw N G β) η
        ≤ ret x + μ.real (Close (d := d) N L) := by
      intro x hx
      refine (sum_coinProb_le hG β (Yx x)).trans ?_
      refine (measureReal_mono (μ := μ) (s₂ := {ω | ReturnsFirst ω N E τ X x}
        ∪ Close (d := d) N L) fun ω hω => ?_).trans (measureReal_union_le _ _)
      by_cases h : Apart ω N (1 / L)
      swap
      · exact Or.inr h
      left
      exact back ω h x hx (mem_filter.1 hω).2
    have nd := yard_negdep (yg N G) (ya N G p0) (yb N G p0) (yw N G β) hw S T hTS
      (fun v => if v ∈ T then 1 else 0) (fun v => by split <;> norm_num)
    have lhs : ∑ η, coinProb (yw (d := d) N G β) η *
          ∏ t ∈ T, (if firstReturn (yardPerm (yg N G) (ya N G p0) (yb N G p0) η) S t ∈ T
            then (1 : ℝ) else 0)
        = ∑ η ∈ Y, coinProb (yw N G β) η := by
      rw [hY, sum_filter]
      refine sum_congr rfl fun η _ => ?_
      rw [prod_boole]
      simp only [hσ, hP, mul_ite, mul_one, mul_zero]
    have rhs : ∏ t ∈ T, ∑ η, coinProb (yw (d := d) N G β) η *
          (if firstReturn (yardPerm (yg N G) (ya N G p0) (yb N G p0) η) S t ∈ T
            then (1 : ℝ) else 0)
        = ∏ x ∈ X, ∑ η ∈ Yx x, coinProb (yw N G β) η := by
      rw [hT, prod_image fun a _ b _ h => (Prod.mk.inj h).1]
      refine prod_congr rfl fun x _ => ?_
      rw [hYx, sum_filter]
      refine sum_congr rfl fun η _ => ?_
      simp only [hσ, hP, hT, mul_ite, mul_one, mul_zero]
    rw [lhs, rhs] at nd
    refine step1.trans (add_le_add (nd.trans ?_) le_rfl)
    refine Finset.prod_le_prod₀ (fun x _ => sum_nonneg fun η _ => ?_) step2
    refine prod_nonneg fun j _ => ?_
    split
    · exact (hw j).1
    · exact sub_nonneg.2 (hw j).2
  -- let the mesh go to zero
  have lim : Tendsto (fun L : ℕ => (∏ x ∈ X, (ret x + μ.real (Close (d := d) N L)))
      + μ.real (Close (d := d) N L)) atTop (𝓝 ((∏ x ∈ X, (ret x + 0)) + 0)) :=
    (tendsto_finsetProd _ fun x _ => tendsto_const_nhds.add (tendsto_close N β)).add
      (tendsto_close N β)
  simp only [add_zero] at lim
  have bound : μ.real {ω | ∀ x ∈ X, Misses ω N E (x, τ)} ≤ ∏ x ∈ X, ret x :=
    ge_of_tendsto lim (by filter_upwards [eventually_gt_atTop 0] with L hL using key L hL)
  refine bound.trans ?_
  -- the geometric mean is at most the arithmetic mean
  have hcard : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have r0 : ∀ x ∈ X, 0 ≤ ret x := fun x _ => measureReal_nonneg
  have am := Real.geom_mean_le_arith_mean_weighted X (fun _ => (X.card : ℝ)⁻¹) ret
    (fun _ _ => inv_nonneg.2 hcard.le)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']) r0
  rw [Real.finsetProd_rpow X ret r0, ← mul_sum] at am
  have := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg r0) _) am X.card
  rw [Real.rpow_inv_natCast_pow (prod_nonneg r0) hX.card_pos.ne'] at this
  refine this.trans (le_of_eq ?_)
  unfold meanReturn
  rw [div_eq_inv_mul]

end RandomStirring
