/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Revealed

/-!
# Copied cells, contacts, and the new route (Proposition 8.1 of chapter 1)

A nearly shortest route of the old map is moved up, if it starts at the first source, or kept, if it
starts at the second one. Where the cells are copied it is a route of the new map. Elsewhere a cell
with a contact is nearby, and the route goes along its fence.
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

/-! ### The level of a cell -/

/-- A regular cell stays regular at the next scale. -/
lemma reg_succ {V : Set ℂ} (hfin : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) {j : ℕ} {q : ℤ × ℤ}
    (h : Reg V j q) : Reg V (j + 1) q := by
  have two : sa (j + 1) = 2 * sa j := by
    rw [sa_eq, sa_eq, pow_succ]
    ring
  have one := one_le_sa j
  refine ⟨?_, fun i hi => h.2 i (le_trans (Nat.le_succ j) hi)⟩
  obtain ⟨⟨s, s10, hs, occ⟩, few⟩ := h.1
  refine ⟨⟨s, s10, hs.trans (sa_mono (Nat.le_succ j)), occ⟩, ?_⟩
  have ring := (h.2 j le_rfl).2
  have fin : ∀ A : Set ℂ, Bornology.IsBounded A → (V ∩ A).Finite := by
    intro A hA
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 hA
    exact (hfin R).subset (inter_subset_inter_right _ hR)
  have sub : V ∩ ball (xc q) (sa (j + 1))
      ⊆ V ∩ ball (xc q) (sa j) ∪ V ∩ (ball (xc q) (4 * sa j) \ ball (xc q) (sa j)) := by
    rintro v ⟨hv, hb⟩
    by_cases c : v ∈ ball (xc q) (sa j)
    · exact Or.inl ⟨hv, c⟩
    refine Or.inr ⟨hv, ball_subset_ball ?_ hb, c⟩
    rw [two]
    linarith
  have card := ncard_le_ncard sub ((fin _ isBounded_ball).union
    (fin _ (isBounded_ball.subset sdiff_subset)))
  refine card.trans ((ncard_union_le _ _).trans ((add_le_add few ring).trans ?_))
  have s0 : 0 ≤ sa j ^ 3 := pow_nonneg (by linarith) _
  refine Nat.le_floor ?_
  have f := Nat.floor_le s0
  rw [two]
  push_cast
  have e : (2 * sa j) ^ 3 = 8 * sa j ^ 3 := by ring
  linarith

lemma reg_mono {V : Set ℂ} (hfin : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) {i j : ℕ} (hij : i ≤ j)
    {q : ℤ × ℤ} (h : Reg V i q) : Reg V j q := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact reg_succ hfin ih

/-- The least scale from `j₀` on at which the cell is regular. -/
noncomputable def lev (j₀ : ℕ) (V : Set ℂ) (q : ℤ × ℤ) : ℕ := sInf {j | j₀ ≤ j ∧ Reg V j q}

lemma lev_spec {j₀ : ℕ} {V : Set ℂ} {q : ℤ × ℤ} (h : ∃ j, Reg V j q)
    (hfin : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) :
    j₀ ≤ lev j₀ V q ∧ Reg V (lev j₀ V q) q := by
  obtain ⟨j, hj⟩ := h
  have ne : {j | j₀ ≤ j ∧ Reg V j q}.Nonempty :=
    ⟨max j j₀, le_max_right _ _, reg_mono hfin (le_max_left _ _) hj⟩
  exact Nat.sInf_mem ne

/-! ### Moving edges -/

/-- An edge which meets a cell with no large holes is an edge for points which agree nearby. -/
lemma onEdge_agree {M : Map} {V' : Set ℂ} (hE : IsNetworkRule M.E) {q : ℤ × ℤ} {s : ℝ}
    (s10 : 10 ≤ s) (occ : Occ M.V q s)
    (ag : M.V ∩ ball (xc q) (22 * s) = V' ∩ ball (xc q) (22 * s)) {a b : ℂ} (ha : a ∈ csq q)
    (e : OnEdge M a b) : OnEdge { M with V := V' } a b := by
  obtain ⟨x, y, hx, hy, h, pa, pb⟩ := e
  have za := dist_le_of_csq ha
  have near := occ.near s10 hE h pa za
  have inside : ∀ v ∈ M.V, dist v (xc q) ≤ 7 * s → v ∈ V' := by
    intro v hv d
    have m : v ∈ M.V ∩ ball (xc q) (22 * s) := ⟨hv, mem_ball.2 (by linarith)⟩
    exact (ag ▸ m).1
  exact ⟨x, y, inside x hx near.1, inside y hy near.2, adj_of_agree hE s10 occ ag h pa za, pa, pb⟩

/-- The shift of a source. -/
noncomputable def shiftOf (win : Bool) : ℂ := if win then Complex.I else 0

/-- The cell whose content could take the place of the copy. -/
def other (win : Bool) (v : ℤ × ℤ) : ℤ × ℤ := if win then v + (0, 1) else v - (0, 1)

variable (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ) (S : Sources)
  (c z : ℤ × ℤ → Law.Config)

/-- The contents after the exploration. -/
noncomputable def moved : ℤ × ℤ → Law.Config := final (strat E N μ K S) c z

variable {E N μ K S c z}

/-- All cells near `q` arrive at their places. -/
def Copied (h : Nice E N μ K S c) (win : Bool) (q : ℤ × ℤ) : Prop :=
  ∀ v ∈ nbr q (22 * s0 h q), (∃ m, item E N μ K S c m = (v, win)) ∧
    ∀ m, item E N μ K S c m ≠ (other win v, !win)

/-- The new points around a copied cell are the old ones, moved. -/
lemma moved_copied (h : Nice E N μ K S c) {win : Bool} {q : ℤ × ℤ} (cp : Copied h win q) {u : ℂ}
    (hu : dist u (xc q + shiftOf win) < 22 * s0 h q) :
    u ∈ Law.glue (moved E N μ K S c z) ↔ u - shiftOf win ∈ Law.glue c := by
  have m1 : dist (u - shiftOf win) (xc q) < 22 * s0 h q := by
    have e : dist (u - shiftOf win) (xc q) = dist u (xc q + shiftOf win) := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub, add_comm (shiftOf win)]
    rwa [e]
  have mem := tileOf_mem_nbr m1
  have key : ∀ (w : ℤ × ℤ), tileOf (u - shiftOf win) = w →
      moved E N μ K S c z (tileOf u) = c w → corner (tileOf u) = corner w + shiftOf win →
      (u ∈ Law.glue (moved E N μ K S c z) ↔ u - shiftOf win ∈ Law.glue c) := by
    intro w e1 e2 e3
    change u - corner (tileOf u) ∈ (moved E N μ K S c z (tileOf u)).1
      ↔ u - shiftOf win - corner (tileOf (u - shiftOf win))
          ∈ (c (tileOf (u - shiftOf win))).1
    rw [e1, e2, e3, sub_add_eq_sub_sub, sub_right_comm]
  obtain ⟨⟨m, hm⟩, no⟩ := cp _ mem
  have cI : corner (0, 1) = Complex.I := by
    apply Complex.ext <;> simp [corner]
  cases win
  · have e0 : u - shiftOf false = u := by simp [shiftOf]
    rw [e0] at hm no
    refine key (tileOf u) (by rw [e0]) ?_ (by simp [shiftOf])
    exact final_same E N μ K S c z hm no
  · have t : tileOf (u - shiftOf true) = tileOf u - (0, 1) := by
      change tileOf (u - Complex.I) = _
      rw [← cI, tileOf_sub_corner]
    have tu : tileOf u = tileOf (u - shiftOf true) + (0, 1) := by rw [t, sub_add_cancel]
    refine key (tileOf (u - shiftOf true)) rfl ?_ ?_
    · rw [tu]
      exact final_above E N μ K S c z hm no
    · change corner (tileOf u) = corner (tileOf (u - shiftOf true)) + Complex.I
      rw [tu, ← cI]
      apply Complex.ext <;> simp [corner]

/-- A step in a copied cell is a step of the new map, not dearer. -/
lemma step_copied (h : Nice E N μ K S c) {win : Bool} {q : ℤ × ℤ} (cp : Copied h win q) {a b : ℂ}
    (s : Step (mapOf E N μ K (Law.glue c)) a b) (ha : a ∈ csq q) :
    Step (mapOf E N μ K (Law.glue (moved E N μ K S c z))) (a + shiftOf win) (b + shiftOf win) ∧
      stepCost (mapOf E N μ K (Law.glue (moved E N μ K S c z))) (a + shiftOf win)
          (b + shiftOf win) ≤ stepCost (mapOf E N μ K (Law.glue c)) a b := by
  set v : ℂ := shiftOf win with hv
  set M := mapOf E N μ K (Law.glue c) with hM
  set M' := mapOf E N μ K (Law.glue (moved E N μ K S c z)) with hM'
  have vr : v.re = 0 := by
    rw [hv]
    cases win <;> simp [shiftOf]
  have valid : Valid M := h.valid' _
  have valid' : Valid M' := h.valid' _
  have s10 : (10 : ℝ) ≤ s0 h q := by exact_mod_cast (s0_spec h q).1
  set q' : ℤ × ℤ := if win then q + (0, 1) else q with hq'
  have xq : xc q' = xc q + v := by
    rw [hq', hv]
    cases win
    · simp [shiftOf]
    · apply Complex.ext <;> simp [xc, shiftOf] <;> ring
  have aq : a + v ∈ csq q' := by
    rw [hq', hv]
    cases win
    · simpa [shiftOf] using ha
    · obtain ⟨h1, h2, h3, h4⟩ := ha
      change _ ∧ _ ∧ _ ∧ _
      simp only [shiftOf, if_true, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        add_zero, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one, Int.cast_zero]
      exact ⟨h1, h2, by linarith, by linarith⟩
  have occ1 : Occ (shift M v).V q' (s0 h q) := by
    intro w hw
    have wq : w - v ∈ ball (xc q) (20 * s0 h q) := by
      have e : dist (w - v) (xc q) = dist w (xc q') := by
        rw [xq, dist_eq_norm, dist_eq_norm, sub_sub, add_comm v]
      rw [mem_ball, e]
      exact hw
    obtain ⟨u, hu, e⟩ := (s0_spec h q).2 (w - v) wq
    refine ⟨u + v, ⟨u, hu, rfl⟩, ?_⟩
    have e1 : u + v - xc q' = u - xc q := by rw [xq, add_sub_add_right_eq_sub]
    have e2 : w - xc q' = w - v - xc q := by rw [xq, sub_sub, add_comm v]
    rw [e1, e2]
    exact e
  have ag : (shift M v).V ∩ ball (xc q') (22 * s0 h q)
      = M'.V ∩ ball (xc q') (22 * s0 h q) := by
    ext u
    refine and_congr_left fun hu => ?_
    have hu' : dist u (xc q + v) < 22 * s0 h q := xq ▸ mem_ball.1 hu
    have img : u ∈ (shift M v).V ↔ u - v ∈ Law.glue c := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [add_sub_cancel_right]
      · exact fun hw => ⟨u - v, hw, sub_add_cancel _ _⟩
    exact img.trans (moved_copied h cp hu').symm
  have edge : OnEdge M a b → OnEdge M' (a + v) (b + v) := by
    intro e
    exact onEdge_agree (M := shift M v) (V' := M'.V) h.rule s10 occ1 ag aq
      (onEdge_shift (M := M) (v := v) h.rule e)
  have st : Step M' (a + v) (b + v) := by
    refine ⟨(strip_shift (M := M') (v := v) vr).2 s.1,
      (strip_shift (M := M') (v := v) vr).2 s.2.1, s.2.2.imp edge fun f => ?_⟩
    unfold OnFace at f ⊢
    simp only [Complex.add_re, vr, add_zero]
    exact f
  refine ⟨st, ?_⟩
  by_cases e : OnEdge M a b
  · unfold stepCost
    rw [if_pos e, if_pos (edge e), dist_add_right]
    exact le_rfl
  · have c1 : stepCost M a b = M.K * dist a b := if_neg e
    rw [c1]
    refine (stepCost_le valid' _ _).trans ?_
    rw [dist_add_right]
    exact le_rfl

/-! ### Contacts -/

/-- The scale of a charged cell. -/
noncomputable def big (j₀ : ℕ) (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ) (S : Sources)
    (c z : ℤ × ℤ → Law.Config) (q : ℤ × ℤ) : ℕ :=
  max (lev j₀ (Law.glue c) q) (lev j₀ (Law.glue (moved E N μ K S c z)) q) + 2

/-- The cell is charged: it is in the strip and there is a contact at its scale. -/
def Charged (j₀ : ℕ) (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ) (S : Sources)
    (c z : ℤ × ℤ → Law.Config) (q : ℤ × ℤ) : Prop :=
  (0 ≤ q.1 ∧ q.1 < N) ∧ Reg (Law.glue c) (big j₀ E N μ K S c z q) q ∧
    Contact (mapOf E N μ K (Law.glue c)) S (xc q) (sa (big j₀ E N μ K S c z q))
      (sa (big j₀ E N μ K S c z q) ^ 6)

/-- What the pointwise bound assumes. -/
structure Both (j₀ : ℕ) (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ) (S : Sources)
    (c z : ℤ × ℤ → Law.Config) : Prop where
  nice : Nice E N μ K S c
  general : GeneralPosition (Law.glue (moved E N μ K S c z))
  reg : ∀ q, ∃ j, Reg (Law.glue c) j q
  reg' : ∀ q, ∃ j, Reg (Law.glue (moved E N μ K S c z)) j q
  price : 1000 * K ≤ sa j₀

variable {j₀ : ℕ}

lemma s0_le_lev (h : Nice E N μ K S c) {q : ℤ × ℤ} {j : ℕ} (hj : Reg (Law.glue c) j q) :
    22 * (s0 h q : ℝ) ≤ sa j := by
  obtain ⟨s, s10, hs, occ⟩ := hj.1.1
  have le : (s0 h q : ℝ) ≤ s := by exact_mod_cast s0_le h s10 occ
  linarith

/-- **A cell which is not copied has a charged cell nearby.** -/
lemma charge (h : Both j₀ E N μ K S c z) (win : Bool) {q : ℤ × ℤ} (q0 : 0 ≤ q.1) (qN : q.1 < N)
    {a : ℂ} (ha : a ∈ csq q) (ma : OnMap (mapOf E N μ K (Law.glue c)) a)
    (type : ∀ y, y = a →
      (if win then d (mapOf E N μ K (Law.glue c)) S.o₁ y + S.c₁
          < d (mapOf E N μ K (Law.glue c)) S.o₂ y + S.c₂
        else d (mapOf E N μ K (Law.glue c)) S.o₂ y + S.c₂
          < d (mapOf E N μ K (Law.glue c)) S.o₁ y + S.c₁))
    {g : ℝ} (hg : g ≤ 1) (low : pot (mapOf E N μ K (Law.glue c)) S a
      + toRight (mapOf E N μ K (Law.glue c)) a < best (mapOf E N μ K (Law.glue c)) S + g)
    (ncp : ¬ Copied h.nice win q) :
    ∃ y, Charged j₀ E N μ K S c z y ∧ ∀ u ∈ csq q,
      dist (u + shiftOf win) (xc y) ≤ 145 / 100 * sa (big j₀ E N μ K S c z y) := by
  classical
  set V := Law.glue c with hV
  set M := mapOf E N μ K V with hM
  have hfin : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite :=
    PoissonContent.randomPoints.locFin c
  -- a cell of the other source near `q`
  have found : ∃ w m, item E N μ K S c m = (w, !win) ∧
      dist (xc w) (xc q) < 22 * s0 h.nice q + 2 := by
    obtain ⟨m0, hm0⟩ := eventually_known h.nice q0 qN ha ma
    simp only [Copied, not_forall] at ncp
    obtain ⟨v, hv, bad⟩ := ncp
    have dv := mem_nbr.1 hv
    by_cases lab : ∃ m, item E N μ K S c m = (v, win)
    · have : ¬ ∀ m, item E N μ K S c m ≠ (other win v, !win) := fun c' => bad ⟨lab, c'⟩
      rw [not_forall] at this
      obtain ⟨m, hm⟩ := this
      rw [not_not] at hm
      refine ⟨_, m, hm, ?_⟩
      have d1 : dist (xc (other win v)) (xc v) ≤ 1 := by
        have cI : ∀ w : ℤ × ℤ, dist (xc (w + (0, 1))) (xc w) = 1 := by
          intro w
          have e : xc (w + (0, 1)) - xc w = Complex.I := by
            apply Complex.ext <;> simp [xc] <;> ring
          rw [dist_eq_norm, e, Complex.norm_I]
        cases win
        · change dist (xc (v - (0, 1))) (xc v) ≤ 1
          have := cI (v - (0, 1))
          rw [sub_add_cancel, dist_comm] at this
          exact this.le
        · exact (cI v).le
      have := dist_triangle (xc (other win v)) (xc v) (xc q)
      linarith
    · obtain ⟨m, hm⟩ := exists_item E N μ K S c (hm0 hv)
      rcases hi : item E N μ K S c m with ⟨u, b⟩
      rw [hi] at hm
      change u = v at hm
      subst hm
      have eb : b = !win := by
        have ne : b ≠ win := fun e => lab ⟨m, e ▸ hi⟩
        revert ne
        cases b <;> cases win <;> simp
      exact ⟨u, m, eb ▸ hi, by linarith⟩
  obtain ⟨w, m, it, dw⟩ := found
  obtain ⟨q', q'0, q'N, wq', y', hy', my', ty'⟩ := labelled h.nice m
  rw [it] at wq' ty'
  change w ∈ nbr q' (22 * s0 h.nice q') at wq'
  have dw' := mem_nbr.1 wq'
  have dqq : dist (xc q) (xc q') < 22 * s0 h.nice q + 22 * s0 h.nice q' + 3 := by
    have := dist_triangle (xc q) (xc w) (xc q')
    rw [dist_comm (xc q) (xc w)] at this
    linarith
  -- the cell with the larger scale is charged
  obtain ⟨y, hy, y0, yN, s1, s2, dy1, dy2⟩ : ∃ y : ℤ × ℤ, (y = q ∨ y = q') ∧ 0 ≤ y.1 ∧
      y.1 < N ∧ s0 h.nice q ≤ s0 h.nice y ∧ s0 h.nice q' ≤ s0 h.nice y ∧
      dist (xc q) (xc y) ≤ dist (xc q) (xc q') ∧ dist (xc q') (xc y) ≤ dist (xc q) (xc q') := by
    rcases le_total (s0 h.nice q') (s0 h.nice q) with c' | c'
    · refine ⟨q, Or.inl rfl, q0, qN, le_rfl, c', ?_, ?_⟩
      · rw [dist_self]
        exact dist_nonneg
      · rw [dist_comm]
    · refine ⟨q', Or.inr rfl, q'0, q'N, c', le_rfl, le_rfl, ?_⟩
      rw [dist_self]
      exact dist_nonneg
  set l := lev j₀ V y with hl
  set L := big j₀ E N μ K S c z y with hL
  have ls := lev_spec (j₀ := j₀) (h.reg y) hfin
  have lL : l + 2 ≤ L := Nat.add_le_add_right (le_max_left _ _) 2
  have s22 := s0_le_lev h.nice ls.2
  have four : sa (l + 2) = 4 * sa l := by
    rw [sa_eq, sa_eq, pow_add]
    ring
  have saL : 4 * sa l ≤ sa L := four ▸ sa_mono lL
  have a6 := sa_big l
  have c1 : (s0 h.nice q : ℝ) ≤ s0 h.nice y := by exact_mod_cast s1
  have c2 : (s0 h.nice q' : ℝ) ≤ s0 h.nice y := by exact_mod_cast s2
  have near : ∀ u ∈ csq q, dist u (xc y) ≤ 2 * sa l + 4 := by
    intro u hu
    have := dist_le_of_csq hu
    have := dist_triangle u (xc q) (xc y)
    linarith
  have near' : dist y' (xc y) ≤ 2 * sa l + 4 := by
    have := dist_le_of_csq hy'
    have := dist_triangle y' (xc q') (xc y)
    linarith
  have da : dist a (xc y) < sa L := lt_of_le_of_lt (near a ha) (by linarith)
  have dy' : dist y' (xc y) < sa L := lt_of_le_of_lt near' (by linarith)
  refine ⟨y, ⟨⟨y0, yN⟩, reg_mono hfin (le_trans (Nat.le_add_right l 2) lL) ls.2, ?_⟩,
    fun u hu => ?_⟩
  swap
  · have h1 := near u hu
    have h2 : dist (u + shiftOf win) u ≤ 1 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      cases win <;> simp [shiftOf]
    have := dist_triangle (u + shiftOf win) u (xc y)
    change dist (u + shiftOf win) (xc y) ≤ 145 / 100 * sa L
    linarith
  have six : (1 : ℝ) ≤ sa L ^ 6 := one_le_pow₀ (one_le_sa L)
  have low' : ∃ x, OnMap M x ∧ dist x (xc y) < sa L ∧
      pot M S x + toRight M x < best M S + sa L ^ 6 :=
    ⟨a, ma, da, low.trans_le (by linarith)⟩
  cases win
  · have t1 := type a rfl
    have t2 : d M S.o₁ y' + S.c₁ < d M S.o₂ y' + S.c₂ := by
      rcases ty' with ⟨-, t⟩ | ⟨f, -⟩
      exacts [t, absurd f (by simp)]
    exact ⟨⟨y', my', dy', t2⟩, ⟨a, ma, da, t1⟩, low'⟩
  · have t1 := type a rfl
    have t2 : d M S.o₂ y' + S.c₂ < d M S.o₁ y' + S.c₁ := by
      rcases ty' with ⟨f, -⟩ | ⟨-, t⟩
      exacts [absurd f (by simp), t]
    exact ⟨⟨a, ma, da, t1⟩, ⟨y', my', dy', t2⟩, low'⟩

/-! ### The new route -/

/-- The route, moved, is a list of new roads and of steps inside fences of charged cells. -/
lemma route (h : Both j₀ E N μ K S c z) (win : Bool) (Good : ℂ → Prop)
    (good : ∀ a, Good a → ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 < N → a ∈ csq q →
      ¬ Copied h.nice win q → ∃ y, Charged j₀ E N μ K S c z y ∧ ∀ u ∈ csq q,
        dist (u + shiftOf win) (xc y) ≤ 145 / 100 * sa (big j₀ E N μ K S c z y)) :
    ∀ l : List ℂ, l.IsChain (Step (mapOf E N μ K (Law.glue c))) → l.IsChain (Fine N) →
      (∀ a ∈ l, Good a) → ∃ Z : Finset (ℤ × ℤ), (∀ y ∈ Z, Charged j₀ E N μ K S c z y) ∧
        (l.map fun u => u + shiftOf win).IsChain (fun a b =>
          Step (mapOf E N μ K (Law.glue (moved E N μ K S c z))) a b ∨
            Inner (mapOf E N μ K (Law.glue (moved E N μ K S c z))) (big j₀ E N μ K S c z) Z a b) ∧
        gsum (mapOf E N μ K (Law.glue (moved E N μ K S c z))) (big j₀ E N μ K S c z) Z
            (l.map fun u => u + shiftOf win) ≤ cost (mapOf E N μ K (Law.glue c)) l := by
  classical
  set M := mapOf E N μ K (Law.glue c) with hM
  set M' := mapOf E N μ K (Law.glue (moved E N μ K S c z)) with hM'
  set L := big j₀ E N μ K S c z with hL
  have valid : Valid M := h.nice.valid' _
  have valid' : Valid M' := h.nice.valid' _
  have vr : (shiftOf win).re = 0 := by cases win <;> simp [shiftOf]
  have mono : ∀ (Z Z' : Finset (ℤ × ℤ)), Z ⊆ Z' → ∀ a b, Inner M' L Z a b → Inner M' L Z' a b :=
    fun Z Z' sub a b ⟨y, hy, r⟩ => ⟨y, sub hy, r⟩
  have anti : ∀ (Z Z' : Finset (ℤ × ℤ)), Z ⊆ Z' → ∀ l, gsum M' L Z' l ≤ gsum M' L Z l := by
    intro Z Z' sub l
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      cases l with
      | nil => exact le_rfl
      | cons b l =>
        simp only [gsum]
        refine add_le_add ?_ ih
        by_cases i : Inner M' L Z a b
        · rw [if_pos i, if_pos (mono Z Z' sub a b i)]
        · rw [if_neg i]
          split
          · exact stepCost_nonneg valid' _ _
          · exact le_rfl
  intro l
  induction l with
  | nil => exact fun _ _ _ => ⟨∅, by simp, List.isChain_nil, le_rfl⟩
  | cons a l ih =>
    cases l with
    | nil => exact fun _ _ _ => ⟨∅, by simp, List.isChain_singleton _, le_rfl⟩
    | cons b l =>
      intro st fine gd
      rw [List.isChain_cons_cons] at st fine
      obtain ⟨Z, hZ, ch, le⟩ := ih st.2 fine.2 fun u hu => gd u (List.mem_cons_of_mem _ hu)
      obtain ⟨q, q0, qN, aq, bq⟩ := fine.1
      have step : ∃ Z' : Finset (ℤ × ℤ), Z ⊆ Z' ∧ (∀ y ∈ Z', Charged j₀ E N μ K S c z y) ∧
          (Step M' (a + shiftOf win) (b + shiftOf win) ∨
            Inner M' L Z' (a + shiftOf win) (b + shiftOf win)) ∧
          (if Inner M' L Z' (a + shiftOf win) (b + shiftOf win) then 0
            else stepCost M' (a + shiftOf win) (b + shiftOf win)) ≤ stepCost M a b := by
        by_cases cp : Copied h.nice win q
        · obtain ⟨s, c'⟩ := step_copied (z := z) h.nice cp st.1 aq
          refine ⟨Z, subset_rfl, hZ, Or.inl s, ?_⟩
          split
          · exact stepCost_nonneg valid _ _
          · exact c'
        · obtain ⟨y, hy, near⟩ := good a (gd a (by simp)) q q0 qN aq cp
          have i : Inner M' L (insert y Z) (a + shiftOf win) (b + shiftOf win) :=
            ⟨y, Finset.mem_insert_self _ _, (strip_shift (M := M') vr).2 st.1.1,
              (strip_shift (M := M') vr).2 st.1.2.1, near a aq, near b bq⟩
          refine ⟨insert y Z, Finset.subset_insert _ _, fun w hw => ?_, Or.inr i, ?_⟩
          · rcases Finset.mem_insert.1 hw with e | hw
            exacts [e ▸ hy, hZ w hw]
          · rw [if_pos i]
            exact stepCost_nonneg valid _ _
      obtain ⟨Z', sub, hZ', s, w⟩ := step
      refine ⟨Z', hZ', ?_, ?_⟩
      · simp only [List.map_cons] at ch ⊢
        exact List.isChain_cons_cons.2 ⟨s, ch.imp fun x y h => h.imp id (mono Z Z' sub x y)⟩
      · simp only [List.map_cons] at le ⊢
        simp only [gsum, cost]
        exact add_le_add w ((anti Z Z' sub _).trans le)

/-- **Moving the winning source.** The cost from the moved source in the new map is at most the old
best value and the sum over the charged cells. -/
lemma toRight_moved (h : Both j₀ E N μ K S c z) (win : Bool) {o o' : ℂ} {co co' : ℝ}
    (os : o.re = 0) (os' : o'.re = 0)
    (which : if win then o = S.o₁ ∧ co = S.c₁ ∧ o' = S.o₂ ∧ co' = S.c₂
      else o = S.o₂ ∧ co = S.c₂ ∧ o' = S.o₁ ∧ co' = S.c₁)
    (wins : toRight (mapOf E N μ K (Law.glue c)) o + co
      < toRight (mapOf E N μ K (Law.glue c)) o' + co') {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    ∃ Z : Finset (ℤ × ℤ), (∀ y ∈ Z, Charged j₀ E N μ K S c z y) ∧
      toRight (mapOf E N μ K (Law.glue (moved E N μ K S c z))) (o + shiftOf win) + co
        ≤ toRight (mapOf E N μ K (Law.glue c)) o + co + ε
          + ∑ y ∈ Z, sa (big j₀ E N μ K S c z y) ^ 5 := by
  classical
  set M := mapOf E N μ K (Law.glue c) with hM
  set M' := mapOf E N μ K (Law.glue (moved E N μ K S c z)) with hM'
  set L := big j₀ E N μ K S c z with hL
  have valid : Valid M := h.nice.valid' _
  have valid' : Valid M' := h.nice.valid' _
  have vr : (shiftOf win).re = 0 := by cases win <;> simp [shiftOf]
  have side : ∀ u : ℂ, u.re = 0 → OnSide M u :=
    fun u hu => ⟨⟨hu.ge, hu.le.trans valid.n_nonneg⟩, Or.inl hu⟩
  set gap := (toRight M o' + co') - (toRight M o + co) with hgap
  have gap0 : 0 < gap := by linarith
  set δ := min ε (gap / 2) with hδ
  have δ0 : 0 < δ := lt_min ε0 (by linarith)
  have δε : δ ≤ ε := min_le_left _ _
  have δg : δ ≤ gap / 2 := min_le_right _ _
  -- a nearly shortest route
  obtain ⟨y, ⟨ys, yr⟩, lt1⟩ : ∃ y, (y ∈ strip M ∧ y.re = M.n) ∧ d M o y < toRight M o + δ / 2 := by
    have ne : (d M o '' {y | y ∈ strip M ∧ y.re = M.n}).Nonempty :=
      ⟨_, ⟨(N : ℝ), 0⟩, ⟨⟨Nat.cast_nonneg N, le_rfl⟩, rfl⟩, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne
      (show toRight M o < toRight M o + δ / 2 by linarith)
    exact ⟨y, hy, lt⟩
  have my : OnMap M y := ⟨ys, Or.inr (Or.inr yr)⟩
  obtain ⟨l0, hl0, lt2⟩ := exists_walk_lt (h.nice.conn o y (side o os).onMap my)
    (show 0 < δ / 2 by linarith)
  obtain ⟨g, hg, cg, fine⟩ := refine_walk valid h.nice.width rfl l0 o y hl0
  have total : cost M g < toRight M o + δ := by linarith
  have onmap : ∀ a ∈ g, ∃ l1 l2, Walk M o a l1 ∧ Walk M a y l2 ∧
      cost M l1 + cost M l2 = cost M g := by
    intro a ha
    obtain ⟨p, s, e⟩ := List.append_of_mem ha
    have ch := hg.chain
    rw [e] at ch
    have w1 : Walk M o a (p ++ [a]) := by
      have h1 : ((p ++ [a]) ++ s).IsChain (Step M) := by
        rw [List.append_assoc]
        exact ch
      refine ⟨(List.isChain_append.1 h1).1, ?_, by simp⟩
      have := hg.head
      rw [e] at this
      cases p <;> simpa using this
    have w2 : Walk M a y (a :: s) := by
      refine ⟨(List.isChain_append.1 ch).2.1, rfl, ?_⟩
      have := hg.last
      rw [e, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
      exact this
    refine ⟨_, _, w1, w2, ?_⟩
    have e2 := (w1.trans w2).2
    rw [List.tail_cons, List.append_assoc, List.singleton_append, ← e] at e2
    exact e2.symm
  set Good : ℂ → Prop := fun a => OnMap M a ∧
    d M o a + co < d M o' a + co' ∧ d M o a + toRight M a + co < toRight M o + co + δ with hGood
  have goods : ∀ a ∈ g, Good a := by
    intro a ha
    obtain ⟨l1, l2, w1, w2, sum⟩ := onmap a ha
    have ma : OnMap M a := onMap_of_walk w2 my
    have h1 := d_le_cost valid w1
    have h2 := d_le_cost valid w2
    have tr : toRight M a ≤ d M a y := toRight_le valid a ys yr
    have low : d M o a + toRight M a + co < toRight M o + co + δ := by linarith
    refine ⟨ma, ?_, low⟩
    by_contra hcon
    rw [not_lt] at hcon
    have joa := h.nice.conn o' a (side o' os').onMap ma
    have t1 := toRight_le valid o' (y := y) ys yr
    have t2 := d_triangle valid joa (h.nice.conn a y ma my)
    linarith
  have wq : (pot M S = fun x => min (d M o x + co) (d M o' x + co')) ∧
      best M S = toRight M o + co := by
    cases win
    · obtain ⟨e1, e2, e3, e4⟩ := which
      constructor
      · funext x
        rw [pot, e1, e2, e3, e4, min_comm]
      · rw [best, ← e1, ← e2, ← e3, ← e4, min_eq_right wins.le]
    · obtain ⟨e1, e2, e3, e4⟩ := which
      constructor
      · funext x
        rw [pot, e1, e2, e3, e4]
      · rw [best, ← e1, ← e2, ← e3, ← e4, min_eq_left wins.le]
  have good : ∀ a, Good a → ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 < N → a ∈ csq q →
      ¬ Copied h.nice win q → ∃ y, Charged j₀ E N μ K S c z y ∧ ∀ u ∈ csq q,
        dist (u + shiftOf win) (xc y) ≤ 145 / 100 * sa (L y) := by
    rintro a ⟨ma, type, low⟩ q q0 qN aq ncp
    refine charge h win q0 qN aq ma ?_ (g := δ) (δε.trans ε1) ?_ ncp
    · rintro u rfl
      cases win
      · obtain ⟨e1, e2, e3, e4⟩ := which
        change d M S.o₂ u + S.c₂ < d M S.o₁ u + S.c₁
        rw [← e1, ← e2, ← e3, ← e4]
        exact type
      · obtain ⟨e1, e2, e3, e4⟩ := which
        change d M S.o₁ u + S.c₁ < d M S.o₂ u + S.c₂
        rw [← e1, ← e2, ← e3, ← e4]
        exact type
    · change pot M S a + toRight M a < best M S + δ
      rw [wq.1, wq.2]
      change min (d M o a + co) (d M o' a + co') + toRight M a < toRight M o + co + δ
      rw [min_eq_left type.le]
      linarith
  obtain ⟨Z, hZ, ch, le⟩ := route h win Good good g hg.chain fine goods
  refine ⟨Z, hZ, ?_⟩
  have reg : ∀ w ∈ Z, Regular M' (L w) w := by
    intro w hw
    obtain ⟨⟨w0, wN⟩, -, -⟩ := hZ w hw
    have hfin : ∀ R : ℝ, (Law.glue (moved E N μ K S c z) ∩ closedBall 0 R).Finite :=
      PoissonContent.randomPoints.locFin _
    have ls := lev_spec (j₀ := j₀) (h.reg' w) hfin
    have le1 : lev j₀ (Law.glue (moved E N μ K S c z)) w ≤ L w :=
      le_trans (le_max_right _ _) (Nat.le_add_right _ 2)
    refine ⟨valid', h.nice.rule, h.general, hfin, reg_mono hfin le1 ls.2, ?_,
      h.price.trans (sa_mono (le_trans ls.1 le1))⟩
    have h1 : (0 : ℝ) ≤ w.1 := by exact_mod_cast w0
    have h2 : (w.1 : ℝ) + 1 ≤ N := by exact_mod_cast wN
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ (w.1 : ℝ) + 1 / 2
      linarith
    · change (w.1 : ℝ) + 1 / 2 ≤ (N : ℝ)
      linarith
  have start : OnSide M' (o + shiftOf win) := by
    have r : (o + shiftOf win).re = 0 := by rw [Complex.add_re, os, vr, add_zero]
    exact ⟨⟨r.ge, r.le.trans valid'.n_nonneg⟩, Or.inl r⟩
  have yr' : (y + shiftOf win).re = M'.n := by
    rw [Complex.add_re, vr, add_zero]
    exact yr
  have end' : OnSide M' (y + shiftOf win) :=
    ⟨(strip_shift (M := M') vr).2 ys, Or.inr yr'⟩
  obtain ⟨t, ts, tr, ct⟩ := bypass valid' L Z reg (g.map fun u => u + shiftOf win)
    (o + shiftOf win) (y + shiftOf win) ch (by rw [List.head?_map, hg.head]; rfl)
    (by rw [List.getLast?_map, hg.last]; rfl) end' yr' (Or.inl start)
  have := (toRight_le valid' (o + shiftOf win) ts tr).trans ct.2
  linarith

/-- **The pointwise bound of Proposition 8.1.** -/
theorem min_moved (h : Both j₀ E N μ K S c z) (c1 : S.c₁ = 0)
    (tie : toRight (mapOf E N μ K (Law.glue c)) S.o₁
      ≠ toRight (mapOf E N μ K (Law.glue c)) S.o₂ + S.c₂) :
    ENNReal.ofReal
        (min (toRight (mapOf E N μ K (Law.glue (moved E N μ K S c z))) (S.o₁ + Complex.I))
            (toRight (mapOf E N μ K (Law.glue (moved E N μ K S c z))) S.o₂ + S.c₂)
          - min (toRight (mapOf E N μ K (Law.glue c)) S.o₁)
            (toRight (mapOf E N μ K (Law.glue c)) S.o₂ + S.c₂))
      ≤ ∑' q : ℤ × ℤ, {q | Charged j₀ E N μ K S c z q}.indicator
          (fun q => ENNReal.ofReal (sa (big j₀ E N μ K S c z q) ^ 5)) q := by
  classical
  set M := mapOf E N μ K (Law.glue c) with hM
  set M' := mapOf E N μ K (Law.glue (moved E N μ K S c z)) with hM'
  set L := big j₀ E N μ K S c z with hL
  set T := ∑' q : ℤ × ℤ, {q | Charged j₀ E N μ K S c z q}.indicator
    (fun q => ENNReal.ofReal (sa (L q) ^ 5)) q with hT
  set X := min (toRight M' (S.o₁ + Complex.I)) (toRight M' S.o₂ + S.c₂)
    - min (toRight M S.o₁) (toRight M S.o₂ + S.c₂) with hX
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have key : ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 → ∃ Z : Finset (ℤ × ℤ),
      (∀ y ∈ Z, Charged j₀ E N μ K S c z y) ∧ X ≤ ε' + ∑ y ∈ Z, sa (L y) ^ 5 := by
    intro ε' e0 e1
    rcases lt_or_gt_of_ne tie with lt | lt
    · obtain ⟨Z, hZ, le⟩ := toRight_moved h true (o := S.o₁) (o' := S.o₂) (co := S.c₁)
        (co' := S.c₂) h.nice.side₁ h.nice.side₂ ⟨rfl, rfl, rfl, rfl⟩
        (by rw [c1, add_zero]; exact lt) e0 e1
      refine ⟨Z, hZ, ?_⟩
      change toRight M' (S.o₁ + Complex.I) + S.c₁ ≤ toRight M S.o₁ + S.c₁ + ε' + _ at le
      rw [c1, add_zero, add_zero] at le
      have h1 : min (toRight M S.o₁) (toRight M S.o₂ + S.c₂) = toRight M S.o₁ :=
        min_eq_left lt.le
      have h2 := min_le_left (toRight M' (S.o₁ + Complex.I)) (toRight M' S.o₂ + S.c₂)
      rw [hX, h1]
      linarith
    · obtain ⟨Z, hZ, le⟩ := toRight_moved h false (o := S.o₂) (o' := S.o₁) (co := S.c₂)
        (co' := S.c₁) h.nice.side₂ h.nice.side₁ ⟨rfl, rfl, rfl, rfl⟩
        (by rw [c1, add_zero]; exact lt) e0 e1
      refine ⟨Z, hZ, ?_⟩
      have e : S.o₂ + shiftOf false = S.o₂ := by simp [shiftOf]
      rw [e] at le
      have h1 : min (toRight M S.o₁) (toRight M S.o₂ + S.c₂) = toRight M S.o₂ + S.c₂ :=
        min_eq_right lt.le
      have h2 := min_le_right (toRight M' (S.o₁ + Complex.I)) (toRight M' S.o₂ + S.c₂)
      change toRight M' S.o₂ + S.c₂ ≤ toRight M S.o₂ + S.c₂ + ε' + _ at le
      rw [hX, h1]
      linarith
  have hε' : (0 : ℝ) < min (ε : ℝ) 1 := lt_min (by exact_mod_cast hε) one_pos
  obtain ⟨Z, hZ, le⟩ := key _ hε' (min_le_right _ _)
  have s0 : ∀ y, 0 ≤ sa (L y) ^ 5 := fun y => pow_nonneg (le_trans zero_le_one (one_le_sa _)) _
  refine (ENNReal.ofReal_le_ofReal le).trans ?_
  rw [ENNReal.ofReal_add hε'.le (Finset.sum_nonneg fun y _ => s0 y),
    ENNReal.ofReal_sum_of_nonneg fun y _ => s0 y, add_comm]
  refine add_le_add ?_ ?_
  · have e : ∑ y ∈ Z, ENNReal.ofReal (sa (L y) ^ 5)
        = ∑ y ∈ Z, {q | Charged j₀ E N μ K S c z q}.indicator
            (fun q => ENNReal.ofReal (sa (L q) ^ 5)) y :=
      Finset.sum_congr rfl fun y hy => (indicator_of_mem (hZ y hy)
        (fun q => ENNReal.ofReal (sa (L q) ^ 5))).symm
    rw [e]
    exact sum_le_tsum _
  · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    rw [ENNReal.ofReal_coe_nnreal]

end Explore
end ProximityRoutesKPZ
