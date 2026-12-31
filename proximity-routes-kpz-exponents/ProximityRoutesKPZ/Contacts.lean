/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Reroute

/-!
# Two sources and contacts: the lemma of erasing (section 7 of chapter 1)

Two sources on the left face, with two delays, compete for the points of the cut map. A contact at
a place is a pair of points of the two types near it, together with a point near it through which a
nearly cheapest way to the right face runs. Lemma 7.1: if the points of a disc admit a contact,
then every other regular filling of the disc has a contact on a larger scale, or one of the sources
is near and the delays are special.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Winding
open scoped Real

namespace ProximityRoutesKPZ
namespace Cut

variable {M : Map} {j : ℕ} {q : ℤ × ℤ}

/-! ### Walks -/

lemma d_self (h : Valid M) (x : ℂ) : d M x x = 0 := by
  refine le_antisymm ?_ (d_nonneg h x x)
  have w : Walk M x x [x] := ⟨List.isChain_singleton _, rfl, rfl⟩
  exact d_le_cost h w

lemma exists_walk_lt {x y : ℂ} (hj : Joined M x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ l, Walk M x y l ∧ cost M l < d M x y + ε := by
  obtain ⟨l0, h0⟩ := hj
  have ne : (cost M '' {l | Walk M x y l}).Nonempty := ⟨_, l0, h0, rfl⟩
  obtain ⟨_, ⟨l, hl, rfl⟩, lt⟩ :=
    exists_lt_of_csInf_lt ne (show sInf (cost M '' {l | Walk M x y l}) < d M x y + ε from
      lt_add_of_pos_right _ hε)
  exact ⟨l, hl, lt⟩

/-- The start of a walk to a point of the map is a point of the map. -/
lemma onMap_of_walk {x y : ℂ} {l : List ℂ} (w : Walk M x y l) (hy : OnMap M y) : OnMap M x := by
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exact absurd w.head (by simp)
  · have h1 := w.head
    have h2 := w.last
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    rw [← h1, h2]
    exact hy
  · have h1 := w.head
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have s := (List.isChain_cons_cons.1 w.chain).1
    refine ⟨s.1, s.2.2.imp (fun e => ?_) fun f => f.2⟩
    exact (e.sub (left_mem_segment ℝ _ _)).1

/-- A walk can be cut at any cost. -/
lemma walk_split (h : Valid M) : ∀ (l : List ℂ) (x y : ℂ), Walk M x y l → ∀ t : ℝ, 0 ≤ t →
    t ≤ cost M l → ∃ v l1 l2, Walk M x v l1 ∧ Walk M v y l2 ∧ cost M l1 ≤ t ∧
      cost M l2 ≤ cost M l - t
  | [], x, _, w, _, _, _ => absurd w.head (by simp)
  | [a], x, y, w, t, t0, tl => by
    have h1 := w.head
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have e : t = 0 := le_antisymm (by simpa [cost] using tl) t0
    exact ⟨a, [a], [a], ⟨List.isChain_singleton _, rfl, rfl⟩, w, by simp [cost, e],
      by simp [cost, e]⟩
  | a :: b :: r, x, y, w, t, t0, tl => by
    have hx := w.head
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    have c := List.isChain_cons_cons.1 w.chain
    have wr : Walk M b y (b :: r) := ⟨c.2, rfl, by simpa using w.last⟩
    have w1 : Walk M a a [a] := ⟨List.isChain_singleton _, rfl, rfl⟩
    set s := stepCost M a b with hs
    have s0 : 0 ≤ s := stepCost_nonneg h a b
    have total : cost M (a :: b :: r) = s + cost M (b :: r) := rfl
    by_cases ts : t ≤ s
    · rcases s0.eq_or_lt with e | spos
      · have t00 : t = 0 := by linarith
        exact ⟨a, [a], a :: b :: r, w1, w, by simp [cost, t00], by simp [t00]⟩
      set θ := t / s with hθ
      have θ0 : 0 ≤ θ := div_nonneg t0 s0
      have θ1 : θ ≤ 1 := (div_le_one spos).2 ts
      have θs : θ * s = t := div_mul_cancel₀ t spos.ne'
      set z : ℂ := AffineMap.lineMap a b θ with hz
      have zseg : z ∈ segment ℝ a b := by
        rw [segment_eq_image_lineMap]
        exact ⟨θ, ⟨θ0, θ1⟩, rfl⟩
      obtain ⟨s1, s2, -⟩ := Step.cut h c.1 zseg
      have d1 : dist a z = θ * dist a b := by
        rw [hz, dist_left_lineMap, Real.norm_of_nonneg θ0]
      have d2 : dist z b = (1 - θ) * dist a b := by
        rw [hz, dist_lineMap_right, Real.norm_of_nonneg (by linarith)]
      have key : stepCost M a z ≤ θ * s ∧ stepCost M z b ≤ (1 - θ) * s := by
        by_cases e : OnEdge M a b
        · obtain ⟨e1, e2⟩ := e.sub zseg
          have es : s = dist a b / M.μ := by
            rw [hs]
            exact if_pos e
          have c1 : stepCost M a z = dist a z / M.μ := if_pos e1
          have c2 : stepCost M z b = dist z b / M.μ := if_pos e2
          rw [c1, c2, es, d1, d2, mul_div_assoc, mul_div_assoc]
          exact ⟨le_rfl, le_rfl⟩
        · have es : s = M.K * dist a b := by
            rw [hs]
            exact if_neg e
          refine ⟨(stepCost_le h a z).trans (le_of_eq ?_),
            (stepCost_le h z b).trans (le_of_eq ?_)⟩
          · rw [es, d1]
            ring
          · rw [es, d2]
            ring
      refine ⟨z, [a, z], z :: b :: r, walk_step s1,
        ⟨List.isChain_cons_cons.2 ⟨s2, c.2⟩, rfl, by simpa using w.last⟩, ?_, ?_⟩
      · simp only [cost, add_zero]
        exact key.1.trans θs.le
      · have e : cost M (z :: b :: r) = stepCost M z b + cost M (b :: r) := rfl
        rw [e, total]
        have := key.2
        have e2 : (1 - θ) * s = s - t := by rw [← θs]; ring
        linarith
    · rw [not_le] at ts
      obtain ⟨v, l1, l2, h1, h2, c1, c2⟩ :=
        walk_split h (b :: r) b y wr (t - s) (by linarith) (by rw [total] at tl; linarith)
      obtain ⟨u, rfl⟩ : ∃ u, l1 = b :: u := by
        rcases l1 with _ | ⟨d', u⟩
        · exact absurd h1.head (by simp)
        · have := h1.head
          simp only [List.head?_cons, Option.some.injEq] at this
          exact ⟨u, by rw [this]⟩
      refine ⟨v, a :: b :: u, l2,
        ⟨List.isChain_cons_cons.2 ⟨c.1, h1.chain⟩, rfl, by simpa using h1.last⟩, h2, ?_, ?_⟩
      · have e : cost M (a :: b :: u) = s + cost M (b :: u) := rfl
        rw [e]
        linarith
      · rw [total]
        linarith

/-! ### Points at and outside a fence -/

/-- The fence of the cell, clamped. -/
noncomputable def ring (M : Map) (j : ℕ) (q : ℤ × ℤ) : Set ℂ := Phi M (fenceOf M.V j (xc q))

/-- The turning of the fence of the cell around a point. -/
noncomputable def turns (M : Map) (j : ℕ) (q : ℤ × ℤ) (x : ℂ) : ℝ :=
  turn x (fenceOf M.V j (xc q))

/-- A point of a face. -/
def OnSide (M : Map) (x : ℂ) : Prop := x ∈ strip M ∧ (x.re = 0 ∨ x.re = M.n)

lemma OnSide.onMap {x : ℂ} (h : OnSide M x) : OnMap M x := ⟨h.1, Or.inr h.2⟩

/-- A walk which does not meet the fence does not change the turning. -/
lemma turns_walk (h : Regular M j q) : ∀ (l : List ℂ) (x y : ℂ), Walk M x y l →
    ¬ Meets (ring M j q) l → turns M j q x = turns M j q y
  | [], x, _, w, _ => absurd w.head (by simp)
  | [a], x, y, w, _ => by
    have h1 := w.head
    have h2 := w.last
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    rw [← h1, ← h2]
  | a :: b :: r, x, y, w, m => by
    have hx := w.head
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    have c := List.isChain_cons_cons.1 w.chain
    have wr : Walk M b y (b :: r) := ⟨c.2, rfl, by simpa using w.last⟩
    refine Eq.trans ?_ (turns_walk h (b :: r) b y wr fun hm => m (Or.inr hm))
    have F := h.fence
    obtain ⟨v0, h1, h2⟩ := F.closed
    have av : ∀ u ∈ segment ℝ a b, Avoids u (fenceOf M.V j (xc q)) ∧ v0 ≠ u := by
      intro u hu
      have us : u ∈ strip M := (Step.cut h.valid c.1 hu).1.2.1
      have au : Avoids u (fenceOf M.V j (xc q)) := by
        by_contra nav
        exact m (Or.inl ⟨u, hu, u, nav, clamp_of_mem us⟩)
      refine ⟨au, fun e => ?_⟩
      exact not_avoids_vertex h.two_le (List.mem_of_head? h1) (e ▸ au)
    exact turn_eq_of_preconnected (convex_segment a b).isPreconnected h1 h2 av
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

lemma meets_of_turns (h : Regular M j q) {l : List ℂ} {x y : ℂ} (w : Walk M x y l)
    (ne : turns M j q x ≠ turns M j q y) : Meets (ring M j q) l := by
  by_contra m
  exact ne (turns_walk h l x y w m)

lemma turns_inner (h : Regular M j q) {x : ℂ} (hx : dist x (xc q) ≤ 145 / 100 * sa j) :
    turns M j q x ≠ 0 := by
  have F := h.fence
  have e : sa j = Fence.rad (sc j) := rfl
  unfold turns
  rw [F.inside x (e ▸ hx)]
  have := Real.pi_pos
  positivity

lemma near_of_turns (h : Regular M j q) {x : ℂ} (hx : turns M j q x ≠ 0) :
    dist x (xc q) ≤ 155 / 100 * sa j := by
  by_contra hcon
  have F := h.fence
  have e : sa j = Fence.rad (sc j) := rfl
  exact hx (F.outside x (e ▸ (not_le.1 hcon).le))

lemma ring_nonempty (h : Regular M j q) : (ring M j q).Nonempty := by
  have F := h.fence
  obtain ⟨v0, h1, -⟩ := F.closed
  exact ⟨_, v0, not_avoids_vertex h.two_le (List.mem_of_head? h1), rfl⟩

/-- A point of the clamped fence is on a face or far from the cell, and it is on the map. -/
lemma ring_onMap (h : Regular M j q) {z : ℂ} (hz : z ∈ ring M j q) :
    OnSide M z ∨ (145 / 100 * sa j ≤ dist z (xc q) ∧ OnEdge M z z ∧ z ∈ strip M) := by
  obtain ⟨zd, zs⟩ := Phi_near h hz
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases side : (clamp M w).re = 0 ∨ (clamp M w).re = M.n
  · exact Or.inl ⟨zs, side⟩
  have e : clamp M w = w := by
    rw [not_or] at side
    refine Complex.ext ?_ rfl
    change max 0 (min M.n w.re) = w.re
    have s1 : max 0 (min M.n w.re) ≠ 0 := side.1
    have s2 : max 0 (min M.n w.re) ≠ M.n := side.2
    have h0 : 0 < min M.n w.re := by
      by_contra hc
      exact s1 (max_eq_left (not_lt.1 hc))
    rw [max_eq_right h0.le] at s2 ⊢
    exact min_eq_right (le_of_not_ge fun hc => s2 (min_eq_left hc))
  rw [e] at zs ⊢
  have F := h.fence
  have er : sa j = Fence.rad (sc j) := rfl
  refine Or.inr ⟨?_, ?_, zs⟩
  · by_contra hcon
    exact hw (F.avoids w (Or.inl (er ▸ (not_le.1 hcon).le)))
  · obtain ⟨i, hi, hs⟩ := exists_of_not_avoids hw
    have ch := (List.isChain_iff_getElem.1 F.chain) i hi
    exact ⟨_, _, F.mem _ (List.getElem_mem _), F.mem _ (List.getElem_mem _),
      h.rule.of_rngAdj ch.1, hs, hs⟩

/-- On the map, and on or outside the fence. -/
def Far (M : Map) (j : ℕ) (q : ℤ × ℤ) (x : ℂ) : Prop :=
  OnMap M x ∧ (x ∈ ring M j q ∨ turns M j q x = 0)

lemma far_ring (h : Regular M j q) {z : ℂ} (hz : z ∈ ring M j q) : Far M j q z := by
  refine ⟨?_, Or.inl hz⟩
  rcases ring_onMap h hz with s | ⟨-, e, s⟩
  · exact s.onMap
  · exact ⟨s, Or.inl e⟩

variable {V' : Set ℂ}

lemma Twin.ring_eq (h : Twin M V' j q) : ring { M with V := V' } j q = ring M j q :=
  h.Phi_eq

lemma Twin.onMap (h : Twin M V' j q) {x : ℂ} (hx : Far M j q x) :
    OnMap { M with V := V' } x := by
  obtain ⟨⟨xs, on⟩, far⟩ := hx
  refine ⟨xs, ?_⟩
  rcases on with e | side
  swap
  · exact Or.inr side
  rcases far with hr | ht
  · rcases ring_onMap h.reg hr with s | ⟨d', -, -⟩
    · exact Or.inr s.2
    · exact Or.inl (h.onEdge e d')
  · exact Or.inl (h.onEdge e (far_of_turn h.reg ht))

/-- A point of a face inside the fence is joined to it cheaply. -/
lemma side_to_ring (h : Regular M j q) {x z : ℂ} (hx : OnSide M x) (ht : turns M j q x ≠ 0)
    (hz : z ∈ ring M j q) : Cheap M x z (sa j ^ 5 / 10) := by
  have a6 := sa_big j
  set y : ℂ := ⟨x.re, x.im + 10 * sa j⟩ with hy
  have dxy : dist x y = 10 * sa j := by
    have e : y - x = (10 * sa j : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [hy]
    rw [dist_comm, dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have near := near_of_turns h ht
  have far : 155 / 100 * sa j < dist y (xc q) := by
    have := dist_triangle x (xc q) y
    rw [dist_comm (xc q)] at this
    linarith
  have ty : turns M j q y = 0 := by
    by_contra hc
    exact absurd (near_of_turns h hc) (not_le.2 far)
  have ys : y ∈ strip M := hx.1
  obtain ⟨z1, hz1, hn⟩ := meets_line h (x := x) (y := y) (fun e => ht (e.trans ty))
  have zre : z1.re = x.re := by
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz1
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, hy]
    rw [← add_mul, hab, one_mul]
  have z1s : z1 ∈ strip M := by
    refine ⟨?_, ?_⟩
    · rw [zre]
      exact hx.1.1
    · rw [zre]
      exact hx.1.2
  have z1r : z1 ∈ ring M j q := ⟨z1, hn, clamp_of_mem z1s⟩
  have c1 : Cheap M x z1 (M.K * (4 * sa j)) := by
    refine (Cheap.of_step h.valid ⟨hx.1, z1s, Or.inr ⟨zre.symm, hx.2⟩⟩).mono
      (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one h.valid.one_le_K))
    have := dist_triangle x (xc q) z1
    rw [dist_comm (xc q)] at this
    have := (Phi_near h z1r).1
    linarith
  refine (c1.trans h.valid (Phi_joined h z1r hz)).mono ?_
  have price := h.price
  have a1 : (1 : ℝ) ≤ sa j := by linarith
  have a2 : sa j ^ 2 ≤ sa j ^ 5 := pow_le_pow_right₀ a1 (by norm_num)
  have := mul_le_mul_of_nonneg_right price (show 0 ≤ sa j by linarith)
  have e : sa j ^ 2 = sa j * sa j := by ring
  have : 0 ≤ sa j ^ 5 := pow_nonneg (by linarith) _
  linarith

/-- Every point of the map near the cell is joined to every point of the fence cheaply. -/
lemma ball_to_ring (h : Regular M j q) {y z : ℂ} (hy : OnMap M y) (d' : dist y (xc q) ≤ sa j)
    (hz : z ∈ ring M j q) : Cheap M y z (sa j ^ 5 / 10) := by
  have a6 := sa_big j
  have hd : dist y (xc q) ≤ 145 / 100 * sa j := by linarith
  rcases hy.2 with e | side
  · obtain ⟨z1, z1r, c⟩ := edge_to_Phi h hd hy.1 e
    refine (c.trans h.valid (Phi_joined h z1r hz)).mono ?_
    have : 0 ≤ sa j ^ 5 := pow_nonneg (by linarith) _
    linarith
  · exact side_to_ring h ⟨hy.1, side⟩ (turns_inner h hd) hz

/-- **Costs between points which are on a face or on or outside the fence hardly grow.** -/
lemma Twin.near (h : Twin M V' j q) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    {x y : ℂ} (hx : OnSide M x ∨ Far M j q x) (hy : OnSide M y ∨ Far M j q y) :
    Cheap { M with V := V' } x y (d M x y + sa j ^ 5 / 5) := by
  have a6 := sa_big j
  have a5 : 0 ≤ sa j ^ 5 := pow_nonneg (by linarith) _
  have valid' : Valid { M with V := V' } := h.reg'.valid
  have dxy := d_nonneg h.reg.valid x y
  have mapx : OnMap M x := hx.elim OnSide.onMap And.left
  have mapy : OnMap M y := hy.elim OnSide.onMap And.left
  have inner : ∀ x, (OnSide M x ∨ Far M j q x) → ¬ Far M j q x →
      OnSide M x ∧ turns M j q x ≠ 0 := by
    intro x hx nf
    have s := hx.resolve_right nf
    exact ⟨s, fun t => nf ⟨s.onMap, Or.inr t⟩⟩
  have to' : ∀ x z, OnSide M x → turns M j q x ≠ 0 → z ∈ ring M j q →
      Cheap { M with V := V' } x z (sa j ^ 5 / 10) := by
    intro x z s t hz
    have t' : turns { M with V := V' } j q x ≠ 0 := by
      unfold turns
      rw [h.fence_eq]
      exact t
    exact side_to_ring h.reg' s t' (h.ring_eq ▸ hz)
  have outer : ∀ x, Far M j q x → Outer M j q x := fun x f => ⟨f.1.1, f.2⟩
  have mixed : ∀ x y, OnSide M x → turns M j q x ≠ 0 → Far M j q y → OnMap M x →
      Cheap { M with V := V' } x y (d M x y + sa j ^ 5 / 5) := by
    intro x y s t fy mx
    have dxy := d_nonneg h.reg.valid x y
    rcases fy.2 with hr | ty
    · exact (to' x y s t hr).mono (by linarith)
    have ne : turns M j q x ≠ turns M j q y := fun e => t (e.trans ty)
    have j' := conn x y mx fy.1
    have one : ∀ ε > (0 : ℝ),
        Cheap { M with V := V' } x y (d M x y + sa j ^ 5 * (3 / 20) + ε) := by
      intro ε hε
      obtain ⟨l, hl, lt⟩ := exists_walk_lt j' hε
      obtain ⟨z, zr, l1, l2, w1, w2, -, le⟩ := first_hit h.reg.valid (isClosed_Phi _) l x y hl
        (meets_of_turns h.reg hl ne)
      have fz := far_ring h.reg zr
      have c2 := h.cheap_outer (outer z fz) (outer y fy) ⟨l2, w2⟩
      refine ((to' x z s t zr).trans valid' c2).mono ?_
      have := d_le_cost h.reg.valid w2
      have := cost_nonneg h.reg.valid l1
      linarith
    refine ⟨(one 1 one_pos).1, le_of_forall_pos_le_add fun ε hε => ?_⟩
    have := (one ε hε).2
    linarith
  by_cases fx : Far M j q x
  · by_cases fy : Far M j q y
    · refine (h.cheap_outer (outer x fx) (outer y fy) (conn x y mapx mapy)).mono ?_
      linarith
    · obtain ⟨s, t⟩ := inner y hy fy
      have c := (mixed y x s t fx mapy).symm
      exact d_comm (M := M) y x ▸ c
  · obtain ⟨s, t⟩ := inner x hx fx
    by_cases fy : Far M j q y
    · exact mixed x y s t fy mapx
    · obtain ⟨s', t'⟩ := inner y hy fy
      obtain ⟨z, hz⟩ := ring_nonempty h.reg
      refine ((to' x z s t hz).trans valid' (to' y z s' t' hz).symm).mono ?_
      linarith

/-! ### Two sources -/

/-- The cost from a point to the right face. -/
noncomputable def toRight (M : Map) (x : ℂ) : ℝ :=
  sInf (d M x '' {y | y ∈ strip M ∧ y.re = M.n})

lemma toRight_le (h : Valid M) (x : ℂ) {y : ℂ} (hy : y ∈ strip M) (e : y.re = M.n) :
    toRight M x ≤ d M x y :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact d_nonneg h x z⟩ ⟨y, ⟨hy, e⟩, rfl⟩

lemma le_toRight (h : Valid M) {x : ℂ} {c : ℝ}
    (hc : ∀ y, y ∈ strip M → y.re = M.n → c ≤ d M x y) : c ≤ toRight M x := by
  have mem : (⟨M.n, 0⟩ : ℂ) ∈ {y | y ∈ strip M ∧ y.re = M.n} :=
    ⟨⟨h.n_nonneg, le_rfl⟩, rfl⟩
  refine le_csInf ⟨_, _, mem, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hc y hy.1 hy.2

/-- Two sources with their delays. -/
structure Sources where
  o₁ : ℂ
  o₂ : ℂ
  c₁ : ℝ
  c₂ : ℝ

/-- The sources exchanged. -/
def Sources.swap (S : Sources) : Sources := ⟨S.o₂, S.o₁, S.c₂, S.c₁⟩

/-- The value of a point: the earlier of the two arrivals. -/
noncomputable def pot (M : Map) (S : Sources) (x : ℂ) : ℝ :=
  min (d M S.o₁ x + S.c₁) (d M S.o₂ x + S.c₂)

/-- The smallest value of a way from a source to the right face. -/
noncomputable def best (M : Map) (S : Sources) : ℝ :=
  min (toRight M S.o₁ + S.c₁) (toRight M S.o₂ + S.c₂)

/-- A contact near `p`, within distance `h` and with tolerance `g`. -/
structure Contact (M : Map) (S : Sources) (p : ℂ) (h g : ℝ) : Prop where
  one : ∃ y, OnMap M y ∧ dist y p < h ∧ d M S.o₁ y + S.c₁ < d M S.o₂ y + S.c₂
  two : ∃ y, OnMap M y ∧ dist y p < h ∧ d M S.o₂ y + S.c₂ < d M S.o₁ y + S.c₁
  low : ∃ x, OnMap M x ∧ dist x p < h ∧ pot M S x + toRight M x < best M S + g

/-- The exceptional case: a source is near, and the delays nearly balance the way between them. -/
def Special (M : Map) (S : Sources) (p : ℂ) (h : ℝ) : Prop :=
  (|S.c₁ - S.c₂ - d M S.o₁ S.o₂| ≤ h ∧ dist S.o₁ p ≤ h) ∨
    (|S.c₂ - S.c₁ - d M S.o₁ S.o₂| ≤ h ∧ dist S.o₂ p ≤ h)

lemma pot_swap (S : Sources) (x : ℂ) : pot M S.swap x = pot M S x := min_comm _ _

/-- The smallest value on the fence. -/
noncomputable def onRing (M : Map) (S : Sources) (j : ℕ) (q : ℤ × ℤ) : ℝ :=
  sInf (pot M S '' ring M j q)

lemma onRing_swap (S : Sources) : onRing M S.swap j q = onRing M S j q := by
  unfold onRing
  congr 1
  exact image_congr fun x _ => pot_swap S x

lemma bddBelow_pot (h : Valid M) (S : Sources) (A : Set ℂ) : BddBelow (pot M S '' A) := by
  refine ⟨min S.c₁ S.c₂, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact min_le_min (le_add_of_nonneg_left (d_nonneg h _ _))
    (le_add_of_nonneg_left (d_nonneg h _ _))

lemma onRing_le (h : Valid M) (S : Sources) {z : ℂ} (hz : z ∈ ring M j q) :
    onRing M S j q ≤ pot M S z :=
  csInf_le (bddBelow_pot h S _) ⟨z, hz, rfl⟩

lemma le_onRing (h : Regular M j q) (S : Sources) {c : ℝ}
    (hc : ∀ z ∈ ring M j q, c ≤ pot M S z) : c ≤ onRing M S j q := by
  refine le_csInf ((ring_nonempty h).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hc z hz

/-- What Lemma 7.1 assumes of two maps. -/
structure Pair (M : Map) (V' : Set ℂ) (S : Sources) (j : ℕ) (q : ℤ × ℤ) : Prop where
  twin : Twin M V' j q
  conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v
  conn' : ∀ u v, OnMap { M with V := V' } u → OnMap { M with V := V' } v →
    Joined { M with V := V' } u v
  side₁ : OnSide M S.o₁
  side₂ : OnSide M S.o₂
  speed : M.μ ≤ sa j

lemma Pair.swap {S : Sources} (h : Pair M V' S j q) : Pair M V' S.swap j q :=
  ⟨h.twin, h.conn, h.conn', h.side₂, h.side₁, h.speed⟩

lemma Pair.symm {S : Sources} (h : Pair M V' S j q) : Pair { M with V := V' } M.V S j q :=
  ⟨h.twin.symm, h.conn', h.conn, h.side₁, h.side₂, h.speed⟩

variable {S : Sources}

lemma Pair.pot_ring (h : Pair M V' S j q) {z : ℂ} (hz : z ∈ ring M j q) :
    pot { M with V := V' } S z ≤ pot M S z + sa j ^ 5 / 5 := by
  have fz := far_ring h.twin.reg hz
  have c1 := (h.twin.near h.conn (Or.inl h.side₁) (Or.inr fz)).2
  have c2 := (h.twin.near h.conn (Or.inl h.side₂) (Or.inr fz)).2
  unfold pot
  rw [← min_add_add_right]
  exact min_le_min (by linarith) (by linarith)

lemma Pair.onRing_close (h : Pair M V' S j q) :
    onRing M S j q - sa j ^ 5 / 5 ≤ onRing { M with V := V' } S j q := by
  refine le_onRing h.twin.reg' S fun z hz => ?_
  have hz' : z ∈ ring M j q := h.twin.ring_eq ▸ hz
  have c := h.symm.pot_ring hz
  have := onRing_le (j := j) (q := q) h.twin.reg.valid S hz'
  have c' : pot M S z ≤ pot { M with V := V' } S z + sa j ^ 5 / 5 := c
  linarith

/-- **Early points keep their type.** -/
lemma Pair.early (h : Pair M V' S j q) {v : ℂ} (mv : OnMap M v) (tv : turns M j q v = 0)
    (early : d M S.o₁ v + S.c₁ ≤ onRing M S j q - sa j ^ 5 / 2)
    (type : d M S.o₁ v + S.c₁ < d M S.o₂ v + S.c₂) :
    d { M with V := V' } S.o₁ v + S.c₁ < d { M with V := V' } S.o₂ v + S.c₂ := by
  have a6 := sa_big j
  have a5 : 0 < sa j ^ 5 := pow_pos (by linarith) _
  have valid : Valid M := h.twin.reg.valid
  have valid' : Valid { M with V := V' } := h.twin.reg'.valid
  have mv' : OnMap { M with V := V' } v := h.twin.onMap ⟨mv, Or.inr tv⟩
  have tv' : turns { M with V := V' } j q v = 0 := by
    unfold turns
    rw [h.twin.fence_eq]
    exact tv
  have le1 : d { M with V := V' } S.o₁ v ≤ d M S.o₁ v := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < min ε (sa j ^ 5 / 10) := lt_min hε (by positivity)
    obtain ⟨l, hl, lt⟩ := exists_walk_lt (h.conn _ _ h.side₁.onMap mv) hε'
    have m1 := min_le_left ε (sa j ^ 5 / 10)
    have m2 := min_le_right ε (sa j ^ 5 / 10)
    have miss : ¬ Meets (ring M j q) l := by
      intro hit
      obtain ⟨z, zr, l1, l2, w1, -, -, le⟩ :=
        first_hit valid (isClosed_Phi _) l _ _ hl hit
      have h1 := onRing_le (j := j) (q := q) valid S zr
      have h2 : pot M S z ≤ d M S.o₁ z + S.c₁ := min_le_left _ _
      have h3 := d_le_cost valid w1
      have h4 := cost_nonneg valid l2
      linarith
    have t1 : turns M j q S.o₁ = 0 := (turns_walk h.twin.reg l _ _ hl miss).trans tv
    obtain ⟨w', c⟩ := h.twin.clean_walk l _ _ hl (clean_of_not_meets l miss)
      ⟨h.side₁.1, Or.inr t1⟩
    have := d_le_cost valid' w'
    linarith
  by_contra hcon
  rw [not_lt] at hcon
  have le2 : d M S.o₂ v ≤ d { M with V := V' } S.o₂ v := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < min ε (sa j ^ 5 / 10) := lt_min hε (by positivity)
    obtain ⟨l, hl, lt⟩ := exists_walk_lt (h.conn' _ v
      (show OnMap { M with V := V' } S.o₂ from h.side₂.onMap) mv') hε'
    have m1 := min_le_left ε (sa j ^ 5 / 10)
    have m2 := min_le_right ε (sa j ^ 5 / 10)
    have miss : ¬ Meets (ring { M with V := V' } j q) l := by
      intro hit
      obtain ⟨z, zr, l1, l2, w1, -, -, le⟩ :=
        first_hit valid' (isClosed_Phi _) l _ _ hl hit
      have h1 := onRing_le (j := j) (q := q) valid' S zr
      have h2 : pot { M with V := V' } S z ≤ d { M with V := V' } S.o₂ z + S.c₂ :=
        min_le_right _ _
      have h3 := d_le_cost valid' w1
      have h4 := cost_nonneg valid' l2
      have h5 := h.onRing_close
      linarith
    have t1 : turns { M with V := V' } j q S.o₂ = 0 :=
      (turns_walk h.twin.reg' l _ _ hl miss).trans tv'
    obtain ⟨w', c⟩ := h.twin.symm.clean_walk l _ _ hl (clean_of_not_meets l miss)
      ⟨h.side₂.1, Or.inr t1⟩
    have := d_le_cost (M := M) valid w'
    have c' : cost M l ≤ cost { M with V := V' } l := c
    linarith
  linarith

/-- **A type which occurs near the cell occurs, in the other map, on a larger scale.** -/
lemma Pair.type (h : Pair M V' S j q) {y : ℂ} (my : OnMap M y) (hy : dist y (xc q) < sa j)
    (type : d M S.o₁ y + S.c₁ < d M S.o₂ y + S.c₂) :
    (∃ v, OnMap { M with V := V' } v ∧ dist v (xc q) < sa j ^ 7 ∧
        d { M with V := V' } S.o₁ v + S.c₁ < d { M with V := V' } S.o₂ v + S.c₂) ∨
      (|S.c₁ - S.c₂ - d { M with V := V' } S.o₁ S.o₂| ≤ sa j ^ 7 ∧
        dist S.o₁ (xc q) ≤ sa j ^ 7) := by
  have a6 := sa_big j
  have a1 : (1 : ℝ) ≤ sa j := by linarith
  have a5 : 0 < sa j ^ 5 := pow_pos (by linarith) _
  have valid : Valid M := h.twin.reg.valid
  have valid' : Valid { M with V := V' } := h.twin.reg'.valid
  have μ0 : 0 < M.μ := lt_of_lt_of_le one_pos valid.one_le_μ
  -- distances of size `μ a⁵` are far below `a⁷`
  have big : ∀ t : ℝ, t ≤ M.μ * sa j ^ 5 + 2 * sa j → t < sa j ^ 7 := by
    intro t ht
    have h1 : M.μ * sa j ^ 5 ≤ sa j ^ 6 := by
      have := mul_le_mul_of_nonneg_right h.speed a5.le
      have e : sa j ^ 6 = sa j * sa j ^ 5 := by ring
      linarith
    have h2 : sa j ≤ sa j ^ 6 := le_self_pow₀ a1 (by norm_num)
    have h3 : (4 : ℝ) * sa j ^ 6 ≤ sa j ^ 7 := by
      have e : sa j ^ 7 = sa j * sa j ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    have h4 : 0 < sa j ^ 6 := pow_pos (by linarith) _
    linarith
  have dist_le : ∀ u v : ℂ, Joined M u v → dist u v ≤ M.μ * d M u v := by
    intro u v juv
    have := dist_le_d valid juv
    rw [div_le_iff₀ μ0] at this
    linarith
  have j1y := h.conn _ _ h.side₁.onMap my
  have j2y := h.conn _ _ h.side₂.onMap my
  have ty : turns M j q y ≠ 0 := turns_inner h.twin.reg (by linarith)
  have value : pot M S y = d M S.o₁ y + S.c₁ := min_eq_left type.le
  have upper : d M S.o₁ y + S.c₁ ≤ onRing M S j q + sa j ^ 5 / 10 := by
    have : pot M S y - sa j ^ 5 / 10 ≤ onRing M S j q := by
      refine le_onRing h.twin.reg S fun z hz => ?_
      have c := (ball_to_ring h.twin.reg my hy.le hz).symm
      have fz := (far_ring h.twin.reg hz).1
      have t1 := d_triangle valid (h.conn _ _ h.side₁.onMap fz) c.1
      have t2 := d_triangle valid (h.conn _ _ h.side₂.onMap fz) c.1
      have c2 := c.2
      have : pot M S y ≤ pot M S z + sa j ^ 5 / 10 := by
        unfold pot
        rw [← min_add_add_right]
        exact min_le_min (by linarith) (by linarith)
      linarith
    linarith
  by_cases case : turns M j q S.o₁ = 0 ∧ S.c₁ ≤ onRing M S j q - sa j ^ 5 / 2
  · obtain ⟨t1, c1⟩ := case
    refine Or.inl ?_
    set η := (d M S.o₂ y + S.c₂) - (d M S.o₁ y + S.c₁) with hη
    have η0 : 0 < η := by linarith
    set ε := min (η / 2) (sa j ^ 5 / 10) with hε
    have ε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have ε1 : ε ≤ η / 2 := min_le_left _ _
    have ε2 : ε ≤ sa j ^ 5 / 10 := min_le_right _ _
    have reach : onRing M S j q ≤ S.c₁ + d M S.o₁ y := by
      have : onRing M S j q - S.c₁ ≤ d M S.o₁ y := by
        refine le_d j1y fun l hl => ?_
        have hit := meets_of_turns h.twin.reg hl (fun e => ty (e.symm.trans t1))
        obtain ⟨z, zr, l1, l2, w1, -, -, le⟩ :=
          first_hit valid (isClosed_Phi _) l _ _ hl hit
        have h1 := onRing_le (j := j) (q := q) valid S zr
        have h2 : pot M S z ≤ d M S.o₁ z + S.c₁ := min_le_left _ _
        have h3 := d_le_cost valid w1
        have h4 := cost_nonneg valid l2
        linarith
      linarith
    obtain ⟨l, hl, lt⟩ := exists_walk_lt j1y ε0
    set t := onRing M S j q - sa j ^ 5 / 2 - S.c₁ with ht
    have low := d_le_cost valid hl
    obtain ⟨v, l1, l2, w1, w2, k1, k2⟩ :=
      walk_split valid l _ _ hl t (by linarith) (by linarith)
    have mv : OnMap M v := onMap_of_walk w2 my
    have dv := (d_le_cost valid w1).trans k1
    have dvy := (d_le_cost valid w2).trans k2
    have early : d M S.o₁ v + S.c₁ ≤ onRing M S j q - sa j ^ 5 / 2 := by linarith
    have vtype : d M S.o₁ v + S.c₁ < d M S.o₂ v + S.c₂ := by
      have := d_triangle valid (h.conn _ _ h.side₂.onMap mv) ⟨l2, w2⟩
      linarith
    have tv : turns M j q v = 0 := by
      by_contra hc
      have hit := meets_of_turns h.twin.reg w1 (fun e => hc (e.symm.trans t1))
      obtain ⟨z, zr, l3, l4, w3, -, -, le⟩ :=
        first_hit valid (isClosed_Phi _) l1 _ _ w1 hit
      have h1 := onRing_le (j := j) (q := q) valid S zr
      have h2 : pot M S z ≤ d M S.o₁ z + S.c₁ := min_le_left _ _
      have h3 := d_le_cost valid w3
      have h4 := cost_nonneg valid l4
      linarith
    refine ⟨v, h.twin.onMap ⟨mv, Or.inr tv⟩, ?_, h.early mv tv early vtype⟩
    refine big _ ?_
    have h1 := dist_le v y ⟨l2, w2⟩
    have h2 : d M v y ≤ sa j ^ 5 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 μ0.le
    have h4 := dist_triangle v y (xc q)
    linarith
  · have close : dist S.o₁ (xc q) < sa j ^ 7 := by
      refine big _ ?_
      by_cases t1 : turns M j q S.o₁ = 0
      · have c1 : onRing M S j q - sa j ^ 5 / 2 < S.c₁ := not_le.1 fun c => case ⟨t1, c⟩
        have h1 := dist_le _ _ j1y
        have h2 : d M S.o₁ y ≤ sa j ^ 5 := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 μ0.le
        have h4 := dist_triangle S.o₁ y (xc q)
        linarith
      · have h1 := near_of_turns h.twin.reg t1
        have h2 := mul_nonneg μ0.le a5.le
        linarith
    have j21 := h.conn _ _ h.side₂.onMap h.side₁.onMap
    have at1 : S.c₁ < d M S.o₂ S.o₁ + S.c₂ := by
      have := d_triangle valid j21 j1y
      linarith
    by_cases at2 : S.c₁ < d { M with V := V' } S.o₂ S.o₁ + S.c₂
    · refine Or.inl ⟨S.o₁, show OnMap { M with V := V' } S.o₁ from h.side₁.onMap, close, ?_⟩
      rw [d_self valid', zero_add]
      exact at2
    · refine Or.inr ⟨?_, close.le⟩
      rw [not_lt] at at2
      have s1 := (h.twin.near h.conn (Or.inl h.side₂) (Or.inl h.side₁)).2
      have s2 : d M S.o₂ S.o₁ ≤ d { M with V := V' } S.o₂ S.o₁ + sa j ^ 5 / 5 :=
        (h.symm.twin.near h.conn' (Or.inl h.side₂) (Or.inl h.side₁)).2
      have small : sa j ^ 5 ≤ sa j ^ 7 := pow_le_pow_right₀ a1 (by norm_num)
      rw [d_comm S.o₁, abs_le]
      constructor <;> linarith

/-- A nearly cheapest point near the cell gives one in the other map. -/
lemma Pair.low (h : Pair M V' S j q) {x : ℂ} (mx : OnMap M x) (hx : dist x (xc q) < sa j)
    {g : ℝ} (hg : g ≤ sa j ^ 6) (low : pot M S x + toRight M x < best M S + g) :
    ∃ z, OnMap { M with V := V' } z ∧ dist z (xc q) < sa j ^ 7 ∧
      pot { M with V := V' } S z + toRight { M with V := V' } z
        < best { M with V := V' } S + (sa j ^ 7) ^ 6 := by
  have a6 := sa_big j
  have a1 : (1 : ℝ) ≤ sa j := by linarith
  have a5 : 0 < sa j ^ 5 := pow_pos (by linarith) _
  have valid : Valid M := h.twin.reg.valid
  have valid' : Valid { M with V := V' } := h.twin.reg'.valid
  obtain ⟨z, hz⟩ := ring_nonempty h.twin.reg
  have fz := far_ring h.twin.reg hz
  have c := ball_to_ring h.twin.reg mx hx.le hz
  have p1 : pot M S z ≤ pot M S x + sa j ^ 5 / 10 := by
    have t1 := d_triangle valid (h.conn _ _ h.side₁.onMap mx) c.1
    have t2 := d_triangle valid (h.conn _ _ h.side₂.onMap mx) c.1
    have c2 := c.2
    unfold pot
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have p2 := h.pot_ring hz
  have r1 : toRight M z - sa j ^ 5 / 10 ≤ toRight M x := by
    refine le_toRight valid fun y ys ye => ?_
    have t := d_triangle valid c.symm.1 (h.conn x y mx (OnSide.onMap ⟨ys, Or.inr ye⟩))
    have c2 := c.symm.2
    have := toRight_le valid z ys ye
    linarith
  have r2 : toRight { M with V := V' } z - sa j ^ 5 / 5 ≤ toRight M z := by
    refine le_toRight valid fun y ys ye => ?_
    have := (h.twin.near h.conn (Or.inr fz) (Or.inl ⟨ys, Or.inr ye⟩)).2
    have := toRight_le (M := { M with V := V' }) valid' z ys ye
    linarith
  have r3 : ∀ o, OnSide M o → toRight M o - sa j ^ 5 / 5 ≤ toRight { M with V := V' } o := by
    intro o ho
    refine le_toRight valid' fun y ys ye => ?_
    have s : d M o y ≤ d { M with V := V' } o y + sa j ^ 5 / 5 :=
      (h.symm.twin.near h.conn' (Or.inl ho) (Or.inl ⟨ys, Or.inr ye⟩)).2
    have := toRight_le valid o (y := y) ys ye
    linarith
  have r4 : best M S - sa j ^ 5 / 5 ≤ best { M with V := V' } S := by
    have s1 := r3 _ h.side₁
    have s2 := r3 _ h.side₂
    unfold best
    rw [← min_sub_sub_right]
    exact min_le_min (by linarith) (by linarith)
  have small : sa j ^ 6 + sa j ^ 5 ≤ (sa j ^ 7) ^ 6 := by
    have h1 : sa j ^ 5 ≤ sa j ^ 6 := pow_le_pow_right₀ a1 (by norm_num)
    have h2 : sa j ^ 7 ≤ (sa j ^ 7) ^ 6 := le_self_pow₀ (one_le_pow₀ a1) (by norm_num)
    have h3 : 2 * sa j ^ 6 ≤ sa j ^ 7 := by
      have e : sa j ^ 7 = sa j * sa j ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    linarith
  refine ⟨z, h.twin.onMap fz, ?_, by linarith⟩
  have h1 := (Phi_near h.twin.reg hz).1
  have h2 : 2 * sa j ≤ sa j ^ 7 := by
    have h3 : sa j ^ 2 ≤ sa j ^ 7 := pow_le_pow_right₀ a1 (by norm_num)
    have h4 : 2 * sa j ≤ sa j ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  linarith

/-- **Lemma 7.1: erasing.** -/
theorem Pair.erase (h : Pair M V' S j q) {g : ℝ} (hg : g ≤ sa j ^ 6)
    (hc : Contact M S (xc q) (sa j) g) :
    Contact { M with V := V' } S (xc q) (sa j ^ 7) ((sa j ^ 7) ^ 6) ∨
      Special { M with V := V' } S (xc q) (sa j ^ 7) := by
  obtain ⟨y1, m1, d1, t1⟩ := hc.one
  obtain ⟨y2, m2, d2, t2⟩ := hc.two
  obtain ⟨x, mx, dx, low⟩ := hc.low
  rcases h.type m1 d1 t1 with a | a
  swap
  · exact Or.inr (Or.inl a)
  rcases h.swap.type m2 d2 t2 with b | b
  swap
  · refine Or.inr (Or.inr ?_)
    have e := d_comm (M := { M with V := V' }) S.o₂ S.o₁
    exact ⟨e ▸ b.1, b.2⟩
  exact Or.inl ⟨a, b, h.low mx dx hg low⟩

end Cut
end ProximityRoutesKPZ
