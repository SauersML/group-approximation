/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Contacts

/-!
# A new route along fences (Proposition 8.1 of chapter 1)

A list of points goes from a face to the right face. Some of its steps are roads of the map, the
others lie inside fences. There is a walk of the map which goes along the roads and, instead of the
other steps, along the fences.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Winding
open scoped Real

namespace ProximityRoutesKPZ
namespace Cut

variable {M : Map} {j j' : ℕ} {q q' : ℤ × ℤ}

/-! ### The closed region of a fence -/

lemma convex_strip (M : Map) : Convex ℝ (strip M) := by
  have e : strip M = Complex.reLm ⁻¹' Icc 0 M.n := rfl
  rw [e]
  exact (convex_Icc _ _).linear_preimage _

lemma continuous_clamp (M : Map) : Continuous (clamp M) := by
  have e : clamp M = fun p : ℂ => ((max 0 (min M.n p.re) : ℝ) : ℂ) + p.im * Complex.I := by
    funext p
    apply Complex.ext <;> simp [clamp]
  rw [e]
  fun_prop

lemma isOpen_avoids : ∀ l : List ℂ, IsOpen {x | Avoids x l}
  | [] => by
    have e : {x : ℂ | Avoids x []} = univ := eq_univ_of_forall fun _ => List.isChain_nil
    rw [e]
    exact isOpen_univ
  | [a] => by
    have e : {x : ℂ | Avoids x [a]} = univ := eq_univ_of_forall fun _ => List.isChain_singleton _
    rw [e]
    exact isOpen_univ
  | a :: b :: r => by
    have e : {x : ℂ | Avoids x (a :: b :: r)} = (segment ℝ a b)ᶜ ∩ {x | Avoids x (b :: r)} := by
      ext x
      exact avoids_cons_cons
    have c : IsClosed (segment ℝ a b) := by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
    rw [e]
    exact c.isOpen_compl.inter (isOpen_avoids (b :: r))

lemma isPreconnected_polyline : ∀ l : List ℂ, IsPreconnected {x | ¬ Avoids x l}
  | [] => by
    have e : {x : ℂ | ¬ Avoids x []} = ∅ :=
      eq_empty_of_forall_notMem fun _ h => h List.isChain_nil
    rw [e]
    exact isPreconnected_empty
  | [a] => by
    have e : {x : ℂ | ¬ Avoids x [a]} = ∅ :=
      eq_empty_of_forall_notMem fun _ h => h (List.isChain_singleton _)
    rw [e]
    exact isPreconnected_empty
  | [a, b] => by
    have e : {x : ℂ | ¬ Avoids x [a, b]} = segment ℝ a b := by
      ext x
      simp [Avoids]
    rw [e]
    exact (convex_segment a b).isPreconnected
  | a :: b :: c :: r => by
    have e : {x : ℂ | ¬ Avoids x (a :: b :: c :: r)}
        = segment ℝ a b ∪ {x | ¬ Avoids x (b :: c :: r)} := by
      ext x
      simp only [mem_setOf_eq, mem_union, avoids_cons_cons (a := a) (b := b), not_and_or, not_not]
    rw [e]
    refine IsPreconnected.union b (right_mem_segment ℝ a b) ?_
      (convex_segment a b).isPreconnected (isPreconnected_polyline (b :: c :: r))
    exact fun h => (avoids_cons_cons.1 h).1 (left_mem_segment ℝ b c)

/-- The fence and its inside. -/
def disc (M : Map) (j : ℕ) (q : ℤ × ℤ) : Set ℂ :=
  {x | x ∈ strip M ∧ (x ∈ ring M j q ∨ turns M j q x ≠ 0)}

lemma ring_subset_strip (h : Regular M j q) : ring M j q ⊆ strip M :=
  fun _ hz => (Phi_near h hz).2

lemma ring_subset_disc (h : Regular M j q) : ring M j q ⊆ disc M j q :=
  fun _ hz => ⟨ring_subset_strip h hz, Or.inl hz⟩

lemma mem_ring_of_not_avoids {x : ℂ} (hs : x ∈ strip M)
    (hx : ¬ Avoids x (fenceOf M.V j (xc q))) : x ∈ ring M j q :=
  ⟨x, hx, clamp_of_mem hs⟩

/-- The turning does not change near a point off the polyline. -/
lemma turns_locally (h : Regular M j q) {x : ℂ} (hx : Avoids x (fenceOf M.V j (xc q))) :
    ∃ ε > (0 : ℝ), ∀ y ∈ ball x ε,
      Avoids y (fenceOf M.V j (xc q)) ∧ turns M j q y = turns M j q x := by
  obtain ⟨ε, ε0, sub⟩ := Metric.isOpen_iff.1 (isOpen_avoids (fenceOf M.V j (xc q))) x hx
  refine ⟨ε, ε0, fun y hy => ⟨sub hy, ?_⟩⟩
  have F := h.fence
  obtain ⟨v0, h1, h2⟩ := F.closed
  refine turn_eq_of_preconnected (convex_ball x ε).isPreconnected h1 h2 (fun u hu => ?_) hy
    (mem_ball_self ε0)
  have au : Avoids u (fenceOf M.V j (xc q)) := sub hu
  exact ⟨au, fun e => not_avoids_vertex h.two_le (List.mem_of_head? h1) (e ▸ au)⟩

lemma isOpen_outer (h : Regular M j q) :
    IsOpen {x | Avoids x (fenceOf M.V j (xc q)) ∧ turns M j q x = 0} := by
  refine Metric.isOpen_iff.2 fun x hx => ?_
  obtain ⟨ε, ε0, H⟩ := turns_locally h hx.1
  exact ⟨ε, ε0, fun y hy => ⟨(H y hy).1, (H y hy).2.trans hx.2⟩⟩

lemma isOpen_inner (h : Regular M j q) :
    IsOpen {x | Avoids x (fenceOf M.V j (xc q)) ∧ turns M j q x ≠ 0} := by
  refine Metric.isOpen_iff.2 fun x hx => ?_
  obtain ⟨ε, ε0, H⟩ := turns_locally h hx.1
  exact ⟨ε, ε0, fun y hy => ⟨(H y hy).1, (H y hy).2 ▸ hx.2⟩⟩

lemma isClosed_disc (h : Regular M j q) : IsClosed (disc M j q) := by
  have e : disc M j q = strip M ∩
      ({x | Avoids x (fenceOf M.V j (xc q)) ∧ turns M j q x = 0}ᶜ ∪ ring M j q) := by
    ext x
    refine and_congr_right fun xs => ?_
    constructor
    · rintro (hr | ht)
      · exact Or.inr hr
      · exact Or.inl fun c => ht c.2
    · rintro (ho | hr)
      · by_cases a : Avoids x (fenceOf M.V j (xc q))
        · exact Or.inr fun c => ho ⟨a, c⟩
        · exact Or.inl (mem_ring_of_not_avoids xs a)
      · exact Or.inl hr
  have cs : IsClosed (strip M) :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)
  rw [e]
  exact cs.inter ((isOpen_outer h).isClosed_compl.union (isClosed_Phi _))

/-- A connected set which does not meet the fence is on one side. -/
lemma subset_disc_of_preconnected (h : Regular M j q) {T : Set ℂ} (hT : IsPreconnected T)
    (sub : T ⊆ strip M) (dis : Disjoint T (ring M j q)) {x : ℂ} (xT : x ∈ T)
    (hx : x ∈ disc M j q) : T ⊆ disc M j q := by
  have av : ∀ u ∈ T, Avoids u (fenceOf M.V j (xc q)) := by
    intro u hu
    by_contra c
    exact disjoint_left.1 dis hu (mem_ring_of_not_avoids (sub hu) c)
  have tx : turns M j q x ≠ 0 := hx.2.resolve_left (disjoint_left.1 dis xT)
  have key : T ⊆ {x | Avoids x (fenceOf M.V j (xc q)) ∧ turns M j q x ≠ 0} := by
    refine hT.subset_left_of_subset_union (isOpen_inner h) (isOpen_outer h)
      (disjoint_left.2 fun u h1 h2 => h1.2 h2.2) (fun u hu => ?_) ⟨x, xT, av x xT, tx⟩
    by_cases t : turns M j q u = 0
    · exact Or.inr ⟨av u hu, t⟩
    · exact Or.inl ⟨av u hu, t⟩
  exact fun u hu => ⟨sub hu, Or.inr (key hu).2⟩

lemma isPreconnected_ring (M : Map) (j : ℕ) (q : ℤ × ℤ) : IsPreconnected (ring M j q) :=
  (isPreconnected_polyline _).image _ (continuous_clamp M).continuousOn

/-- A fence which meets the region of another fence, without meeting it, lies in it. -/
lemma ring_subset_of_meet (h : Regular M j q) (h' : Regular M j' q')
    (dis : Disjoint (ring M j q) (ring M j' q')) {x : ℂ} (hx : x ∈ ring M j' q')
    (hx' : x ∈ disc M j q) : ring M j' q' ⊆ disc M j q :=
  subset_disc_of_preconnected h (isPreconnected_ring M j' q') (ring_subset_strip h') dis.symm hx
    hx'

/-- Above every point of the region there is a point of the fence. -/
lemma exists_above (h : Regular M j q) {x : ℂ} (hx : x ∈ disc M j q) :
    ∃ w ∈ ring M j q, w.re = x.re ∧ x.im ≤ w.im := by
  by_cases xr : x ∈ ring M j q
  · exact ⟨x, xr, rfl, le_rfl⟩
  have ht : turns M j q x ≠ 0 := hx.2.resolve_left xr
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
  obtain ⟨z, hz, hn⟩ := meets_line h (x := x) (y := y) (fun e => ht (e.trans ty))
  have zz : z.re = x.re ∧ x.im ≤ z.im := by
    obtain ⟨a, b, a0, b0, hab, rfl⟩ := hz
    constructor
    · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, hy]
      rw [← add_mul, hab, one_mul]
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, hy]
      have e : a * x.im + b * (x.im + 10 * sa j) = (a + b) * x.im + b * (10 * sa j) := by ring
      rw [e, hab, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg b0 (by linarith))
  have zs : z ∈ strip M := by
    refine ⟨?_, ?_⟩
    · rw [zz.1]
      exact hx.1.1
    · rw [zz.1]
      exact hx.1.2
  exact ⟨z, mem_ring_of_not_avoids zs hn, zz⟩

lemma isCompact_ring (h : Regular M j q) : IsCompact (ring M j q) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_Phi _) ?_
  exact (isBounded_iff_subset_closedBall (xc q)).2
    ⟨_, fun z hz => mem_closedBall.2 (Phi_near h hz).1⟩

/-- Two fences which do not meet cannot lie inside each other. -/
lemma not_nested_both (h : Regular M j q) (h' : Regular M j' q')
    (dis : Disjoint (ring M j q) (ring M j' q')) (s : ring M j q ⊆ disc M j' q')
    (s' : ring M j' q' ⊆ disc M j q) : False := by
  obtain ⟨m, hm, top⟩ := ((isCompact_ring h).union (isCompact_ring h')).exists_isMaxOn
    ((ring_nonempty h).mono subset_union_left) Complex.continuous_im.continuousOn
  have eq : ∀ {a b : ℂ}, a.re = b.re → b.im ≤ a.im → a.im ≤ b.im → a = b :=
    fun r h1 h2 => Complex.ext r (le_antisymm h2 h1)
  rcases hm with hm | hm
  · obtain ⟨w, hw, re, im⟩ := exists_above h' (s hm)
    have e : w = m := eq re im (top (Or.inr hw))
    exact disjoint_left.1 dis hm (e ▸ hw)
  · obtain ⟨w, hw, re, im⟩ := exists_above h (s' hm)
    have e : w = m := eq re im (top (Or.inl hw))
    exact disjoint_left.1 dis (e ▸ hw) hm

/-- The first point of a closed set on a segment. -/
lemma exists_first {S : Set ℂ} (hS : IsClosed S) {a b : ℂ} (h : ∃ z ∈ segment ℝ a b, z ∈ S) :
    ∃ e ∈ segment ℝ a b, e ∈ S ∧ ∀ u ∈ segment ℝ a e, u ∈ S → u = e := by
  have c : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨z, hz, zS⟩ := h
  obtain ⟨e, ⟨es, eS⟩, low⟩ := (c.inter_right hS).exists_isMinOn ⟨z, hz, zS⟩
    (continuous_const.dist continuous_id : Continuous fun u => dist a u).continuousOn
  refine ⟨e, es, eS, fun u hu uS => ?_⟩
  have us : u ∈ segment ℝ a b :=
    (convex_segment a b).segment_subset (left_mem_segment ℝ a b) es hu
  have h1 : dist a e ≤ dist a u := low ⟨us, uS⟩
  have h2 := dist_add_dist_of_mem_segment hu
  have h3 : dist u e = 0 := le_antisymm (by linarith) dist_nonneg
  exact dist_eq_zero.1 h3

/-- A segment which first meets the region at its end ends on the fence. -/
lemma mem_ring_of_first (h : Regular M j q) {p e : ℂ} (ps : p ∈ strip M) (he : e ∈ disc M j q)
    (hp : p ∉ disc M j q) (first : ∀ u ∈ segment ℝ p e, u ∈ disc M j q → u = e) :
    e ∈ ring M j q := by
  by_contra er
  have te : turns M j q e ≠ 0 := he.2.resolve_left er
  have tp : turns M j q p = 0 := by
    by_contra c
    exact hp ⟨ps, Or.inr c⟩
  obtain ⟨w, hw, hn⟩ := meets_line h (x := p) (y := e) (fun c => te (c.symm.trans tp))
  have ws : w ∈ strip M := (convex_strip M).segment_subset ps he.1 hw
  have wr := mem_ring_of_not_avoids ws hn
  exact er (first w hw (ring_subset_disc h wr) ▸ wr)

/-- If the fence of one region lies in another region, then the whole region does. -/
lemma disc_subset_of_ring (h : Regular M j q) (h' : Regular M j' q')
    (dis : Disjoint (ring M j q) (ring M j' q')) (sub : ring M j q ⊆ disc M j' q') :
    disc M j q ⊆ disc M j' q' := by
  intro y hy
  by_contra ny
  have yr : y ∉ ring M j q := fun c => ny (sub c)
  obtain ⟨w0, hw0, re0, im0⟩ := exists_above h hy
  obtain ⟨w, hw, wr, first⟩ := exists_first (isClosed_Phi (M := M) _) (a := y) (b := w0)
    ⟨w0, right_mem_segment ℝ y w0, hw0⟩
  have wr' : w ∈ ring M j q := wr
  have ws := ring_subset_strip h wr'
  -- the segment from `y` to `w` meets the other fence
  have hit : ∃ v ∈ segment ℝ y w, v ∈ ring M j' q' := by
    by_contra c
    have d : Disjoint (segment ℝ y w) (ring M j' q') :=
      disjoint_left.2 fun v h1 h2 => c ⟨v, h1, h2⟩
    exact ny (subset_disc_of_preconnected h' (convex_segment y w).isPreconnected
      ((convex_strip M).segment_subset hy.1 ws) d (right_mem_segment ℝ y w) (sub wr')
      (left_mem_segment ℝ y w))
  obtain ⟨v, hv, vr⟩ := hit
  have sv : segment ℝ y v ⊆ segment ℝ y w :=
    (convex_segment y w).segment_subset (left_mem_segment ℝ y w) hv
  have d : Disjoint (segment ℝ y v) (ring M j q) := by
    refine disjoint_left.2 fun u hu ur => ?_
    have e : u = w := first u (sv hu) ur
    have h1 := dist_add_dist_of_mem_segment hv
    have h2 := dist_add_dist_of_mem_segment (e ▸ hu : w ∈ segment ℝ y v)
    have h3 : dist v w = 0 := by
      rw [dist_comm w v] at h2
      exact le_antisymm (by linarith [dist_nonneg (x := v) (y := w)]) dist_nonneg
    exact disjoint_left.1 dis wr' (dist_eq_zero.1 h3 ▸ vr)
  have vd : v ∈ disc M j q :=
    subset_disc_of_preconnected h (convex_segment y v).isPreconnected
      ((convex_strip M).segment_subset hy.1 (ring_subset_strip h' vr)) d
      (left_mem_segment ℝ y v) hy (right_mem_segment ℝ y v)
  exact not_nested_both h h' dis sub (ring_subset_of_meet h h' dis vr vd)

/-- Two regions which meet, while their fences do not, lie one in the other. -/
lemma disc_nested (h : Regular M j q) (h' : Regular M j' q')
    (dis : Disjoint (ring M j q) (ring M j' q')) {x : ℂ} (hx : x ∈ disc M j q)
    (hx' : x ∈ disc M j' q') : disc M j q ⊆ disc M j' q' ∨ disc M j' q' ⊆ disc M j q := by
  obtain ⟨w0, hw0, re0, im0⟩ := exists_above h hx
  have cl : IsClosed (ring M j q ∪ ring M j' q') := (isClosed_Phi _).union (isClosed_Phi _)
  obtain ⟨w, hw, wr, first⟩ := exists_first cl (a := x) (b := w0)
    ⟨w0, right_mem_segment ℝ x w0, Or.inl hw0⟩
  have ws : w ∈ strip M := wr.elim (fun c => ring_subset_strip h c)
    fun c => ring_subset_strip h' c
  have sxw : segment ℝ x w ⊆ strip M := (convex_strip M).segment_subset hx.1 ws
  -- up to `w` the segment meets the other fence nowhere
  have side : ∀ {i k : ℕ} {a b : ℤ × ℤ}, Regular M i a → Regular M k b →
      Disjoint (ring M i a) (ring M k b) → x ∈ disc M k b → w ∈ ring M i a →
      (∀ u ∈ segment ℝ x w, u ∈ ring M k b → u = w) → ring M i a ⊆ disc M k b := by
    intro i k a b ha hb d xb wa only
    have d' : Disjoint (segment ℝ x w) (ring M k b) :=
      disjoint_left.2 fun u h1 h2 => disjoint_left.1 d wa (only u h1 h2 ▸ h2)
    have wd := subset_disc_of_preconnected hb (convex_segment x w).isPreconnected sxw d'
      (left_mem_segment ℝ x w) xb (right_mem_segment ℝ x w)
    exact ring_subset_of_meet hb ha d.symm wa wd
  rcases wr with wr | wr
  · exact Or.inl (disc_subset_of_ring h h' dis
      (side h h' dis hx' wr fun u hu ur => first u hu (Or.inr ur)))
  · exact Or.inr (disc_subset_of_ring h' h dis.symm
      (side h' h dis.symm hx wr fun u hu ur => first u hu (Or.inl ur)))

/-! ### The weight of a list -/

/-- Both points lie well inside the fence of one of the cells. -/
def Inner (M : Map) (L : ℤ × ℤ → ℕ) (Z : Finset (ℤ × ℤ)) (a b : ℂ) : Prop :=
  ∃ z ∈ Z, a ∈ strip M ∧ b ∈ strip M ∧ dist a (xc z) ≤ 145 / 100 * sa (L z) ∧
    dist b (xc z) ≤ 145 / 100 * sa (L z)

variable {L : ℤ × ℤ → ℕ} {Z : Finset (ℤ × ℤ)}

lemma segment_subset_disc (h : Regular M j q) {a b : ℂ} (as : a ∈ strip M) (bs : b ∈ strip M)
    (ad : dist a (xc q) ≤ 145 / 100 * sa j) (bd : dist b (xc q) ≤ 145 / 100 * sa j) :
    segment ℝ a b ⊆ disc M j q := by
  intro u hu
  refine ⟨(convex_strip M).segment_subset as bs hu, Or.inr (turns_inner h ?_)⟩
  exact mem_closedBall.1 ((convex_closedBall _ _).segment_subset (mem_closedBall.2 ad)
    (mem_closedBall.2 bd) hu)

open Classical in
/-- The cost of the steps of a list which are not inside a fence. -/
noncomputable def gsum (M : Map) (L : ℤ × ℤ → ℕ) (Z : Finset (ℤ × ℤ)) : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if Inner M L Z a b then 0 else stepCost M a b) + gsum M L Z (b :: l)

lemma gsum_nonneg (h : Valid M) : ∀ l, 0 ≤ gsum M L Z l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => by
    refine add_nonneg ?_ (gsum_nonneg h (b :: l))
    split
    · exact le_rfl
    · exact stepCost_nonneg h a b

lemma gsum_le_cost (h : Valid M) : ∀ l, gsum M L Z l ≤ cost M l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => by
    refine add_le_add ?_ (gsum_le_cost h (b :: l))
    split
    · exact stepCost_nonneg h a b
    · exact le_rfl

lemma gsum_append : ∀ (l m : List ℂ) (x : ℂ),
    gsum M L Z (l ++ x :: m) = gsum M L Z (l ++ [x]) + gsum M L Z (x :: m)
  | [], m, x => by simp [gsum]
  | [a], m, x => by
    simp only [List.cons_append, List.nil_append, gsum, add_zero]
  | a :: b :: l, m, x => by
    have := gsum_append (b :: l) m x
    simp only [List.cons_append, gsum] at this ⊢
    rw [this, add_assoc]

/-! ### Entering and leaving a set -/

lemma exists_entry {S : Set ℂ} : ∀ (l : List ℂ) (x : ℂ), l.head? = some x → x ∉ S → Meets S l →
    ∃ pre a b post, l = pre ++ a :: b :: post ∧ ¬ Meets S (pre ++ [a]) ∧
      ∃ z ∈ segment ℝ a b, z ∈ S
  | [], x, hx, _, _ => by simp at hx
  | [c], x, hx, xS, m => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    exact absurd (hx ▸ m : x ∈ S) xS
  | c :: d :: r, x, hx, xS, m => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    by_cases first : ∃ z ∈ segment ℝ c d, z ∈ S
    · exact ⟨[], c, d, r, rfl, xS, first⟩
    have dS : d ∉ S := fun c' => first ⟨d, right_mem_segment ℝ _ _, c'⟩
    obtain ⟨pre, a, b, post, e, miss, hit⟩ :=
      exists_entry (d :: r) d rfl dS (m.resolve_left first)
    refine ⟨c :: pre, a, b, post, by rw [e]; rfl, ?_, hit⟩
    rcases pre with _ | ⟨p0, pre⟩
    · simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact fun c' => c'.elim first dS
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact fun c' => c'.elim first miss

lemma exists_exit {S : Set ℂ} : ∀ (l : List ℂ) (y : ℂ), l.getLast? = some y → y ∉ S → Meets S l →
    ∃ pre a b post, l = pre ++ a :: b :: post ∧ ¬ Meets S (b :: post) ∧
      ∃ z ∈ segment ℝ a b, z ∈ S
  | [], y, hy, _, _ => by simp at hy
  | [c], y, hy, yS, m => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    exact absurd (hy ▸ m : y ∈ S) yS
  | c :: d :: r, y, hy, yS, m => by
    rw [List.getLast?_cons_cons] at hy
    by_cases later : Meets S (d :: r)
    · obtain ⟨pre, a, b, post, e, miss, hit⟩ := exists_exit (d :: r) y hy yS later
      exact ⟨c :: pre, a, b, post, by rw [e]; rfl, miss, hit⟩
    · exact ⟨[], c, d, r, rfl, later, m.resolve_right later⟩

/-- A list all of whose steps are roads or inner steps, and which does not meet the regions, is a
walk. -/
lemma walk_of_not_meets (hZ : ∀ z ∈ Z, Regular M (L z) z) {S : Set ℂ}
    (hS : ∀ z ∈ Z, disc M (L z) z ⊆ S) : ∀ (l : List ℂ),
    l.IsChain (fun a b => Step M a b ∨ Inner M L Z a b) → ¬ Meets S l →
      l.IsChain (Step M) ∧ cost M l = gsum M L Z l
  | [], _, _ => ⟨List.isChain_nil, rfl⟩
  | [_], _, _ => ⟨List.isChain_singleton _, rfl⟩
  | a :: b :: r, c, m => by
    rw [List.isChain_cons_cons] at c
    have ni : ¬ Inner M L Z a b := by
      rintro ⟨z, hz, as, bs, ad, bd⟩
      exact m (Or.inl ⟨a, left_mem_segment ℝ _ _,
        hS z hz (segment_subset_disc (hZ z hz) as bs ad bd (left_mem_segment ℝ _ _))⟩)
    obtain ⟨w, e⟩ := walk_of_not_meets hZ hS (b :: r) c.2 fun h => m (Or.inr h)
    refine ⟨List.isChain_cons_cons.2 ⟨c.1.resolve_right ni, w⟩, ?_⟩
    simp only [cost, gsum, if_neg ni]
    rw [e]

/-! ### Through fences which meet -/

lemma cheap_rings (hv : Valid M) {H : SimpleGraph (ℤ × ℤ)} {C : Finset (ℤ × ℤ)}
    (hC : ∀ z ∈ C, Regular M (L z) z)
    (adj : ∀ a b, H.Adj a b → b ∈ C ∧ (ring M (L a) a ∩ ring M (L b) b).Nonempty) :
    ∀ {a b : ℤ × ℤ} (p : H.Walk a b), a ∈ C → ∀ x ∈ ring M (L a) a, ∀ y ∈ ring M (L b) b,
      Cheap M x y ((p.support.map fun z => sa (L z) ^ 5 / 20).sum) := by
  intro a b p
  induction p with
  | nil =>
    intro ha x hx y hy
    simpa using Phi_joined (hC _ ha) hx hy
  | @cons a c b e p ih =>
    intro ha x hx y hy
    obtain ⟨cC, v, va, vc⟩ := adj a c e
    have c1 := Phi_joined (hC _ ha) hx va
    have c2 := ih cC v vc y hy
    simpa using c1.trans hv c2

/-! ### The new route -/

/-- **There is a walk along the roads and the fences.** -/
theorem bypass (hv : Valid M) (L : ℤ × ℤ → ℕ) (Z : Finset (ℤ × ℤ))
    (hZ : ∀ z ∈ Z, Regular M (L z) z) (l : List ℂ) (x y : ℂ)
    (chain : l.IsChain fun a b => Step M a b ∨ Inner M L Z a b) (hx : l.head? = some x)
    (hy : l.getLast? = some y) (ys : OnSide M y) (yr : y.re = M.n)
    (start : OnSide M x ∨ (OnMap M x ∧ ∀ z ∈ Z, x ∉ disc M (L z) z)) :
    ∃ t, t ∈ strip M ∧ t.re = M.n ∧ Cheap M x t (gsum M L Z l + ∑ z ∈ Z, sa (L z) ^ 5) := by
  classical
  induction Z using Finset.strongInduction generalizing l x with
  | H Z ih =>
  set U : Set ℂ := ⋃ z ∈ Z, disc M (L z) z with hU
  have Uc : IsClosed U := Z.finite_toSet.isClosed_biUnion fun z hz => isClosed_disc (hZ z hz)
  have inU : ∀ z ∈ Z, disc M (L z) z ⊆ U := fun z hz u hu => mem_iUnion₂.2 ⟨z, hz, hu⟩
  have a50 : ∀ z : ℤ × ℤ, 0 ≤ sa (L z) ^ 5 := fun z =>
    pow_nonneg (le_trans zero_le_one (one_le_sa _)) _
  have sum0 : ∀ T : Finset (ℤ × ℤ), 0 ≤ ∑ z ∈ T, sa (L z) ^ 5 :=
    fun T => Finset.sum_nonneg fun z _ => a50 z
  by_cases meets : ¬ Meets U l
  · obtain ⟨c, e⟩ := walk_of_not_meets hZ inU l chain meets
    have w : Walk M x y l := ⟨c, hx, hy⟩
    refine ⟨y, ys.1, yr, ⟨l, w⟩, (d_le_cost hv w).trans ?_⟩
    rw [e]
    linarith [sum0 Z]
  rw [not_not] at meets
  -- entering the regions
  have entry : ∃ e l1 c0, e ∈ U ∧ l1.IsChain (fun a b => Step M a b ∨ Inner M L Z a b) ∧
      l1.head? = some e ∧ l1.getLast? = some y ∧ c0 + gsum M L Z l1 ≤ gsum M L Z l ∧
      0 ≤ c0 ∧ Cheap M x e c0 ∧ ((e = x ∧ x ∈ U) ∨ ∃ p ∈ strip M, p ∉ U ∧
        ∀ u ∈ segment ℝ p e, u ∈ U → u = e) := by
    by_cases xU : x ∈ U
    · refine ⟨x, l, 0, xU, chain, hx, hy, by rw [zero_add], le_rfl, ?_, Or.inl ⟨rfl, xU⟩⟩
      have w : Walk M x x [x] := ⟨List.isChain_singleton _, rfl, rfl⟩
      exact ⟨⟨_, w⟩, d_le_cost hv w⟩
    obtain ⟨pre, a, b, post, el, miss, hit⟩ := exists_entry l x hx xU meets
    obtain ⟨e, es, eU, first⟩ := exists_first Uc hit
    rw [el] at chain
    have sp := List.isChain_append.1 chain
    have c1 : (pre ++ [a]).IsChain (fun a b => Step M a b ∨ Inner M L Z a b) := by
      have h : ((pre ++ [a]) ++ b :: post).IsChain
          (fun a b => Step M a b ∨ Inner M L Z a b) := by
        rw [List.append_assoc]
        exact chain
      exact (List.isChain_append.1 h).1
    have aU : a ∉ U := fun c => miss (meets_of_mem _ a (by simp) c)
    have ab := List.isChain_cons_cons.1 sp.2.1
    have ni : ¬ Inner M L Z a b := by
      rintro ⟨z, hz, as, bs, ad, bd⟩
      exact aU (inU z hz (segment_subset_disc (hZ z hz) as bs ad bd (left_mem_segment ℝ _ _)))
    have s : Step M a b := ab.1.resolve_right ni
    obtain ⟨s1, s2, cut⟩ := Step.cut hv s es
    obtain ⟨cw, ce⟩ := walk_of_not_meets hZ inU _ c1 miss
    have head : (pre ++ [a]).head? = some x := by
      rw [el] at hx
      cases pre <;> simpa using hx
    have w : Walk M x a (pre ++ [a]) := ⟨cw, head, by simp⟩
    have ea : Cheap M a e (stepCost M a e) := by
      have w' : Walk M a e [a, e] := ⟨List.isChain_pair.2 s1, rfl, rfl⟩
      refine ⟨⟨_, w'⟩, (d_le_cost hv w').trans (le_of_eq ?_)⟩
      simp [cost]
    refine ⟨e, e :: b :: post, gsum M L Z (pre ++ [a]) + stepCost M a e, eU,
      List.isChain_cons_cons.2 ⟨Or.inl s2, ab.2⟩, rfl, ?_, ?_,
      add_nonneg (gsum_nonneg hv _) (stepCost_nonneg hv _ _), ?_,
      Or.inr ⟨a, s.1, aU, first⟩⟩
    · rw [el] at hy
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] at hy
      rwa [List.getLast?_cons_cons]
    · have t : gsum M L Z l = gsum M L Z (pre ++ [a]) + (stepCost M a b + gsum M L Z (b :: post)) := by
        rw [el, gsum_append]
        simp only [gsum, if_neg ni]
      have h1 : gsum M L Z (e :: b :: post) ≤ stepCost M e b + gsum M L Z (b :: post) := by
        simp only [gsum]
        refine add_le_add ?_ le_rfl
        split
        · exact stepCost_nonneg hv _ _
        · exact le_rfl
      linarith
    · have c : Cheap M x a (gsum M L Z (pre ++ [a])) := ⟨⟨_, w⟩, ce ▸ d_le_cost hv w⟩
      exact c.trans hv ea
  obtain ⟨e, l1, c0, eU, chain1, head1, last1, total, c00, xe, how⟩ := entry
  obtain ⟨z0, z0Z, ez0⟩ := mem_iUnion₂.1 eU
  -- the regions which hang together with the first one
  set G : SimpleGraph (ℤ × ℤ) := SimpleGraph.fromRel fun a b =>
    a ∈ Z ∧ b ∈ Z ∧ (disc M (L a) a ∩ disc M (L b) b).Nonempty with hG
  set C := Z.filter fun z => G.Reachable z0 z with hC
  have CZ : C ⊆ Z := Finset.filter_subset _ _
  have z0C : z0 ∈ C := Finset.mem_filter.2 ⟨z0Z, SimpleGraph.Reachable.refl z0⟩
  have closed : ∀ a ∈ C, ∀ b ∈ Z, (disc M (L a) a ∩ disc M (L b) b).Nonempty → b ∈ C := by
    intro a ha b hb ne
    by_cases ab : a = b
    · exact ab ▸ ha
    have ad : G.Adj a b := ⟨ab, Or.inl ⟨CZ ha, hb, ne⟩⟩
    exact Finset.mem_filter.2 ⟨hb, (Finset.mem_filter.1 ha).2.trans ad.reachable⟩
  have reg : ∀ z ∈ C, Regular M (L z) z := fun z hz => hZ z (CZ hz)
  set UC : Set ℂ := ⋃ z ∈ C, disc M (L z) z with hUC
  have UCc : IsClosed UC := C.finite_toSet.isClosed_biUnion fun z hz => isClosed_disc (reg z hz)
  have inUC : ∀ z ∈ C, disc M (L z) z ⊆ UC := fun z hz u hu => mem_iUnion₂.2 ⟨z, hz, hu⟩
  have UCU : UC ⊆ U := iUnion₂_subset fun z hz => inU z (CZ hz)
  -- the largest regions
  set below : ℤ × ℤ → ℤ × ℤ → Prop := fun a b =>
    Disjoint (ring M (L a) a) (ring M (L b) b) ∧ disc M (L a) a ⊆ disc M (L b) b with hbelow
  have irr : ∀ a ∈ C, ¬ below a a := by
    intro a ha h
    obtain ⟨u, hu⟩ := ring_nonempty (reg a ha)
    exact disjoint_left.1 h.1 hu hu
  have tr : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, below a b → below b c → below a c := by
    intro a ha b hb c hc ab bc
    refine ⟨disjoint_left.2 fun u ua uc => ?_, ab.2.trans bc.2⟩
    have ub : u ∈ disc M (L b) b := ab.2 (ring_subset_disc (reg a ha) ua)
    exact not_nested_both (reg b hb) (reg c hc) bc.1
      ((ring_subset_disc (reg b hb)).trans bc.2)
      (ring_subset_of_meet (reg b hb) (reg c hc) bc.1 uc ub)
  set top : ℤ × ℤ → Prop := fun a => ∀ b ∈ C, ¬ below a b with htop
  have up : ∀ z ∈ C, ∃ m ∈ C, top m ∧ (z = m ∨ below z m) := by
    intro z hz
    obtain ⟨m, hm, mx⟩ := (C.filter fun m => z = m ∨ below z m).exists_max_image
      (fun m => (C.filter fun w => below w m).card)
      ⟨z, Finset.mem_filter.2 ⟨hz, Or.inl rfl⟩⟩
    obtain ⟨mC, zm⟩ := Finset.mem_filter.1 hm
    refine ⟨m, mC, fun b hb mb => ?_, zm⟩
    have zb : below z b := zm.elim (fun e => e ▸ mb) fun h => tr z hz m mC b hb h mb
    have le := mx b (Finset.mem_filter.2 ⟨hb, Or.inr zb⟩)
    have lt : (C.filter fun w => below w m).card < (C.filter fun w => below w b).card := by
      refine Finset.card_lt_card ⟨fun w hw => ?_, fun sub => ?_⟩
      · obtain ⟨wC, wm⟩ := Finset.mem_filter.1 hw
        exact Finset.mem_filter.2 ⟨wC, tr w wC m mC b hb wm mb⟩
      · exact irr m mC (Finset.mem_filter.1 (sub (Finset.mem_filter.2 ⟨mC, mb⟩))).2
    omega
  have upsub : ∀ z m : ℤ × ℤ, (z = m ∨ below z m) → disc M (L z) z ⊆ disc M (L m) m :=
    fun z m h => h.elim (fun e => e ▸ subset_rfl) And.right
  -- the fences of the largest regions hang together
  set H : SimpleGraph (ℤ × ℤ) := SimpleGraph.fromRel fun a b =>
    a ∈ C ∧ b ∈ C ∧ (ring M (L a) a ∩ ring M (L b) b).Nonempty with hH
  have Hadj : ∀ a b, H.Adj a b → b ∈ C ∧ (ring M (L a) a ∩ ring M (L b) b).Nonempty := by
    rintro a b ⟨-, h | h⟩
    · exact ⟨h.2.1, h.2.2⟩
    · exact ⟨h.1, inter_comm (ring M (L b) b) _ ▸ h.2.2⟩
  have link : ∀ a ∈ C, ∀ b ∈ C, top a → top b →
      (disc M (L a) a ∩ disc M (L b) b).Nonempty → H.Reachable a b := by
    intro a ha b hb ta tb ⟨u, ua, ub⟩
    by_cases ab : a = b
    · exact ab ▸ SimpleGraph.Reachable.refl a
    by_cases dis : Disjoint (ring M (L a) a) (ring M (L b) b)
    · rcases disc_nested (reg a ha) (reg b hb) dis ua ub with s | s
      · exact absurd ⟨dis, s⟩ (ta b hb)
      · exact absurd ⟨dis.symm, s⟩ (tb a ha)
    · have ad : H.Adj a b := ⟨ab, Or.inl ⟨ha, hb, not_disjoint_iff_nonempty_inter.1 dis⟩⟩
      exact ad.reachable
  have reach : ∀ m ∈ C, top m → disc M (L z0) z0 ⊆ disc M (L m) m → ∀ z ∈ C,
      ∀ m' ∈ C, top m' → (z = m' ∨ below z m') → H.Reachable m m' := by
    intro m mC mt z0m z zC
    have path := (SimpleGraph.reachable_iff_reflTransGen z0 z).1 (Finset.mem_filter.1 zC).2
    have key : z ∈ C ∧ ∀ m' ∈ C, top m' → (z = m' ∨ below z m') → H.Reachable m m' := by
      clear zC
      induction path with
      | refl =>
        refine ⟨z0C, fun m' m'C m't h => link m mC m' m'C mt m't ?_⟩
        obtain ⟨u, hu⟩ := ring_nonempty (reg z0 z0C)
        have ud := ring_subset_disc (reg z0 z0C) hu
        exact ⟨u, z0m ud, upsub _ _ h ud⟩
      | @tail a b _ ad ih' =>
        obtain ⟨aC, ih'⟩ := ih'
        have ne : (disc M (L a) a ∩ disc M (L b) b).Nonempty := by
          rcases ad.2 with h | h
          · exact h.2.2
          · exact inter_comm (disc M (L b) b) _ ▸ h.2.2
        have bZ : b ∈ Z := by
          rcases ad.2 with h | h
          · exact h.2.1
          · exact h.1
        have bC := closed a aC b bZ ne
        refine ⟨bC, fun m' m'C m't h => ?_⟩
        obtain ⟨ma, maC, mat, ham⟩ := up a aC
        refine (ih' ma maC mat ham).trans (link ma maC m' m'C mat m't ?_)
        obtain ⟨u, ua, ub⟩ := ne
        exact ⟨u, upsub _ _ ham ua, upsub _ _ h ub⟩
    exact key.2
  -- a point of a largest fence, reached from the start
  have enter : ∀ p e : ℂ, p ∈ strip M → p ∉ UC → e ∈ UC →
      (∀ u ∈ segment ℝ p e, u ∈ UC → u = e) →
      ∃ m ∈ C, top m ∧ e ∈ ring M (L m) m ∧ ∃ z ∈ C, e ∈ disc M (L z) z ∧ (z = m ∨ below z m) := by
    intro p e ps pU eU' first
    obtain ⟨z, zC, ez⟩ := mem_iUnion₂.1 eU'
    obtain ⟨m, mC, mt, zm⟩ := up z zC
    refine ⟨m, mC, mt, ?_, z, zC, ez, zm⟩
    exact mem_ring_of_first (reg m mC) ps (upsub _ _ zm ez) (fun c => pU (inUC m mC c))
      fun u hu um => first u hu (inUC m mC um)
  have side : ∀ a : ℂ, OnSide M a → ∀ m ∈ C, a ∈ disc M (L m) m →
      ∃ r ∈ ring M (L m) m, Cheap M a r (sa (L m) ^ 5 / 10) := by
    intro a as m mC am
    by_cases ar : a ∈ ring M (L m) m
    · refine ⟨a, ar, ?_⟩
      have w : Walk M a a [a] := ⟨List.isChain_singleton _, rfl, rfl⟩
      exact ⟨⟨_, w⟩, (d_le_cost hv w).trans (div_nonneg (a50 m) (by norm_num))⟩
    obtain ⟨r, hr⟩ := ring_nonempty (reg m mC)
    exact ⟨r, hr, side_to_ring (reg m mC) as (am.2.resolve_left ar) hr⟩
  have one : ∀ m ∈ C, sa (L m) ^ 5 ≤ ∑ z ∈ C, sa (L z) ^ 5 :=
    fun m hm => Finset.single_le_sum (fun z _ => a50 z) hm
  -- the point of a largest fence at the start
  have first : ∃ m ∈ C, top m ∧ disc M (L z0) z0 ⊆ disc M (L m) m ∧ ∃ r ∈ ring M (L m) m,
      Cheap M x r (c0 + sa (L m) ^ 5 / 10) := by
    obtain ⟨m, mC, mt, zm⟩ := up z0 z0C
    have em : e ∈ disc M (L m) m := upsub _ _ zm ez0
    rcases how with ⟨ex, -⟩ | ⟨p, ps, pU, fst⟩
    · have xm : x ∈ disc M (L m) m := ex ▸ em
      have xs : OnSide M x := by
        rcases start with s | ⟨-, out⟩
        · exact s
        · exact absurd xm (out m (CZ mC))
      obtain ⟨r, hr, c⟩ := side x xs m mC xm
      exact ⟨m, mC, mt, upsub _ _ zm, r, hr, c.mono (by linarith)⟩
    · have er : e ∈ ring M (L m) m :=
        mem_ring_of_first (reg m mC) ps em (fun c => pU (inU m (CZ mC) c))
          fun u hu um => fst u hu (inU m (CZ mC) um)
      exact ⟨m, mC, mt, upsub _ _ zm, e, er,
        xe.mono (le_add_of_nonneg_right (div_nonneg (a50 m) (by norm_num)))⟩
  obtain ⟨m, mC, mt, z0m, r, rm, xr⟩ := first
  -- from there to any point of a largest fence
  have along : ∀ z ∈ C, ∀ m' ∈ C, top m' → (z = m' ∨ below z m') → ∀ f ∈ ring M (L m') m',
      Cheap M r f (∑ z ∈ C, sa (L z) ^ 5 / 20) := by
    intro z zC m' m'C m't zm' f hf
    obtain ⟨p⟩ := reach m mC mt z0m z zC m' m'C m't zm'
    have c := cheap_rings hv (C := C) reg Hadj p.bypass mC r rm f hf
    refine c.mono ?_
    have nd := (SimpleGraph.Walk.bypass_isPath p).support_nodup
    rw [← List.sum_toFinset _ nd]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
      fun w _ _ => div_nonneg (a50 w) (by norm_num)
    have sub : ∀ {a b : ℤ × ℤ} (p : H.Walk a b), a ∈ C → ∀ w ∈ p.support, w ∈ C := by
      intro a b p
      induction p with
      | nil =>
        intro ha w hw
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ ha
      | cons e p ih' =>
        intro ha w hw
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        exact hw.elim (fun e => e ▸ ha) (ih' (Hadj _ _ e).1 w)
    exact sub _ mC w (List.mem_toFinset.1 hw)
  have half : ∑ z ∈ C, sa (L z) ^ 5 / 20 = (∑ z ∈ C, sa (L z) ^ 5) / 20 := by
    rw [Finset.sum_div]
  have split : ∑ z ∈ Z \ C, sa (L z) ^ 5 + ∑ z ∈ C, sa (L z) ^ 5 = ∑ z ∈ Z, sa (L z) ^ 5 :=
    Finset.sum_sdiff CZ
  have g1 := gsum_nonneg (L := L) (Z := Z) hv l1
  by_cases yU : y ∈ UC
  · obtain ⟨z, zC, yz⟩ := mem_iUnion₂.1 yU
    obtain ⟨m', m'C, m't, zm'⟩ := up z zC
    obtain ⟨f, hf, c⟩ := side y ys m' m'C (upsub _ _ zm' yz)
    have all := (xr.trans hv (along z zC m' m'C m't zm' f hf)).trans hv c.symm
    refine ⟨y, ys.1, yr, all.mono ?_⟩
    rw [half]
    have := one m mC
    have := one m' m'C
    have := sum0 (Z \ C)
    have := sum0 C
    linarith
  -- leaving the regions for the last time
  have meets1 : Meets UC l1 := by
    refine meets_of_mem _ e (List.mem_of_head? head1) ?_
    exact inUC z0 z0C ez0
  obtain ⟨pre, a, b, post, el, miss, hit⟩ := exists_exit l1 y last1 yU meets1
  have chain2 : (a :: b :: post).IsChain (fun a b => Step M a b ∨ Inner M L Z a b) := by
    rw [el] at chain1
    exact (List.isChain_append.1 chain1).2.1
  have ab := List.isChain_cons_cons.1 chain2
  have bU : b ∉ UC := fun c => miss (meets_of_mem _ b (by simp) c)
  have ni : ¬ Inner M L Z a b := by
    rintro ⟨z, hz, as, bs, ad, bd⟩
    obtain ⟨u, us, uU⟩ := hit
    obtain ⟨w, wC, uw⟩ := mem_iUnion₂.1 uU
    have sub := segment_subset_disc (hZ z hz) as bs ad bd
    have zC : z ∈ C := closed w wC z hz ⟨u, uw, sub us⟩
    exact bU (inUC z zC (sub (right_mem_segment ℝ _ _)))
  have s : Step M a b := ab.1.resolve_right ni
  obtain ⟨f, fs, fU, fst⟩ := exists_first UCc (a := b) (b := a)
    (by rw [segment_symm]; exact hit)
  rw [segment_symm] at fs
  obtain ⟨-, s2, cut⟩ := Step.cut hv s fs
  obtain ⟨m', m'C, m't, fm', z, zC, fz, zm'⟩ := enter b f s.2.1 bU fU fst
  have rf := along z zC m' m'C m't zm' f fm'
  have fout : ∀ w ∈ Z \ C, f ∉ disc M (L w) w := by
    intro w hw c
    obtain ⟨wZ, wC⟩ := Finset.mem_sdiff.1 hw
    exact wC (closed z zC w wZ ⟨f, fz, c⟩)
  have sub : Z \ C ⊂ Z := by
    refine ⟨Finset.sdiff_subset, fun c => ?_⟩
    exact (Finset.mem_sdiff.1 (c z0Z)).2 z0C
  have chain3 : (f :: b :: post).IsChain (fun a b => Step M a b ∨ Inner M L (Z \ C) a b) := by
    refine List.isChain_cons_cons.2 ⟨Or.inl s2, ?_⟩
    have c := ab.2
    have key : ∀ t : List ℂ, t.IsChain (fun a b => Step M a b ∨ Inner M L Z a b) →
        ¬ Meets UC t → t.IsChain (fun a b => Step M a b ∨ Inner M L (Z \ C) a b) ∧
          gsum M L (Z \ C) t = gsum M L Z t := by
      intro t
      induction t with
      | nil => exact fun _ _ => ⟨List.isChain_nil, rfl⟩
      | cons a t ih' =>
        cases t with
        | nil => exact fun _ _ => ⟨List.isChain_singleton _, rfl⟩
        | cons b t =>
          intro c m
          rw [List.isChain_cons_cons] at c ⊢
          have iff : Inner M L (Z \ C) a b ↔ Inner M L Z a b := by
            constructor
            · rintro ⟨z, hz, h⟩
              exact ⟨z, (Finset.mem_sdiff.1 hz).1, h⟩
            · rintro ⟨z, hz, as, bs, ad, bd⟩
              refine ⟨z, Finset.mem_sdiff.2 ⟨hz, fun zC => m ?_⟩, as, bs, ad, bd⟩
              exact Or.inl ⟨a, left_mem_segment ℝ _ _,
                inUC z zC (segment_subset_disc (hZ z hz) as bs ad bd (left_mem_segment ℝ _ _))⟩
          obtain ⟨c', g⟩ := ih' c.2 fun h => m (Or.inr h)
          refine ⟨⟨c.1.imp id iff.2, c'⟩, ?_⟩
          simp only [gsum, iff, g]
    exact (key _ c miss).1
  have geq : gsum M L (Z \ C) (b :: post) = gsum M L Z (b :: post) := by
    have key : ∀ t : List ℂ, ¬ Meets UC t → gsum M L (Z \ C) t = gsum M L Z t := by
      intro t
      induction t with
      | nil => exact fun _ => rfl
      | cons a t ih' =>
        cases t with
        | nil => exact fun _ => rfl
        | cons b t =>
          intro m
          have iff : Inner M L (Z \ C) a b ↔ Inner M L Z a b := by
            constructor
            · rintro ⟨z, hz, h⟩
              exact ⟨z, (Finset.mem_sdiff.1 hz).1, h⟩
            · rintro ⟨z, hz, as, bs, ad, bd⟩
              refine ⟨z, Finset.mem_sdiff.2 ⟨hz, fun zC => m ?_⟩, as, bs, ad, bd⟩
              exact Or.inl ⟨a, left_mem_segment ℝ _ _,
                inUC z zC (segment_subset_disc (hZ z hz) as bs ad bd (left_mem_segment ℝ _ _))⟩
          simp only [gsum, iff, ih' fun h => m (Or.inr h)]
    exact key _ miss
  have fmap : OnMap M f := (far_ring (reg m' m'C) fm').1
  have last3 : (f :: b :: post).getLast? = some y := by
    rw [el, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] at last1
    rwa [List.getLast?_cons_cons]
  obtain ⟨t, ts, tr', ct⟩ := ih (Z \ C) sub (fun w hw => hZ w (Finset.mem_sdiff.1 hw).1)
    (f :: b :: post) f chain3 rfl last3 (Or.inr ⟨fmap, fout⟩)
  have all := (xr.trans hv rf).trans hv ct
  refine ⟨t, ts, tr', all.mono ?_⟩
  have g3 : gsum M L (Z \ C) (f :: b :: post) ≤ gsum M L Z l1 := by
    have h1 : gsum M L (Z \ C) (f :: b :: post)
        ≤ stepCost M f b + gsum M L Z (b :: post) := by
      rw [← geq]
      simp only [gsum]
      refine add_le_add ?_ le_rfl
      split
      · exact stepCost_nonneg hv _ _
      · exact le_rfl
    have h2 : stepCost M a b + gsum M L Z (b :: post) ≤ gsum M L Z l1 := by
      rw [el, gsum_append]
      have e : gsum M L Z (a :: b :: post) = stepCost M a b + gsum M L Z (b :: post) := by
        simp only [gsum, if_neg ni]
      rw [e]
      exact le_add_of_nonneg_left (gsum_nonneg hv _)
    have h3 : stepCost M f b ≤ stepCost M a b :=
      le_trans (le_add_of_nonneg_left (stepCost_nonneg hv _ _)) cut
    linarith
  rw [half]
  have := one m mC
  have := sum0 C
  linarith

end Cut
end ProximityRoutesKPZ
