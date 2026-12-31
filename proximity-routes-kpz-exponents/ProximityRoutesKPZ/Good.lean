/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.FastPaths

/-!
# Good squares (Lemma 3.1 of chapter 1)

A square of side `s ^ 10` is good if the small squares near it hold points, no path with decreasing
steps goes far from it, and it does not hold too many points. Bad squares are rare, and in a good
square any two points are joined by a short route of the relative neighbourhood graph.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear
open scoped ENNReal Topology Nat

namespace ProximityRoutesKPZ
namespace Good

universe u

/-- The closed square with centre `z` and half side `h`. -/
def sq (z : ℂ) (h : ℝ) : Set ℂ := {w | |w.re - z.re| ≤ h ∧ |w.im - z.im| ≤ h}

lemma norm_le_of_sq {z w : ℂ} {h : ℝ} (hw : w ∈ sq z h) : dist w z ≤ 3 / 2 * h := by
  have h0 : 0 ≤ h := (abs_nonneg _).trans hw.1
  refine dist_le_of_abs hw.1 hw.2 |>.trans (le_of_eq ?_)
  ring

lemma sq_subset_closedBall (z : ℂ) (h : ℝ) : sq z h ⊆ closedBall z (3 / 2 * h) :=
  fun _ hw => mem_closedBall.2 (norm_le_of_sq hw)

lemma isBounded_sq (z : ℂ) (h : ℝ) : Bornology.IsBounded (sq z h) :=
  isBounded_closedBall.subset (sq_subset_closedBall z h)

lemma measurableSet_sq (z : ℂ) (h : ℝ) : MeasurableSet (sq z h) :=
  (measurableSet_le ((Complex.measurable_re.sub_const _).norm) measurable_const).inter
    (measurableSet_le ((Complex.measurable_im.sub_const _).norm) measurable_const)

lemma mem_sq_of_dist {z w v : ℂ} {h d : ℝ} (hw : w ∈ sq z h) (hv : dist v w ≤ d) :
    v ∈ sq z (h + d) := by
  rw [dist_eq_norm] at hv
  have h1 := (Complex.abs_re_le_norm (v - w)).trans hv
  have h2 := (Complex.abs_im_le_norm (v - w)).trans hv
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  have a := abs_sub_le v.re w.re z.re
  have b := abs_sub_le v.im w.im z.im
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

lemma sq_mono {z : ℂ} {h h' : ℝ} (hh : h ≤ h') : sq z h ⊆ sq z h' :=
  fun _ hw => ⟨hw.1.trans hh, hw.2.trans hh⟩

lemma convex_sq (z : ℂ) (h : ℝ) : Convex ℝ (sq z h) := by
  have e : sq z h = Complex.reLm ⁻¹' closedBall z.re h ∩ Complex.imLm ⁻¹' closedBall z.im h := by
    ext w
    simp [sq, Real.dist_eq]
  rw [e]
  exact ((convex_closedBall _ _).linear_preimage _).inter
    ((convex_closedBall _ _).linear_preimage _)

/-! ### Paths with decreasing steps -/

/-- The lengths of the steps of a list. -/
noncomputable def stepLengths : List ℂ → List ℝ
  | [] => []
  | [_] => []
  | a :: b :: l => dist a b :: stepLengths (b :: l)

/-- The steps decrease, and all are shorter than `B`. -/
def Desc (B : ℝ) (l : List ℂ) : Prop := (B :: stepLengths l).IsChain (· > ·)

lemma stepLengths_append : ∀ (l : List ℂ) (x : ℂ) (r : List ℂ),
    stepLengths (l ++ x :: r) = stepLengths (l ++ [x]) ++ stepLengths (x :: r)
  | [], x, r => rfl
  | [a], x, r => rfl
  | a :: b :: l, x, r => by
    have := stepLengths_append (b :: l) x r
    simp only [List.cons_append, stepLengths] at this ⊢
    rw [this]

lemma desc_pairwise {B : ℝ} {l : List ℂ} (h : Desc B l) :
    (B :: stepLengths l).Pairwise (· > ·) := List.isChain_iff_pairwise.1 h

/-- Cut a descending path at `x` and go on to `w` by a step shorter than all its steps. -/
lemma desc_extend {B t : ℝ} {pre post : List ℂ} {x w : ℂ} (h : Desc B (pre ++ x :: post))
    (hB : t < B) (ht : ∀ d ∈ stepLengths (pre ++ x :: post), t < d) (hxw : dist x w = t) :
    Desc B (pre ++ [x, w]) := by
  have e : stepLengths (pre ++ [x, w]) = stepLengths (pre ++ [x]) ++ [t] := by
    rw [stepLengths_append pre x [w]]
    simp [stepLengths, hxw]
  have p := desc_pairwise h
  rw [stepLengths_append, ← List.cons_append] at p
  have p1 := (List.pairwise_append.1 p).1
  refine List.isChain_iff_pairwise.2 ?_
  rw [e, ← List.cons_append]
  refine List.pairwise_append.2 ⟨p1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton.1 hb]
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hB
  · refine ht a ?_
    rw [stepLengths_append]
    exact List.mem_append_left _ ha

/-- A descending path from `x0`, all in `V`, which ends with the step from `a` to `b`. -/
structure Ends (V : Set ℂ) (B : ℝ) (x0 a b : ℂ) (l : List ℂ) : Prop where
  nodup : l.Nodup
  mem : ∀ v ∈ l, v ∈ V
  head : l.head? = some x0
  desc : Desc B l
  last : ∃ pre, l = pre ++ [a, b]

lemma stepLengths_ge {B a b : ℝ} {pre : List ℂ} {x y : ℂ} (h : Desc B (pre ++ [x, y])) :
    ∀ d ∈ stepLengths (pre ++ [x, y]), dist x y ≤ d := by
  intro d hd
  have p := (List.pairwise_cons.1 (desc_pairwise h)).2
  rw [stepLengths_append pre x [y]] at p hd
  rcases List.mem_append.1 hd with hd | hd
  · exact ((List.pairwise_append.1 p).2.2 d hd _ (by simp [stepLengths])).le
  · simp only [stepLengths, List.mem_singleton] at hd
    exact hd.ge

/-- A shorter pair which shares a point with the last step extends the path. -/
lemma Ends.extend {V : Set ℂ} {B : ℝ} {x0 a b c d : ℂ} {l : List ℂ} (h : Ends V B x0 a b l)
    (hc : c ∈ V) (hd : d ∈ V) (hcd : c ≠ d) (hlt : dist c d < dist a b)
    (hshare : c = a ∨ c = b ∨ d = a ∨ d = b) :
    ∃ x y l', Ends V B x0 x y l' ∧ (x = c ∧ y = d ∨ x = d ∧ y = c) := by
  classical
  obtain ⟨pre0, hl⟩ := h.last
  -- the first point of the path which is an end of the new pair
  have ex : ∃ v ∈ l, v = c ∨ v = d := by
    rcases hshare with e | e | e | e
    · exact ⟨a, by simp [hl], Or.inl e.symm⟩
    · exact ⟨b, by simp [hl], Or.inl e.symm⟩
    · exact ⟨a, by simp [hl], Or.inr e.symm⟩
    · exact ⟨b, by simp [hl], Or.inr e.symm⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
    (show (l.find? fun v => decide (v = c ∨ v = d)).isSome by
      rw [List.find?_isSome]
      obtain ⟨v, hv, hv'⟩ := ex
      exact ⟨v, hv, decide_eq_true hv'⟩)
  obtain ⟨hxcd, pre, post, hsplit, hpre⟩ := List.find?_eq_some_iff_append.1 hx
  have hxcd' : x = c ∨ x = d := of_decide_eq_true hxcd
  have hpre' : ∀ v ∈ pre, v ≠ c ∧ v ≠ d := by
    intro v hv
    have := hpre v hv
    simpa using this
  obtain ⟨w, hw, hxw, hwx, hwc⟩ : ∃ w, (x = c ∧ w = d ∨ x = d ∧ w = c) ∧ dist x w = dist c d ∧
      w ≠ x ∧ (w = c ∨ w = d) := by
    rcases hxcd' with rfl | rfl
    · exact ⟨d, Or.inl ⟨rfl, rfl⟩, rfl, hcd.symm, Or.inr rfl⟩
    · exact ⟨c, Or.inr ⟨rfl, rfl⟩, dist_comm _ _, hcd, Or.inl rfl⟩
  have hge : ∀ e ∈ stepLengths l, dist a b ≤ e := by
    rw [hl]
    exact stepLengths_ge (a := 0) (b := 0) (hl ▸ h.desc)
  have hB : dist a b < B := by
    have p := (List.pairwise_cons.1 (desc_pairwise h.desc)).1
    refine p _ ?_
    rw [hl, stepLengths_append pre0 a [b]]
    exact List.mem_append_right _ (by simp [stepLengths])
  have desc' : Desc B (pre ++ [x, w]) := by
    refine desc_extend (post := post) (hsplit ▸ h.desc) (hlt.trans hB) (fun e he => ?_) hxw
    exact lt_of_lt_of_le hlt (hge e (hsplit ▸ he))
  have nd := h.nodup
  rw [hsplit] at nd
  have nd' := List.nodup_append.1 nd
  refine ⟨x, w, pre ++ [x, w], ⟨?_, fun v hv => ?_, ?_, desc', pre, rfl⟩, hw⟩
  · refine List.nodup_append.2 ⟨nd'.1, by simp [hwx.symm], fun u hu v hv => ?_⟩
    rcases List.mem_pair.1 hv with rfl | rfl
    · exact nd'.2.2 u hu v (by simp)
    · rintro rfl
      rcases hwc with e | e
      exacts [(hpre' u hu).1 e, (hpre' u hu).2 e]
  · rcases List.mem_append.1 hv with hv | hv
    · exact h.mem v (hsplit ▸ List.mem_append_left _ hv)
    rcases List.mem_pair.1 hv with rfl | rfl
    · exact h.mem _ (hsplit ▸ List.mem_append_right _ (by simp))
    · rcases hwc with e | e
      exacts [e ▸ hc, e ▸ hd]
  · have := h.head
    rw [hsplit] at this
    cases pre with
    | nil => simpa using this
    | cons p pre => simpa using this

/-! ### Good squares -/

/-- A path with decreasing steps from the middle of the square whose last point is the first one
far from the start. -/
def Viol (s : ℝ) (z : ℂ) (k : ℕ) : Set (Fin (k + 1) → ℂ) :=
  {x | Function.Injective x ∧ (∀ i : Fin k, dist (x i.castSucc) (x i.succ) < 4 * s) ∧
    (StrictAnti fun i : Fin k => dist (x i.castSucc) (x i.succ)) ∧ x 0 ∈ sq z (2 * s ^ 10) ∧
    (∀ i : Fin k, dist (x i.castSucc) (x 0) < s ^ 10 / 4) ∧ s ^ 10 / 4 ≤ dist (x (Fin.last k)) (x 0)}

/-- A good square with centre `z` and side `s ^ 10`. -/
structure IsGood (V : Set ℂ) (s : ℝ) (z : ℂ) : Prop where
  occ : ∀ w ∈ sq z (9 / 2 * s ^ 10), ∃ v ∈ V, idx s (v - z) = idx s (w - z)
  nopath : ∀ (k : ℕ), ∀ x ∈ Viol s z k, ¬ ∀ i, x i ∈ V
  count : (V ∩ sq z (9 / 2 * s ^ 10)).ncard ≤ ⌊s ^ 30⌋₊

lemma getElem_stepLengths : ∀ (l : List ℂ) (i : ℕ) (hi : i + 1 < l.length),
    ∃ h : i < (stepLengths l).length, (stepLengths l)[i] = dist (l[i]'(by omega)) l[i + 1]
  | [], i, hi => by simp at hi
  | [_], i, hi => by simp at hi
  | a :: b :: l, 0, _ => ⟨by simp [stepLengths], rfl⟩
  | a :: b :: l, i + 1, hi => by
    obtain ⟨h, e⟩ := getElem_stepLengths (b :: l) i (by simpa using hi)
    exact ⟨by simpa [stepLengths] using h, by simpa [stepLengths] using e⟩

/-- In a good square the descending paths from its middle stay near their starts. -/
lemma IsGood.stays {V : Set ℂ} {s : ℝ} {z : ℂ} (hg : IsGood V s z) (hs : 0 < s) (l : List ℂ)
    (x0 : ℂ) (hnd : l.Nodup) (hV : ∀ v ∈ l, v ∈ V) (hhead : l.head? = some x0)
    (hdesc : Desc (4 * s) l) (hx0 : x0 ∈ sq z (2 * s ^ 10)) : ∀ v ∈ l, dist v x0 < s ^ 10 / 4 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hfar⟩ := hcon
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
  have hex : ∃ k, ∃ h : k < l.length, s ^ 10 / 4 ≤ dist (l[k]'h) x0 := ⟨j, hj, hfar⟩
  obtain ⟨hk, hfk⟩ := Nat.find_spec hex
  set k := Nat.find hex with hkd
  have l0 : ∀ h : 0 < l.length, l[0]'h = x0 := by
    intro h
    rw [List.head?_eq_some_head (List.length_pos_iff.1 h)] at hhead
    rw [← Option.some.inj hhead, List.head_eq_getElem]
  have p := desc_pairwise hdesc
  rw [List.pairwise_cons] at p
  set x : Fin (k + 1) → ℂ := fun i => l[i.1]'(lt_of_lt_of_le i.2 hk) with hx
  have x0e : x 0 = x0 := l0 _
  have st : ∀ i : Fin k, ∃ h : i.1 < (stepLengths l).length,
      dist (x i.castSucc) (x i.succ) = (stepLengths l)[i.1] := by
    intro i
    obtain ⟨h, e⟩ := getElem_stepLengths l i.1 (by have := i.2; omega)
    exact ⟨h, e.symm⟩
  refine hg.nopath k x ⟨fun i i' h => ?_, fun i => ?_, fun i i' h => ?_, x0e ▸ hx0, fun i => ?_, ?_⟩
    fun i => hV _ (List.getElem_mem _)
  · exact Fin.ext ((hnd.getElem_inj_iff).1 h)
  · obtain ⟨h, e⟩ := st i
    rw [e]
    exact p.1 _ (List.getElem_mem _)
  · obtain ⟨h1, e1⟩ := st i
    obtain ⟨h2, e2⟩ := st i'
    dsimp only
    rw [e1, e2]
    exact List.pairwise_iff_getElem.1 p.2 i.1 i'.1 h1 h2 h
  · rw [x0e]
    have := Nat.find_min hex (show i.1 < Nat.find hex from i.2)
    rw [not_exists] at this
    exact not_le.1 (this _)
  · rw [x0e]
    exact hfk

variable {V : Set ℂ} {s : ℝ} {z : ℂ}

/-- A step of the relative neighbourhood graph inside the square. -/
def Step (V : Set ℂ) (s : ℝ) (z a b : ℂ) : Prop :=
  rngAdj V a b ∧ a ∈ V ∩ sq z (2 * s ^ 10) ∧ b ∈ V ∩ sq z (2 * s ^ 10) ∧ dist a b < 4 * s

lemma step_symm {V : Set ℂ} {s : ℝ} {z a b : ℂ} (h : Relation.ReflTransGen (Step V s z) a b) :
    Relation.ReflTransGen (Step V s z) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    exact Relation.ReflTransGen.head
      ⟨⟨e.1.1.symm, by rw [dist_comm, inter_comm]; exact e.1.2⟩, e.2.2.1, e.2.1,
        by rw [dist_comm]; exact e.2.2.2⟩ ih

/-- The last step of a descending path is replaced by a route of the relative neighbourhood
graph near the start. -/
lemma rng_of_ends (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (hg : IsGood V s z) (hs : 1 ≤ s)
    {x0 : ℂ} (hx0 : x0 ∈ sq z (3 / 2 * s ^ 10 + 2 * s)) (hx02 : x0 ∈ sq z (2 * s ^ 10))
    (hsmall : s ^ 10 / 4 + 3 / 2 * s ^ 10 + 2 * s ≤ 2 * s ^ 10) :
    ∀ (a b : ℂ) (l : List ℂ), Ends V (4 * s) x0 a b l → a ≠ b →
      Relation.ReflTransGen (Step V s z) a b := by
  classical
  have hF : (V ∩ closedBall x0 (s ^ 10)).Finite := by
    refine (hV (‖x0‖ + s ^ 10)).subset (inter_subset_inter_right _ fun w hw => ?_)
    rw [mem_closedBall_zero_iff]
    have h1 := norm_le_norm_add_norm_sub' w x0
    rw [← dist_eq_norm] at h1
    have h2 := mem_closedBall.1 hw
    linarith
  set F := hF.toFinset with hFd
  set cnt : ℝ → ℕ := fun d => ((F ×ˢ F).filter fun p => dist p.1 p.2 < d).card with hcnt
  intro a b
  induction hn : cnt (dist a b) using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    intro l h hab
    have s10 : (0 : ℝ) < s ^ 10 := by positivity
    have near := hg.stays (by linarith) l x0 h.nodup h.mem h.head h.desc hx02
    obtain ⟨pre, hl⟩ := h.last
    have al : a ∈ l := by simp [hl]
    have bl : b ∈ l := by simp [hl]
    have insq : ∀ v, dist v x0 < s ^ 10 / 4 → v ∈ sq z (2 * s ^ 10) := fun v hv =>
      sq_mono (by linarith) (mem_sq_of_dist hx0 hv.le)
    have hd : dist a b < 4 * s := by
      refine (List.pairwise_cons.1 (desc_pairwise h.desc)).1 _ ?_
      rw [hl, stepLengths_append pre a [b]]
      exact List.mem_append_right _ (by simp [stepLengths])
    by_cases hr : rngAdj V a b
    · exact Relation.ReflTransGen.single
        ⟨hr, ⟨h.mem a al, insq a (near a al)⟩, ⟨h.mem b bl, insq b (near b bl)⟩, hd⟩
    have : ∃ p, p ∈ V ∧ dist p a < dist a b ∧ dist p b < dist a b := by
      by_contra hno
      refine hr ⟨hab, Set.disjoint_left.2 fun p hp hpV => hno ⟨p, hpV, ?_, ?_⟩⟩
      exacts [mem_ball.1 hp.1, mem_ball.1 hp.2]
    obtain ⟨p, hpV, hpa, hpb⟩ := this
    have half : ∀ c d : ℂ, c ∈ V → d ∈ V → c ≠ d → dist c d < dist a b →
        (c = a ∨ c = b ∨ d = a ∨ d = b) → Relation.ReflTransGen (Step V s z) c d := by
      intro c d hc hd' hcd hlt hshare
      obtain ⟨x, y, l', h', hxy⟩ := h.extend hc hd' hcd hlt hshare
      have near' := hg.stays (by linarith) l' x0 h'.nodup h'.mem h'.head h'.desc hx02
      obtain ⟨pre', hl'⟩ := h'.last
      have xl : x ∈ l' := by simp [hl']
      have yl : y ∈ l' := by simp [hl']
      have dxy : dist x y = dist c d := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, dist_comm _ _]
      have cF : ∀ v ∈ l', v ∈ F := by
        intro v hv
        rw [hFd, Set.Finite.mem_toFinset]
        exact ⟨h'.mem v hv, mem_closedBall.2 ((near' v hv).le.trans (by linarith))⟩
      have dec : cnt (dist x y) < n := by
        rw [← hn, dxy]
        refine Finset.card_lt_card ⟨fun q hq => ?_, fun hsub => ?_⟩
        · rw [Finset.mem_filter] at hq ⊢
          exact ⟨hq.1, hq.2.trans hlt⟩
        · have : (x, y) ∈ (F ×ˢ F).filter fun p => dist p.1 p.2 < dist a b := by
            rw [Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨cF x xl, cF y yl⟩, dxy.trans_lt hlt⟩
          have := (Finset.mem_filter.1 (hsub this)).2
          rw [dxy] at this
          exact lt_irrefl _ this
      have xy : x ≠ y := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hcd, hcd.symm]
      have r := ih _ dec x y rfl l' h' xy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact r
      · exact step_symm r
    have pa : p ≠ a := by
      rintro rfl
      exact lt_irrefl _ hpb
    have pb : p ≠ b := by
      rintro rfl
      rw [dist_comm] at hpa
      rw [dist_comm a] at hpa
      exact lt_irrefl _ hpa
    refine (half a p (h.mem a al) hpV pa.symm ?_ (Or.inl rfl)).trans
      (half p b hpV (h.mem b bl) pb hpb (Or.inr (Or.inr (Or.inr rfl))))
    rwa [dist_comm]

/-- Points close to one another in the middle of a good square are joined. -/
lemma rng_near (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (hg : IsGood V s z) (hs : 2 ≤ s)
    {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) (haq : a ∈ sq z (3 / 2 * s ^ 10 + 2 * s))
    (hab : dist a b < 4 * s) : Relation.ReflTransGen (Step V s z) a b := by
  rcases eq_or_ne a b with rfl | hne
  · exact Relation.ReflTransGen.refl
  have h9 : (512 : ℝ) ≤ s ^ 9 := by
    have := pow_le_pow_left₀ zero_le_two hs 9
    norm_num at this
    exact this
  have h10 : 512 * s ≤ s ^ 10 := by
    have := mul_le_mul_of_nonneg_right h9 (show (0 : ℝ) ≤ s by linarith)
    rwa [← pow_succ] at this
  have hsmall : s ^ 10 / 4 + 3 / 2 * s ^ 10 + 2 * s ≤ 2 * s ^ 10 := by linarith
  refine rng_of_ends hV hg (by linarith) haq (sq_mono (by linarith) haq) hsmall a b [a, b]
    ⟨by simp [hne], fun v hv => ?_, rfl, ?_, [], rfl⟩ hne
  · rcases List.mem_pair.1 hv with rfl | rfl <;> assumption
  · refine List.isChain_iff_pairwise.2 ?_
    simp [stepLengths, hab]

/-- **Lemma 3.1, the routes.** In a good square any two points of the middle part are joined by a
short route of the relative neighbourhood graph which stays near the square. -/
lemma exists_route (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (hg : IsGood V s z) (hs : 4 ≤ s)
    {u v : ℂ} (hu : u ∈ V) (hv : v ∈ V) (huq : u ∈ sq z (3 / 2 * s ^ 10))
    (hvq : v ∈ sq z (3 / 2 * s ^ 10)) :
    ∃ l : List ℂ, l.IsChain (fun a b => rngAdj V a b ∧ dist a b < 4 * s) ∧ l.Nodup ∧
      l.head? = some u ∧ l.getLast? = some v ∧
      (∀ w ∈ l, w ∈ V ∧ w ∈ sq z (2 * s ^ 10)) ∧ pathLength l ≤ s ^ 40 := by
  classical
  have hs0 : (0 : ℝ) < s := by linarith
  set N := ⌈2 * dist u v / s⌉₊ + 1 with hN
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  set w : ℕ → ℂ := fun i => AffineMap.lineMap u v ((i : ℝ) / N) with hw
  have wq : ∀ i ≤ N, w i ∈ sq z (3 / 2 * s ^ 10) := by
    intro i hi
    have : w i ∈ segment ℝ u v := by
      rw [segment_eq_image_lineMap]
      refine ⟨_, ⟨by positivity, ?_⟩, rfl⟩
      rw [div_le_one hN0]
      exact_mod_cast hi
    exact (convex_sq z _).segment_subset huq hvq this
  have wstep : ∀ i, dist (w i) (w (i + 1)) ≤ s / 2 := by
    intro i
    have e : dist ((i : ℝ) / N) ((((i + 1 : ℕ)) : ℝ) / N) = 1 / N := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN0]
      push_cast
      rw [show (i : ℝ) - (i + 1) = -1 by ring, abs_neg, abs_one]
    rw [hw]
    dsimp only
    rw [dist_lineMap_lineMap, e, div_mul_eq_mul_div, one_mul, div_le_iff₀ hN0]
    have h1 : 2 * dist u v / s ≤ N := by
      rw [hN]
      push_cast
      linarith [Nat.le_ceil (2 * dist u v / s)]
    rw [div_le_iff₀ hs0] at h1
    linarith
  have hocc : ∀ i, i ≤ N → ∃ p ∈ V, idx s (p - z) = idx s (w i - z) := fun i hi =>
    hg.occ _ (sq_mono (by
      have : (0 : ℝ) ≤ s ^ 10 := by positivity
      linarith) (wq i hi))
  have pick : ∀ i, ∃ p, i ≤ N → p ∈ V ∧ idx s (p - z) = idx s (w i - z) ∧
      (i = 0 → p = u) ∧ (i = N → p = v) := by
    intro i
    by_cases hi : i ≤ N
    swap
    · exact ⟨0, fun h => (hi h).elim⟩
    by_cases h0 : i = 0
    · refine ⟨u, fun _ => ⟨hu, ?_, fun _ => rfl, fun e => (by omega : False).elim⟩⟩
      simp [hw, h0]
    by_cases hiN : i = N
    · refine ⟨v, fun _ => ⟨hv, ?_, fun e => (h0 e).elim, fun _ => rfl⟩⟩
      simp [hw, hiN, div_self hN0.ne']
    obtain ⟨p, hp, e⟩ := hocc i hi
    exact ⟨p, fun _ => ⟨hp, e, fun h => (h0 h).elim, fun h => (hiN h).elim⟩⟩
  choose p hp using pick
  have close : ∀ i ≤ N, dist (p i) (w i) < 3 / 2 * s := by
    intro i hi
    obtain ⟨-, e, -, -⟩ := hp i hi
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor e1
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor e2
    rw [← sub_div, abs_div, abs_of_pos hs0, div_lt_one hs0] at h1 h2
    have k1 : |(p i).re - (w i).re| ≤ s := by
      refine le_of_lt (lt_of_eq_of_lt ?_ h1)
      simp [Complex.sub_re]
    have k2 : |(p i).im - (w i).im| ≤ s := by
      refine le_of_lt (lt_of_eq_of_lt ?_ h2)
      simp [Complex.sub_im]
    have hsq : dist (p i) (w i) ^ 2 ≤ s ^ 2 + s ^ 2 := by
      rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im]
      have a := sq_le_sq' (abs_le.1 k1).1 (abs_le.1 k1).2
      have b := sq_le_sq' (abs_le.1 k2).1 (abs_le.1 k2).2
      nlinarith
    nlinarith [dist_nonneg (x := p i) (y := w i)]
  have pq : ∀ i ≤ N, p i ∈ sq z (3 / 2 * s ^ 10 + 2 * s) := fun i hi =>
    mem_sq_of_dist (wq i hi) ((close i hi).le.trans (by linarith))
  have chain : ∀ i ≤ N, Relation.ReflTransGen (Step V s z) u (p i) := by
    intro i
    induction i with
    | zero =>
      intro h
      rw [(hp 0 h).2.2.1 rfl]
    | succ i ih =>
      intro hi
      have hi' : i ≤ N := by omega
      refine (ih hi').trans (rng_near hV hg (by linarith) (hp i hi').1 (hp _ hi).1 (pq i hi') ?_)
      have t := dist_triangle4 (p i) (w i) (w (i + 1)) (p (i + 1))
      have c1 := close i hi'
      have c2 := close (i + 1) hi
      rw [dist_comm] at c2
      linarith [wstep i]
  have total := chain N le_rfl
  rw [(hp N le_rfl).2.2.2 rfl] at total
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen total
  have uq : u ∈ V ∩ sq z (2 * s ^ 10) := by
    refine ⟨hu, sq_mono ?_ huq⟩
    have : (0 : ℝ) ≤ s ^ 10 := by positivity
    linarith
  have allmem : ∀ (l : List ℂ) (a : ℂ), (a :: l).IsChain (Step V s z) →
      a ∈ V ∩ sq z (2 * s ^ 10) → ∀ x ∈ a :: l, x ∈ V ∩ sq z (2 * s ^ 10) := by
    intro l
    induction l with
    | nil =>
      intro a _ ha x hx
      rwa [List.mem_singleton.1 hx]
    | cons b l ih =>
      intro a hc ha x hx
      rw [List.isChain_cons_cons] at hc
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, ih b hc.2 hc.1.2.2.1 x hx]
  obtain ⟨m, hm, hnd, hhead, hlst, hsub, -⟩ := exists_nodup_chain (u :: l) hl
  have mmem : ∀ x ∈ m, x ∈ V ∩ sq z (2 * s ^ 10) := fun x hx => allmem l u hl uq x (hsub x hx)
  refine ⟨m, hm.imp fun _ _ h => ⟨h.1, h.2.2.2⟩, hnd, by rw [hhead]; rfl, ?_, mmem, ?_⟩
  · rw [hlst, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]
  -- few points and short steps
  have hcard : m.length ≤ ⌊s ^ 30⌋₊ := by
    have hfin : (V ∩ sq z (9 / 2 * s ^ 10)).Finite := by
      refine (hV (‖z‖ + 3 / 2 * (9 / 2 * s ^ 10))).subset
        (inter_subset_inter_right _ fun x hx => ?_)
      rw [mem_closedBall_zero_iff]
      have h1 := norm_le_norm_add_norm_sub' x z
      rw [← dist_eq_norm] at h1
      linarith [norm_le_of_sq hx]
    rw [← List.toFinset_card_of_nodup hnd]
    refine le_trans ?_ hg.count
    rw [ncard_eq_toFinset_card _ hfin]
    refine Finset.card_le_card fun x hx => ?_
    rw [List.mem_toFinset] at hx
    rw [Set.Finite.mem_toFinset]
    refine ⟨(mmem x hx).1, sq_mono ?_ (mmem x hx).2⟩
    have : (0 : ℝ) ≤ s ^ 10 := by positivity
    linarith
  have len : ∀ (m : List ℂ), m.IsChain (Step V s z) → pathLength m ≤ m.length * (4 * s) := by
    intro m
    induction m with
    | nil => simp [pathLength]
    | cons a m ih =>
      intro hc
      cases m with
      | nil =>
        simp only [pathLength, List.length_singleton, Nat.cast_one, one_mul]
        linarith
      | cons b m =>
        rw [List.isChain_cons_cons] at hc
        have := ih hc.2
        simp only [pathLength, List.length_cons] at this ⊢
        push_cast at this ⊢
        linarith [hc.1.2.2.2]
  refine (len m hm).trans ?_
  have h1 : (m.length : ℝ) ≤ s ^ 30 :=
    (Nat.cast_le.2 hcard).trans (Nat.floor_le (by positivity))
  have h2 : 4 * s ≤ s ^ 10 := by
    have := le_self_pow₀ (show (1 : ℝ) ≤ s by linarith) (show (9 : ℕ) ≠ 0 by norm_num)
    have := mul_le_mul_of_nonneg_right (hs.trans this) hs0.le
    rwa [← pow_succ] at this
  have := mul_le_mul h1 h2 (by positivity) (by positivity)
  rwa [← pow_add] at this

end Good
end ProximityRoutesKPZ
