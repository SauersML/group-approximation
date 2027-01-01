/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Solution
public import ProximityRoutesKPZ.Planarity
public import ProximityRoutesKPZ.Chains
public import ProximityRoutesKPZ.Measurability
public import ProximityRoutesKPZ.IrregularProb
public import ProximityRoutesKPZ.FenceWalk

/-!
# The two points added at `0` and `r`

Adding the points `0` and `r` to the Poisson process changes the length of a shortest route by an
amount with a second moment which is bounded uniformly in `r`. Around each of the two places there
is a good ring, whose fence is a closed walk of the network both with and without the added points.
So a route without them and a route with them differ only inside the two fences. No second linear
bound is needed. Hence the bounds for the length between the nearest points give the bounds for the
length between `0` and `r`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric ProbabilityTheory Filter
open ProximityRoutesKPZ.Fence ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Winding
open ProximityRoutesKPZ.Cells
open scoped Real ENNReal Topology

namespace ProximityRoutesKPZ
namespace Added

universe u

variable {E : Set ℂ → ℂ → ℂ → Prop} {V W F : Set ℂ} {s : ℝ} {p : ℂ}

/-! ### Lists -/

lemma pathLength_append_left : ∀ l m : List ℂ, pathLength l ≤ pathLength (l ++ m)
  | [], m => by simpa [pathLength] using pathLength_nonneg m
  | [a], m => by simpa [pathLength] using pathLength_nonneg (a :: m)
  | a :: b :: l, m => by
    have h := pathLength_append_left (b :: l) m
    simp only [List.cons_append, pathLength] at h ⊢
    linarith

lemma pathLength_append_right : ∀ l m : List ℂ, pathLength m ≤ pathLength (l ++ m)
  | [], m => le_rfl
  | [a], m => by
    cases m with
    | nil => simp [pathLength]
    | cons b m =>
      simp only [List.cons_append, List.nil_append, pathLength]
      linarith [dist_nonneg (x := a) (y := b)]
  | a :: b :: l, m => by
    have h := pathLength_append_right (b :: l) m
    simp only [List.cons_append, pathLength] at h ⊢
    linarith [dist_nonneg (x := a) (y := b)]

lemma pathLength_infix {l m : List ℂ} (h : l <:+: m) : pathLength l ≤ pathLength m := by
  obtain ⟨a, b, rfl⟩ := h
  exact (pathLength_append_right a l).trans (pathLength_append_left (a ++ l) b)

lemma pathLength_le_of_disc {R : ℝ} (hR : 0 ≤ R) :
    ∀ l : List ℂ, (∀ v ∈ l, dist v p ≤ R) → pathLength l ≤ l.length * (2 * R)
  | [], _ => by simp [pathLength]
  | [a], _ => by
    simp only [pathLength, List.length_cons, List.length_nil]
    positivity
  | a :: b :: l, h => by
    have ih := pathLength_le_of_disc hR (b :: l) fun v hv => h v (List.mem_cons_of_mem _ hv)
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    have t := dist_triangle_right a b p
    simp only [pathLength, List.length_cons] at ih ⊢
    push_cast at ih ⊢
    linarith

lemma exists_first {Q : ℂ → Prop} : ∀ l : List ℂ, (∃ v ∈ l, Q v) →
    ∃ a v b, l = a ++ v :: b ∧ Q v ∧ ∀ u ∈ a, ¬ Q u
  | [], h => by simp at h
  | x :: l, h => by
    by_cases hx : Q x
    · exact ⟨[], x, l, rfl, hx, by simp⟩
    obtain ⟨v, hv, hQ⟩ := h
    have hvl : v ∈ l := by
      rcases List.mem_cons.1 hv with rfl | h
      · exact (hx hQ).elim
      · exact h
    obtain ⟨a, w, b, e, h1, h2⟩ := exists_first l ⟨v, hvl, hQ⟩
    refine ⟨x :: a, w, b, by rw [e]; rfl, h1, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hx, h2 u hu]

lemma exists_last {Q : ℂ → Prop} (l : List ℂ) (h : ∃ v ∈ l, Q v) :
    ∃ a v b, l = a ++ v :: b ∧ Q v ∧ ∀ u ∈ b, ¬ Q u := by
  obtain ⟨a, v, b, e, h1, h2⟩ := exists_first l.reverse (Q := Q) (by simpa using h)
  refine ⟨b.reverse, v, a.reverse, ?_, h1, fun u hu => h2 u (List.mem_reverse.1 hu)⟩
  have := congrArg List.reverse e
  simpa using this

/-- A walk without repeated points which is no longer. -/
lemma exists_nodup {R : ℂ → ℂ → Prop} : ∀ (l : List ℂ) (x y : ℂ), l.IsChain R →
    l.head? = some x → l.getLast? = some y →
    ∃ m : List ℂ, m.IsChain R ∧ m.head? = some x ∧ m.getLast? = some y ∧ m.Nodup ∧
      (∀ v ∈ m, v ∈ l) ∧ pathLength m ≤ pathLength l
  | [], x, y, _, h, _ => by simp at h
  | [a], x, y, _, h, h' => ⟨[a], List.isChain_singleton a, h, h', List.nodup_singleton a,
      fun _ hv => hv, le_rfl⟩
  | a :: b :: l, x, y, hc, h, h' => by
    have hc' := List.isChain_cons_cons.1 hc
    obtain rfl : a = x := by simpa using h
    obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := exists_nodup (b :: l) b y hc'.2 rfl
      (by simpa [List.getLast?_cons_cons] using h')
    by_cases ha : a ∈ m
    · obtain ⟨c, d, e⟩ := List.mem_iff_append.1 ha
      have suf : a :: d <:+ m := ⟨c, e.symm⟩
      refine ⟨a :: d, m1.suffix suf, rfl, ?_, m4.sublist suf.sublist,
        fun v hv => List.mem_cons_of_mem _ (m5 v (suf.subset hv)), ?_⟩
      · rw [e, List.getLast?_append_cons] at m3
        exact m3
      · refine (pathLength_infix suf.isInfix).trans (m6.trans ?_)
        simp only [pathLength]
        linarith [dist_nonneg (x := a) (y := b)]
    cases m with
    | nil => simp at m2
    | cons b' m =>
      obtain rfl : b' = b := by simpa using m2
      refine ⟨a :: b' :: m, List.isChain_cons_cons.2 ⟨hc'.1, m1⟩, rfl,
        by simpa [List.getLast?_cons_cons] using m3, List.nodup_cons.2 ⟨ha, m4⟩,
        fun v hv => ?_, ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        exacts [List.mem_cons_self, List.mem_cons_of_mem _ (m5 v hv)]
      · simp only [pathLength] at m6 ⊢
        linarith

/-- Two points of a walk are joined by a part of it, in one direction or the other. -/
lemma exists_part {R : ℂ → ℂ → Prop} (hR : ∀ a b, R a b → R b a) {l : List ℂ} (hl : l.IsChain R)
    {w u : ℂ} (hw : w ∈ l) (hu : u ∈ l) :
    ∃ m : List ℂ, m.IsChain R ∧ m.head? = some w ∧ m.getLast? = some u ∧ (∀ v ∈ m, v ∈ l) ∧
      pathLength m ≤ pathLength l := by
  obtain ⟨a, b, e⟩ := List.mem_iff_append.1 hw
  have hsplit : u ∈ a ∨ u ∈ w :: b := by
    rw [e] at hu
    exact List.mem_append.1 hu
  rcases hsplit with h | h
  · obtain ⟨c, d, e'⟩ := List.mem_iff_append.1 h
    have inf : u :: d ++ [w] <:+: l := ⟨c, b, by rw [e, e']; simp⟩
    refine ⟨(u :: d ++ [w]).reverse, ?_, by simp, by rw [List.getLast?_reverse]; rfl,
      fun v hv => inf.subset (List.mem_reverse.1 hv), ?_⟩
    · rw [List.isChain_reverse]
      exact (hl.infix inf).imp fun x y h => hR x y h
    · rw [Rate.pathLength_reverse]
      exact pathLength_infix inf
  · obtain ⟨c, d, e'⟩ := List.mem_iff_append.1 h
    have pre : c ++ [u] <+: w :: b := ⟨d, by rw [e']; simp⟩
    have inf : c ++ [u] <:+: l := pre.isInfix.trans ⟨a, [], by rw [e]; simp⟩
    refine ⟨c ++ [u], hl.infix inf, ?_, by simp, fun v hv => inf.subset hv, pathLength_infix inf⟩
    cases c with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e'
      rw [e'.1]
      rfl
    | cons z c =>
      simp only [List.cons_append, List.cons.injEq] at e'
      rw [e'.1]
      rfl

/-- Two walks, one after the other. -/
lemma glue {R : ℂ → ℂ → Prop} {l₁ l₂ : List ℂ} {s c t : ℂ} (h₁ : l₁.IsChain R)
    (h₂ : l₂.IsChain R) (hs : l₁.head? = some s) (hc₁ : l₁.getLast? = some c)
    (hc₂ : l₂.head? = some c) (ht : l₂.getLast? = some t) :
    ∃ l : List ℂ, l.IsChain R ∧ (∀ v, v ∈ l ↔ v ∈ l₁ ∨ v ∈ l₂) ∧ l.head? = some s ∧
      l.getLast? = some t ∧ pathLength l = pathLength l₁ + pathLength l₂ := by
  induction l₁ generalizing s with
  | nil => simp at hs
  | cons a l₁ ih =>
    obtain rfl : a = s := by simpa using hs
    cases l₁ with
    | nil =>
      obtain rfl : a = c := by simpa using hc₁
      refine ⟨l₂, h₂, fun v => ⟨Or.inr, fun h => h.elim (fun h => ?_) id⟩, hc₂, ht,
        by simp [pathLength]⟩
      rw [List.mem_singleton.1 h]
      exact List.mem_of_head? hc₂
    | cons b l₁ =>
      rw [List.isChain_cons_cons] at h₁
      obtain ⟨l, k1, k2, k3, k4, k5⟩ := ih (s := b) h₁.2 rfl
        (by simpa [List.getLast?_cons_cons] using hc₁)
      cases l with
      | nil => simp at k3
      | cons b' l =>
        obtain rfl : b' = b := by simpa using k3
        refine ⟨a :: b' :: l, List.isChain_cons_cons.2 ⟨h₁.1, k1⟩, fun v => ?_, rfl,
          by simpa [List.getLast?_cons_cons] using k4, ?_⟩
        · rw [List.mem_cons (a := v) (b := a) (l := b' :: l), k2 v,
            List.mem_cons (a := v) (b := a) (l := b' :: l₁), or_assoc]
        · simp only [pathLength] at k5 ⊢
          rw [k5, add_assoc]

/-! ### Edges near a good ring -/

/-- An empty region stays empty when points are taken away. -/
lemma adj_of_subset (hE : IsNetworkRule E) (hVW : V ⊆ W) {x y : ℂ} (h : E W x y) : E V x y := by
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · exact ⟨h.1, h.2.mono_right hVW⟩
  · obtain ⟨hne, o, ρ, hox, hoy, hd⟩ := h
    exact ⟨hne, o, ρ, hox, hoy, hd.mono_right hVW⟩

/-- An edge far from the centres of the added points stays. -/
lemma adj_union (hE : IsNetworkRule E) {x y : ℂ} (h : E V x y)
    (hF : ∀ f ∈ F, ∃ s p, 4 ≤ s ∧ AllGood V s p ∧ dist f p < rad s ∧
      12 / 10 * rad s ≤ dist x p) : E (V ∪ F) x y := by
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · refine ⟨h.1, Set.disjoint_left.2 fun v hv hv' => ?_⟩
    rcases hv' with hv' | hv'
    · exact Set.disjoint_left.1 h.2 hv hv'
    obtain ⟨s, p, hs, hg, hf, hx⟩ := hF v hv'
    have hr : 0 < rad s := by have := small hs; linarith
    obtain ⟨c, c1, c2, hc⟩ := disc_in_region hS h.1 hr hx hv hf
    obtain ⟨w, hw, hwc, -⟩ := fill_disc hs hg c1 c2
    exact Set.disjoint_left.1 h.2 (hc hwc) hw
  · obtain ⟨hne, o, ρ, hox, hoy, hd⟩ := h
    refine ⟨hne, o, ρ, hox, hoy, Set.disjoint_left.2 fun v hv hv' => ?_⟩
    rcases hv' with hv' | hv'
    · exact Set.disjoint_left.1 hd hv hv'
    obtain ⟨s, p, hs, hg, hf, hx⟩ := hF v hv'
    have hr : 0 < rad s := by have := small hs; linarith
    obtain ⟨c, c1, c2, hc⟩ := disc_in_disc hr hx ((dist_comm x o).trans hox) hv hf
    obtain ⟨w, hw, hwc, -⟩ := fill_disc hs hg c1 c2
    exact Set.disjoint_left.1 hd (hc hwc) hw

lemma near_end' (hE : IsNetworkRule E) (hs : 4 ≤ s) (hg : AllGood V s p) (hVW : V ⊆ W)
    {x y u : ℂ} (h : E W x y) (hu : u ∈ segment ℝ x y) (hr : u ∈ ring s p (111 / 100) (38 / 10)) :
    dist u x < 3 * s ∨ dist u y < 3 * s := by
  by_contra hno
  rw [not_or, not_lt, not_lt] at hno
  obtain ⟨c, hc, hdisj⟩ := empty_near hE h hu (by linarith) hno.1 hno.2
  have hsm := small hs
  have t1 := dist_triangle c u p
  have t2 := dist_triangle u c p
  rw [dist_comm u c] at t2
  have hr1 := hr.1
  have hr2 := hr.2
  obtain ⟨v, hv, hvc⟩ := fill (by linarith) hg (w := c) ⟨by linarith, by linarith⟩
  refine Set.disjoint_left.1 hdisj (mem_ball.2 ?_) (hVW hv)
  linarith

/-- The edges which meet a good ring are short, also when points are added. -/
lemma short_edge' (hE : IsNetworkRule E) (hs : 4 ≤ s) (hg : AllGood V s p) (hVW : V ⊆ W)
    {x y z : ℂ} (h : E W x y) (hz : z ∈ segment ℝ x y)
    (hr : z ∈ ring s p (115 / 100) (37 / 10)) : dist x y ≤ 13 * s := by
  by_contra hlong
  rw [not_le] at hlong
  have hsm := small hs
  have hr1 := hr.1
  have hr2 := hr.2
  have key : ∀ a b : ℂ, (a = x ∧ b = y) ∨ (a = y ∧ b = x) → dist z a < 3 * s → False := by
    intro a b hab hza
    have hseg : segment ℝ a b = segment ℝ x y := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, segment_symm ℝ _ _]
    have hd : dist a b = dist x y := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, dist_comm _ _]
    have hd0 : 0 < dist a b := by linarith
    set θ : ℝ := 13 / 2 * s / dist a b with hθ
    have θ0 : 0 ≤ θ := by positivity
    have θ1 : θ ≤ 1 := by
      rw [hθ, div_le_one hd0]
      linarith
    set u := AffineMap.lineMap a b θ with hu
    have hθd : θ * dist a b = 13 / 2 * s := by rw [hθ, div_mul_cancel₀ _ hd0.ne']
    have ua : dist u a = 13 / 2 * s := by
      rw [hu, dist_lineMap_left, Real.norm_of_nonneg θ0, hθd]
    have ub : dist u b = dist a b - 13 / 2 * s := by
      rw [hu, dist_lineMap_right, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, hθd]
    have useg : u ∈ segment ℝ x y := by
      rw [← hseg, segment_eq_image_lineMap]
      exact ⟨θ, ⟨θ0, θ1⟩, rfl⟩
    have t1 := dist_triangle4 u a z p
    rw [dist_comm a z] at t1
    have t2 := dist_triangle4 z a u p
    rw [dist_comm a u] at t2
    have ur : u ∈ ring s p (111 / 100) (38 / 10) := ⟨by linarith, by linarith⟩
    have fa : 3 * s ≤ dist u a := by rw [ua]; linarith
    have fb : 3 * s ≤ dist u b := by rw [ub]; linarith
    have := near_end' hE hs hg hVW h useg ur
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases this with e | e <;> linarith
  rcases near_end' hE hs hg hVW h hz ⟨by linarith, by linarith⟩ with e | e
  · exact key x y (Or.inl ⟨rfl, rfl⟩) e
  · exact key y x (Or.inr ⟨rfl, rfl⟩) e

lemma exists_seg_dist {u v : ℂ} {t : ℝ} (hu : dist u p ≤ t) (hv : t ≤ dist v p) :
    ∃ z ∈ segment ℝ u v, dist z p = t := by
  have hc : Continuous fun θ : ℝ => dist (AffineMap.lineMap u v θ) p :=
    AffineMap.lineMap_continuous.dist continuous_const
  obtain ⟨θ, hθ, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show t ∈ Icc (dist (AffineMap.lineMap u v (0 : ℝ)) p)
        (dist (AffineMap.lineMap u v (1 : ℝ)) p) by simpa using ⟨hu, hv⟩)
  refine ⟨AffineMap.lineMap u v θ, ?_, e⟩
  rw [segment_eq_image_lineMap]
  exact ⟨θ, hθ, rfl⟩

/-- No edge leads from the disc of radius `13 / 10` far outwards. -/
lemma no_jump (hE : IsNetworkRule E) (hs : 4 ≤ s) (hg : AllGood V s p) (hVW : V ⊆ W)
    {u v : ℂ} (h : E W u v) (hu : dist u p ≤ 13 / 10 * rad s) (hv : 13 / 10 * rad s ≤ dist v p)
    (hlong : 1 / 10 * rad s ≤ dist u v) : False := by
  have hsm := small hs
  obtain ⟨z, hz, e⟩ := exists_seg_dist hu hv
  have hr : 0 ≤ rad s := by linarith
  have := short_edge' hE hs hg hVW h hz ⟨by rw [e]; linarith, by rw [e]; linarith⟩
  linarith

/-! ### Inside and outside of a fence -/

/-- A walk of the network from inside a fence to outside passes through a point of it. -/
lemma meets (hE : IsNetworkRule E) (hV : GeneralPosition V) {γ : List ℂ}
    (hγ : IsFence V s p γ) {l : List ℂ} {x y : ℂ} (hl : l.IsChain (E V))
    (hlV : ∀ v ∈ l, v ∈ V) (hx : l.head? = some x) (hy : l.getLast? = some y)
    (hxp : dist x p ≤ 145 / 100 * rad s) (hyp : 155 / 100 * rad s ≤ dist y p) :
    ∃ v ∈ l, v ∈ γ := by
  obtain ⟨v0, h1, h2⟩ := hγ.closed
  have γchain : γ.IsChain (E V) := hγ.chain.imp fun _ _ h => hE.of_rngAdj h.1
  have h0 := hγ.annulus v0 (List.mem_of_mem_head? h1)
  refine route_meets hE hV h1 h2 γchain hγ.mem l x y hl hlV hx hy
    (hγ.avoids x (Or.inl hxp)) (hγ.avoids y (Or.inr hyp)) ?_ ?_ ?_
  · rintro rfl
    linarith [h0.1]
  · rintro rfl
    linarith [h0.2]
  · rw [hγ.inside x hxp, hγ.outside y hyp]
    positivity

/-- An added point lies inside the disc, or in its own good ring far away. -/
def Placed (V : Set ℂ) (s : ℝ) (p f : ℂ) : Prop :=
  dist f p ≤ rad s / 2 ∨ ∃ s' p', 4 ≤ s' ∧ AllGood V s' p' ∧ dist f p' ≤ rad s' / 2 ∧
    ∀ v, dist v p ≤ 155 / 100 * rad s → 14 / 10 * rad s' ≤ dist v p'

/-- Up to the first point of the fence a walk stays inside, also when points are added. -/
lemma stays (hE : IsNetworkRule E) (hs : 4 ≤ s) (hg : AllGood V s p) (hV : GeneralPosition V)
    {γ : List ℂ} (hγ : IsFence V s p γ) (hF : ∀ f ∈ F, Placed V s p f) :
    ∀ (l : List ℂ) (v : ℂ), (v ∈ F ∧ dist v p ≤ rad s / 2) ∨
      (v ∈ V ∧ dist v p ≤ 155 / 100 * rad s ∧ ∃ (z : ℂ) (m : List ℂ), m.IsChain (E V) ∧
        (∀ u ∈ m, u ∈ V ∧ u ∉ γ) ∧ m.head? = some z ∧ m.getLast? = some v ∧
        dist z p ≤ 145 / 100 * rad s) →
      (v :: l).IsChain (E (V ∪ F)) → (∀ u ∈ (v :: l).dropLast, u ∉ γ) →
      (∀ u ∈ l, u ∈ V ∪ F) → ∀ u ∈ v :: l, dist u p ≤ 155 / 100 * rad s := by
  have hsm := small hs
  have hr : 0 < rad s := by linarith
  have vp : ∀ v : ℂ, ((v ∈ F ∧ dist v p ≤ rad s / 2) ∨
      (v ∈ V ∧ dist v p ≤ 155 / 100 * rad s ∧ ∃ (z : ℂ) (m : List ℂ), m.IsChain (E V) ∧
        (∀ u ∈ m, u ∈ V ∧ u ∉ γ) ∧ m.head? = some z ∧ m.getLast? = some v ∧
        dist z p ≤ 145 / 100 * rad s)) → dist v p ≤ 155 / 100 * rad s := by
    rintro v (⟨-, h⟩ | ⟨-, h, -⟩)
    · linarith
    · exact h
  intro l
  induction l with
  | nil =>
    intro v hv _ _ _ u hu
    rw [List.mem_singleton.1 hu]
    exact vp v hv
  | cons w l ih =>
    intro v hv hc hγl hmem
    have hvw := (List.isChain_cons_cons.1 hc).1
    have hvp := vp v hv
    have step : dist w p ≤ 155 / 100 * rad s ∧ (w ∉ γ →
        (w ∈ F ∧ dist w p ≤ rad s / 2) ∨ (w ∈ V ∧ dist w p ≤ 155 / 100 * rad s ∧
          ∃ (z : ℂ) (m : List ℂ), m.IsChain (E V) ∧ (∀ u ∈ m, u ∈ V ∧ u ∉ γ) ∧
            m.head? = some z ∧ m.getLast? = some w ∧ dist z p ≤ 145 / 100 * rad s)) := by
      by_cases hwF : w ∈ F
      · rcases hF w hwF with h | ⟨s', p', hs', hg', hf, hfar⟩
        · exact ⟨by linarith, fun _ => Or.inl ⟨hwF, h⟩⟩
        have hsm' := small hs'
        have hvf := hfar v hvp
        have t := dist_triangle v w p'
        exact (no_jump hE hs' hg' subset_union_left (Rate.adj_symm hE hvw)
          (by linarith) (by linarith) (by rw [dist_comm]; linarith)).elim
      have hwV : w ∈ V := (hmem w List.mem_cons_self).resolve_right hwF
      rcases hv with ⟨-, hvi⟩ | ⟨hvV, -, z, m, m1, m2, m3, m4, m5⟩
      · have hwp : dist w p ≤ 145 / 100 * rad s := by
          by_contra h
          have t := dist_triangle w v p
          rw [dist_comm w v] at t
          exact no_jump hE hs hg subset_union_left hvw (by linarith) (by linarith) (by linarith)
        refine ⟨by linarith, fun hwγ => Or.inr ⟨hwV, by linarith, w, [w],
          List.isChain_singleton w, fun u hu => ?_, rfl, rfl, hwp⟩⟩
        rw [List.mem_singleton.1 hu]
        exact ⟨hwV, hwγ⟩
      have hvw' : E V v w := adj_of_subset hE subset_union_left hvw
      have m1' : (m ++ [w]).IsChain (E V) := by
        refine m1.append (List.isChain_singleton w) fun a ha b hb => ?_
        rw [m4] at ha
        obtain rfl : v = a := by simpa using ha
        obtain rfl : w = b := by simpa using hb
        exact hvw'
      have hwp : dist w p ≤ 155 / 100 * rad s := by
        by_contra h
        have hwγ : w ∉ γ := fun hw => h (hγ.annulus w hw).2.le
        obtain ⟨u, hu, huγ⟩ := meets hE hV hγ m1'
          (fun u hu => (List.mem_append.1 hu).elim (fun h => (m2 u h).1)
            fun h => List.mem_singleton.1 h ▸ hwV)
          (x := z) (y := w) (by rw [List.head?_append, m3]; rfl) (by simp) m5
          (le_of_lt (not_le.1 h))
        rcases List.mem_append.1 hu with h | h
        exacts [(m2 u h).2 huγ, hwγ (List.mem_singleton.1 h ▸ huγ)]
      refine ⟨hwp, fun hwγ => Or.inr ⟨hwV, hwp, z, m ++ [w], m1', fun u hu => ?_,
        by rw [List.head?_append, m3]; rfl, by simp, m5⟩⟩
      rcases List.mem_append.1 hu with h | h
      · exact m2 u h
      · rw [List.mem_singleton.1 h]
        exact ⟨hwV, hwγ⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hvp
    by_cases hwγ : w ∈ γ
    · cases l with
      | nil =>
        rw [List.mem_singleton.1 hu]
        exact step.1
      | cons y l => exact absurd hwγ (hγl w (by simp [List.dropLast]))
    refine ih w (step.2 hwγ) (List.isChain_cons_cons.1 hc).2 (fun u hu => hγl u ?_)
      (fun u hu => hmem u (List.mem_cons_of_mem _ hu)) u hu
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    exact List.mem_cons_of_mem _ hu

/-- **The way to the fence** from a point well inside, with a bound on its length. -/
lemma to_fence (hE : IsNetworkRule E) (hs : 4 ≤ s) (hg : AllGood V s p) (hV : GeneralPosition V)
    {γ : List ℂ} (hγ : IsFence V s p γ) (hF : ∀ f ∈ F, Placed V s p f) (hFf : F.Finite)
    (hF2 : F.ncard ≤ 2) (hVf : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (hin : (V ∩ ball p (rad s)).ncard ≤ ⌊rad s ^ 3⌋₊)
    (hann : (V ∩ (ball p (4 * rad s) \ ball p (rad s))).ncard ≤ ⌊rad s ^ 3⌋₊)
    {x : ℂ} (hx : x ∈ V ∪ F) (hxp : dist x p ≤ rad s / 2)
    {l : List ℂ} (hl : l.IsChain (E (V ∪ F))) (hlm : ∀ v ∈ l, v ∈ V ∪ F)
    (hlx : l.head? = some x) {w0 : ℂ} (hlw : l.getLast? = some w0) (hw0 : w0 ∈ γ) :
    ∃ (m : List ℂ) (w : ℂ), w ∈ γ ∧ m.IsChain (E (V ∪ F)) ∧ (∀ v ∈ m, v ∈ V ∪ F) ∧
      m.head? = some x ∧ m.getLast? = some w ∧ pathLength m ≤ 13 * rad s ^ 4 := by
  have hsm := small hs
  have hr : 0 < rad s := by linarith
  have hr1 : 10 ≤ rad s := by linarith
  obtain ⟨n, n1, n2, n3, n4, n5, -⟩ := exists_nodup l x w0 hl hlx hlw
  obtain ⟨a, w, b, e, hwγ, ha⟩ := exists_first (Q := fun v => v ∈ γ) n
    ⟨w0, List.mem_of_getLast? n3, hw0⟩
  set m := a ++ [w] with hm
  have pre : m <+: n := ⟨b, by rw [e, hm]; simp⟩
  have mc : m.IsChain (E (V ∪ F)) := n1.prefix pre
  have mh : m.head? = some x := by
    rw [e] at n2
    cases a with
    | nil => exact n2
    | cons z a => exact n2
  have mm : ∀ v ∈ m, v ∈ V ∪ F := fun v hv => hlm v (n5 v (pre.subset hv))
  have mp : ∀ v ∈ m, dist v p ≤ 155 / 100 * rad s := by
    cases hmm : m with
    | nil => simp
    | cons z t =>
      obtain rfl : z = x := by simpa [hmm] using mh
      refine stays hE hs hg hV hγ hF t z ?_ (hmm ▸ mc) (fun u hu => ?_)
        (fun u hu => mm u (by rw [hmm]; exact List.mem_cons_of_mem _ hu))
      · by_cases hzF : z ∈ F
        · exact Or.inl ⟨hzF, hxp⟩
        have hzV : z ∈ V := hx.resolve_right hzF
        refine Or.inr ⟨hzV, by linarith, z, [z], List.isChain_singleton z, fun u hu => ?_, rfl,
          rfl, by linarith⟩
        rw [List.mem_singleton.1 hu]
        exact ⟨hzV, fun h => by linarith [(hγ.annulus z h).1]⟩
      · rw [← hmm, hm, List.dropLast_concat] at hu
        exact ha u hu
  refine ⟨m, w, hwγ, mc, mm, mh, by simp [hm], ?_⟩
  have hb : Bornology.IsBounded (ball p (4 * rad s)) := isBounded_ball
  have fin : ∀ A : Set ℂ, Bornology.IsBounded A → (V ∩ A).Finite := by
    intro A hA
    obtain ⟨R, hR⟩ := hA.subset_closedBall 0
    exact (hVf R).subset (inter_subset_inter_right _ hR)
  set T : Set ℂ := (V ∩ ball p (rad s)) ∪ (V ∩ (ball p (4 * rad s) \ ball p (rad s))) ∪ F with hT
  have hTf : T.Finite :=
    ((fin _ isBounded_ball).union (fin _ (hb.subset sdiff_subset))).union hFf
  have sub : ∀ v ∈ m, v ∈ T := by
    intro v hv
    rcases mm v hv with h | h
    swap
    · exact Or.inr h
    refine Or.inl ?_
    by_cases hin' : v ∈ ball p (rad s)
    · exact Or.inl ⟨h, hin'⟩
    refine Or.inr ⟨h, mem_ball.2 ?_, hin'⟩
    linarith [mp v hv]
  have mnd : m.Nodup := n4.sublist pre.sublist
  have len : m.length ≤ T.ncard := by
    rw [← List.toFinset_card_of_nodup mnd, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun v hv => sub v (List.mem_toFinset.1 (Finset.mem_coe.1 hv))) hTf
  have card : T.ncard ≤ ⌊rad s ^ 3⌋₊ + ⌊rad s ^ 3⌋₊ + 2 := by
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ hF2)
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hin hann)
  have len' : (m.length : ℝ) ≤ 2 * rad s ^ 3 + 2 := by
    have h1 : (m.length : ℝ) ≤ (⌊rad s ^ 3⌋₊ + ⌊rad s ^ 3⌋₊ + 2 : ℕ) := by
      exact_mod_cast len.trans card
    have h2 := Nat.floor_le (pow_nonneg hr.le 3)
    push_cast at h1
    linarith
  have h3 : (2 : ℝ) ≤ rad s ^ 3 := by
    have : (10 : ℝ) ^ 3 ≤ rad s ^ 3 := pow_le_pow_left₀ (by norm_num) hr1 3
    linarith [show (2 : ℝ) ≤ 10 ^ 3 by norm_num]
  calc pathLength m ≤ m.length * (2 * (155 / 100 * rad s)) :=
        pathLength_le_of_disc (by positivity) m mp
    _ ≤ (3 * rad s ^ 3) * (2 * (155 / 100 * rad s)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 13 * rad s ^ 4 := by
        have e : (3 * rad s ^ 3) * (2 * (155 / 100 * rad s)) = 93 / 10 * rad s ^ 4 := by ring
        have := pow_nonneg hr.le 4
        linarith

lemma fence_length (hs : 4 ≤ s) : 8000 * s ^ 40 ≤ rad s ^ 4 := by
  have e : rad s ^ 4 = 400 ^ 4 * s ^ 40 := by
    unfold rad
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The way along a fence, also when points are added. -/
lemma along (hE : IsNetworkRule E) (hs : 4 ≤ s) (hg : AllGood V s p) {γ : List ℂ}
    (hγ : IsFence V s p γ) (hF : ∀ f ∈ F, Placed V s p f) {w u : ℂ} (hw : w ∈ γ) (hu : u ∈ γ) :
    ∃ m : List ℂ, m.IsChain (E (V ∪ F)) ∧ m.head? = some w ∧ m.getLast? = some u ∧
      (∀ v ∈ m, v ∈ V) ∧ pathLength m ≤ rad s ^ 4 := by
  have hsm := small hs
  have hr : 0 < rad s := by linarith
  have far : ∀ a ∈ γ, ∀ b : ℂ, E V a b → E (V ∪ F) a b := by
    intro a ha b h
    have h1 := hγ.annulus a ha
    refine adj_union hE h fun f hf => ?_
    rcases hF f hf with h' | ⟨s', p', hs', hg', hf', hfar⟩
    · exact ⟨s, p, hs, hg, by linarith, by linarith [h1.1]⟩
    have hsm' := small hs'
    have := hfar a h1.2.le
    exact ⟨s', p', hs', hg', by linarith, by linarith⟩
  have chain : γ.IsChain fun a b => E (V ∪ F) a b := by
    refine List.IsChain.imp_of_mem_imp (R := fun a b => rngAdj V a b ∧ dist a b < 4 * s)
      (fun a b ha _ h => far a ha b (hE.of_rngAdj h.1)) hγ.chain
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := exists_part (fun a b h => Rate.adj_symm hE h) chain hw hu
  exact ⟨m, m1, m2, m3, fun v hv => hγ.mem v (m4 v hv),
    m5.trans (hγ.length.trans (fence_length hs))⟩

/-- The middle part of a walk from inside one fence to inside another. -/
lemma middle (hE : IsNetworkRule E) {s1 : ℝ} {p1 : ℂ} (hV : GeneralPosition V)
    {γ0 γ1 : List ℂ} (h0 : IsFence V s p γ0) (h1 : IsFence V s1 p1 γ1)
    (far0 : ∀ v, dist v p ≤ 155 / 100 * rad s → 155 / 100 * rad s1 ≤ dist v p1)
    (far1 : ∀ v, dist v p1 ≤ 145 / 100 * rad s1 → 155 / 100 * rad s ≤ dist v p)
    {g : List ℂ} {a b : ℂ} (hg : g.IsChain (E V)) (hgV : ∀ v ∈ g, v ∈ V)
    (ha : g.head? = some a) (hb : g.getLast? = some b)
    (hap : dist a p ≤ 145 / 100 * rad s) (hbp : dist b p1 ≤ 145 / 100 * rad s1) :
    ∃ (md : List ℂ) (u v : ℂ), u ∈ γ0 ∧ v ∈ γ1 ∧ md.IsChain (E V) ∧ (∀ z ∈ md, z ∈ V) ∧
      md.head? = some u ∧ md.getLast? = some v ∧ md <:+: g ∧ pathLength md ≤ pathLength g ∧
      ∀ z ∈ md, 145 / 100 * rad s ≤ dist z p ∧ 145 / 100 * rad s1 ≤ dist z p1 := by
  have hbout := far1 b hbp
  obtain ⟨c, u, d, e, huγ, hd⟩ := exists_last (Q := fun v => v ∈ γ0) g
    (meets hE hV h0 hg hgV ha hb hap hbout)
  have suf : u :: d <:+ g := ⟨c, e.symm⟩
  have sc : (u :: d).IsChain (E V) := hg.suffix suf
  have sl : (u :: d).getLast? = some b := by
    rw [e, List.getLast?_append_cons] at hb
    exact hb
  have uann := h0.annulus u huγ
  have uout : 155 / 100 * rad s1 ≤ dist u p1 := far0 u uann.2.le
  have rev : (u :: d).reverse.IsChain (E V) := by
    rw [List.isChain_reverse]
    exact sc.imp fun _ _ h => Rate.adj_symm hE h
  have hm1 : ∃ v ∈ u :: d, v ∈ γ1 := by
    obtain ⟨v, hv, hvγ⟩ := meets hE hV h1 rev
      (fun v hv => hgV v (suf.subset (List.mem_reverse.1 hv))) (x := b) (y := u)
      (by rw [List.head?_reverse]; exact sl) (by simp) hbp uout
    exact ⟨v, List.mem_reverse.1 hv, hvγ⟩
  obtain ⟨c', v, d', e', hvγ, hc'⟩ := exists_first (Q := fun v => v ∈ γ1) (u :: d) hm1
  set md := c' ++ [v] with hmd
  have pre : md <+: u :: d := ⟨d', by rw [e', hmd]; simp⟩
  have inf : md <:+: g := pre.isInfix.trans suf.isInfix
  have mh : md.head? = some u := by
    cases c' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e'
      rw [hmd, e'.1]
      rfl
    | cons z c' =>
      simp only [List.cons_append, List.cons.injEq] at e'
      rw [hmd, e'.1]
      rfl
  have mV : ∀ z ∈ md, z ∈ V := fun z hz => hgV z (inf.subset hz)
  refine ⟨md, u, v, huγ, hvγ, hg.infix inf, mV, mh, by simp [hmd], inf, pathLength_infix inf,
    fun z hz => ⟨?_, ?_⟩⟩
  · by_contra hzp
    rw [not_le] at hzp
    rcases List.mem_cons.1 (pre.subset hz) with rfl | hzd
    · linarith [uann.1]
    obtain ⟨d1, d2, ed⟩ := List.mem_iff_append.1 hzd
    have suf' : z :: d2 <:+ u :: d := ⟨u :: d1, by rw [ed]; rfl⟩
    have zl : (z :: d2).getLast? = some b := by
      have : u :: d = (u :: d1) ++ z :: d2 := by rw [ed]; rfl
      rw [this, List.getLast?_append_cons] at sl
      exact sl
    obtain ⟨t, ht, htγ⟩ := meets hE hV h0 (sc.suffix suf')
      (fun t ht => hgV t (suf.subset (suf'.subset ht))) (x := z) (y := b) rfl zl hzp.le hbout
    refine hd t ?_ htγ
    rw [ed]
    exact List.mem_append_right _ ht
  · by_contra hzp
    rw [not_le] at hzp
    rcases List.mem_append.1 hz with hzc | hzv
    swap
    · rw [List.mem_singleton.1 hzv] at hzp
      linarith [(h1.annulus v hvγ).1]
    obtain ⟨d1, d2, ed⟩ := List.mem_iff_append.1 hzc
    have pre' : d1 ++ [z] <+: md := ⟨d2 ++ [v], by rw [hmd, ed]; simp⟩
    have zh : (d1 ++ [z]).head? = some u := by
      rw [hmd, ed] at mh
      cases d1 with
      | nil => exact mh
      | cons t d1 => exact mh
    have rev' : (d1 ++ [z]).reverse.IsChain (E V) := by
      rw [List.isChain_reverse]
      exact (hg.infix (pre'.isInfix.trans inf)).imp fun _ _ h => Rate.adj_symm hE h
    obtain ⟨t, ht, htγ⟩ := meets hE hV h1 rev'
      (fun t ht => mV t (pre'.subset (List.mem_reverse.1 ht))) (x := z) (y := u)
      (by rw [List.head?_reverse]; simp) (by rw [List.getLast?_reverse]; exact zh) hzp.le uout
    rcases List.mem_append.1 (List.mem_reverse.1 ht) with h | h
    · exact hc' t (by rw [ed]; exact List.mem_append_left _ h) htγ
    · refine hc' t ?_ htγ
      rw [List.mem_singleton.1 h]
      exact hzc

/-- Five walks, the last one backwards, make one. -/
lemma splice (hE : IsNetworkRule E) {a0 f0 md f1 a1 : List ℂ} {x0 w0 u v w1 x1 : ℂ}
    (c0 : a0.IsChain (E V)) (c1 : f0.IsChain (E V)) (c2 : md.IsChain (E V))
    (c3 : f1.IsChain (E V)) (c4 : a1.IsChain (E V))
    (m0 : ∀ z ∈ a0, z ∈ V) (m1 : ∀ z ∈ f0, z ∈ V) (m2 : ∀ z ∈ md, z ∈ V)
    (m3 : ∀ z ∈ f1, z ∈ V) (m4 : ∀ z ∈ a1, z ∈ V)
    (h0 : a0.head? = some x0) (l0 : a0.getLast? = some w0)
    (h1 : f0.head? = some w0) (l1 : f0.getLast? = some u)
    (h2 : md.head? = some u) (l2 : md.getLast? = some v)
    (h3 : f1.head? = some v) (l3 : f1.getLast? = some w1)
    (h4 : a1.head? = some x1) (l4 : a1.getLast? = some w1) :
    ∃ l : List ℂ, Connects E V {x0} {x1} l ∧ pathLength l
      = pathLength a0 + pathLength f0 + pathLength md + pathLength f1 + pathLength a1
      ∧ (∀ z ∈ l, z ∈ a0 ∨ z ∈ f0 ∨ z ∈ md ∨ z ∈ f1 ∨ z ∈ a1) ∧ ∀ z ∈ md, z ∈ l := by
  have c4' : a1.reverse.IsChain (E V) := by
    rw [List.isChain_reverse]
    exact c4.imp fun _ _ h => Rate.adj_symm hE h
  obtain ⟨b1, b1c, b1m, b1h, b1l, b1p⟩ := glue c0 c1 h0 l0 h1 l1
  obtain ⟨b2, b2c, b2m, b2h, b2l, b2p⟩ := glue b1c c2 b1h b1l h2 l2
  obtain ⟨b3, b3c, b3m, b3h, b3l, b3p⟩ := glue b2c c3 b2h b2l h3 l3
  obtain ⟨b4, b4c, b4m, b4h, b4l, b4p⟩ := glue b3c c4' b3h b3l
    (by rw [List.head?_reverse]; exact l4) (by rw [List.getLast?_reverse]; exact h4)
  have src : ∀ z ∈ b4, z ∈ a0 ∨ z ∈ f0 ∨ z ∈ md ∨ z ∈ f1 ∨ z ∈ a1 := by
    intro z hz
    rcases (b4m z).1 hz with h | h
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_reverse.1 h))))
    rcases (b3m z).1 h with h | h
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    rcases (b2m z).1 h with h | h
    swap
    · exact Or.inr (Or.inr (Or.inl h))
    rcases (b1m z).1 h with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  refine ⟨b4, ⟨fun z hz => ?_, b4c, ⟨x0, rfl, b4h⟩, ⟨x1, rfl, b4l⟩⟩, ?_, src,
    fun z hz => (b4m z).2 (Or.inl ((b3m z).2 (Or.inl ((b2m z).2 (Or.inr hz)))))⟩
  · rcases src z hz with h | h | h | h | h
    exacts [m0 z h, m1 z h, m2 z h, m3 z h, m4 z h]
  · rw [b4p, b3p, b2p, b1p, Rate.pathLength_reverse]

lemma routeDist_le {V S T : Set ℂ} {l : List ℂ} (h : Connects E V S T l) :
    routeDist E V S T ≤ pathLength l :=
  csInf_le ⟨0, by rintro _ ⟨m, -, rfl⟩; exact pathLength_nonneg m⟩ (mem_image_of_mem _ h)

lemma routeDist_nonneg' (V S T : Set ℂ) : 0 ≤ routeDist E V S T :=
  Real.sInf_nonneg (by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l)

/-! ### Regular places -/

/-- The centre of the cell of the point `r` of the real axis. -/
noncomputable def cellOf (r : ℝ) : ℤ × ℤ := (⌊r⌋, 0)

lemma dist_cellOf (r : ℝ) : dist ((r : ℝ) : ℂ) (xc (cellOf r)) ≤ 1 := by
  have f1 := Int.floor_le r
  have f2 := Int.lt_floor_add_one r
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (((r : ℝ) : ℂ) - xc (cellOf r)).re = r - ⌊r⌋ - 1 / 2 := by
    change r - (((⌊r⌋ : ℤ) : ℝ) + 1 / 2) = _
    ring
  have e2 : (((r : ℝ) : ℂ) - xc (cellOf r)).im = -(1 / 2) := by
    simp [xc, cellOf]
  rw [e1, e2]
  have : |r - ⌊r⌋ - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  linarith

/-- In a regular cell the points nearest to a point of the cell are near it. -/
lemma nearest_close {q : ℤ × ℤ} {j : ℕ} (hq : In V j q) {y : ℂ} (hy : dist y (xc q) ≤ 1)
    (hVf : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) :
    (∃ n, n ∈ nearest V y) ∧ ∀ n ∈ nearest V y, dist n (xc q) ≤ sa j / 4 := by
  obtain ⟨⟨t, t10, ta, hocc⟩, -⟩ := hq
  have ht : (10 : ℝ) ≤ t := by exact_mod_cast t10
  have ht0 : (0 : ℝ) < t := by linarith
  obtain ⟨v, hv, hidx⟩ := hocc (xc q) (mem_ball_self (by positivity))
  have hvd : dist v (xc q) ≤ 2 * t := by
    have e0 : Linear.idx (t : ℝ) (xc q - xc q) = (0, 0) := by simp [Linear.idx]
    rw [e0, Linear.idx, Prod.mk.injEq, Int.floor_eq_zero_iff, Int.floor_eq_zero_iff] at hidx
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hidx
    rw [le_div_iff₀ ht0, zero_mul] at a1 b1
    rw [div_lt_iff₀ ht0, one_mul] at a2 b2
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg a1, abs_of_nonneg b1]
    linarith
  have fin : (V ∩ closedBall y (dist y v)).Finite := by
    refine (hVf (‖y‖ + dist y v)).subset
      (inter_subset_inter_right _ (closedBall_subset_closedBall' ?_))
    rw [dist_zero_right]
    linarith
  obtain ⟨n, hn, hmin⟩ := Set.exists_min_image _ (fun u => dist y u) fin
    ⟨v, hv, mem_closedBall'.2 le_rfl⟩
  have near : n ∈ nearest V y := by
    refine ⟨hn.1, fun u hu => ?_⟩
    rcases le_or_gt (dist y u) (dist y v) with h | h
    · exact hmin u ⟨hu, mem_closedBall'.2 h⟩
    · exact (mem_closedBall'.1 hn.2).trans h.le
  refine ⟨⟨n, near⟩, fun m hm => ?_⟩
  have h1 := hm.2 v hv
  have t1 := dist_triangle m y (xc q)
  rw [dist_comm m y] at t1
  have t2 := dist_triangle y (xc q) v
  rw [dist_comm (xc q) v] at t2
  linarith

/-! ### The change of the length -/

/-- **The change made by the two points**, for one configuration which is regular at all scales
from `J` on around both places. -/
lemma change_le (hE : IsNetworkRule E) (hVf : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (hV : GeneralPosition V)
    (hex : ∀ F : Set ℂ, F.Finite → ∀ S T : Set ℂ, S.Finite → S ⊆ V ∪ F → T ⊆ V ∪ F →
      S.Nonempty → T.Nonempty →
      ∃ l, Connects E (V ∪ F) S T l ∧ pathLength l = routeDist E (V ∪ F) S T)
    {r : ℝ} (hr : 0 ≤ r) {J : ℕ} (hJ : ∀ i, J ≤ i → Reg V i (cellOf 0) ∧ Reg V i (cellOf r)) :
    |routeDist E (V ∪ {0, (r : ℂ)}) {0} {(r : ℂ)}
        - routeDist E V (nearest V 0) (nearest V (r : ℂ))| ≤ 30 * sa (J + 6) ^ 4 := by
  set p0 : ℂ := xc (cellOf 0) with hp0
  set p1 : ℂ := xc (cellOf r) with hp1
  set F : Set ℂ := {0, (r : ℂ)} with hF
  have hFf : F.Finite := (Set.finite_singleton _).insert _
  have hF2 : F.ncard ≤ 2 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    rw [Set.ncard_singleton]
  have d0 : dist (0 : ℂ) p0 ≤ 1 := by simpa using dist_cellOf 0
  have d1 : dist (r : ℂ) p1 ≤ 1 := dist_cellOf r
  obtain ⟨⟨n0, hn0⟩, near0⟩ := nearest_close (hJ J le_rfl).1.1 d0 hVf
  obtain ⟨⟨n1, hn1⟩, near1⟩ := nearest_close (hJ J le_rfl).2.1 d1 hVf
  have hb0 := near0 n0 hn0
  have hb1 := near1 n1 hn1
  have nfin : ∀ y : ℂ, (nearest V y).Nonempty → (nearest V y).Finite := by
    rintro y ⟨n, hn⟩
    refine (hVf (‖y‖ + dist y n)).subset fun u hu => ⟨hu.1, mem_closedBall_zero_iff.2 ?_⟩
    have h1 := hu.2 n hn.1
    have := norm_le_norm_add_norm_sub' u y
    rw [← dist_eq_norm, dist_comm] at this
    linarith
  have ex0 : ∃ l, Connects E V (nearest V 0) (nearest V (r : ℂ)) l ∧
      pathLength l = routeDist E V (nearest V 0) (nearest V (r : ℂ)) := by
    have := hex ∅ Set.finite_empty (nearest V 0) (nearest V (r : ℂ)) (nfin 0 ⟨n0, hn0⟩)
      (fun x hx => Or.inl hx.1) (fun x hx => Or.inl hx.1) ⟨n0, hn0⟩ ⟨n1, hn1⟩
    rwa [union_empty] at this
  have ex1 : ∃ l, Connects E (V ∪ F) {0} {(r : ℂ)} l ∧
      pathLength l = routeDist E (V ∪ F) {0} {(r : ℂ)} :=
    hex F hFf {0} {(r : ℂ)} (Set.finite_singleton _) (by simp [hF]) (by simp [hF])
      (Set.singleton_nonempty _) (Set.singleton_nonempty _)
  have sa0 : ∀ i, 400 * 4 ^ 10 ≤ sa i := by
    intro i
    rw [sa_eq]
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    linarith
  have sa6 : sa (J + 6) = 64 * sa J := by
    rw [sa_eq, sa_eq, pow_add]
    ring
  have hsaJ := sa0 J
  have D0 := routeDist_nonneg' (E := E) V (nearest V 0) (nearest V (r : ℂ))
  have D1 := routeDist_nonneg' (E := E) (V ∪ F) {0} {(r : ℂ)}
  -- a route to some point of a fence, inside the fence
  have reach : ∀ (i : ℕ) (p : ℂ) (γ : List ℂ), Irregular.Ring V i p → IsFence V (sc i) p γ →
      (V ∩ ball p (sa i)).ncard ≤ ⌊sa i ^ 3⌋₊ → ∀ G : Set ℂ, G ⊆ F →
      (∀ f ∈ G, Placed V (sc i) p f) → ∀ x ∈ V ∪ G, dist x p ≤ sa i / 2 →
      ∃ (m : List ℂ) (w : ℂ), w ∈ γ ∧ m.IsChain (E (V ∪ G)) ∧ (∀ v ∈ m, v ∈ V ∪ G) ∧
        m.head? = some x ∧ m.getLast? = some w ∧ pathLength m ≤ 13 * sa i ^ 4 := by
    intro i p γ hR hγ hcnt G hG hGp x hx hxp
    obtain ⟨w0, hw0, -⟩ := hγ.closed
    have hw0γ := List.mem_of_mem_head? hw0
    have hGf : G.Finite := hFf.subset hG
    obtain ⟨l, hl, -⟩ := hex G hGf {x} {w0} (Set.finite_singleton _) (by simpa using hx)
      (by simpa using Or.inl (hγ.mem w0 hw0γ)) (Set.singleton_nonempty _)
      (Set.singleton_nonempty _)
    obtain ⟨x', hx', hh⟩ := hl.head
    obtain ⟨y', hy', hlast⟩ := hl.last
    rw [mem_singleton_iff] at hx' hy'
    subst x' y'
    exact to_fence hE (four_le_sc i) hR.1 hV hγ hGp hGf
      ((Set.ncard_le_ncard hG hFf).trans hF2) hVf hcnt hR.2 hx hxp hl.chain hl.mem hh hlast hw0γ
  by_cases hnear : r < 8 * sa J
  · -- one fence around both points
    set K := J + 6 with hK
    have hRK := (hJ K (by omega)).1
    have hR : Irregular.Ring V K p0 := hRK.2 K le_rfl
    have hg := hR.1
    obtain ⟨γ, hγ⟩ := exists_fence hVf (four_le_sc K) hg
    have hrK : rad (sc K) = 64 * sa J := sa6
    have d01 : dist p0 p1 ≤ r + 2 := by
      have t := dist_triangle4 p0 0 (r : ℂ) p1
      rw [dist_comm p0 0] at t
      have : dist (0 : ℂ) (r : ℂ) = r := by
        rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr]
      linarith
    have m0 : sa J / 4 ≤ sa K / 2 ∧ 1 ≤ sa K / 2 := by
      have : sa K = 64 * sa J := sa6
      constructor <;> linarith
    have x0 : dist (0 : ℂ) p0 ≤ sa K / 2 := d0.trans m0.2
    have xr : dist (r : ℂ) p0 ≤ sa K / 2 := by
      have t := dist_triangle (r : ℂ) p1 p0
      rw [dist_comm p1] at t
      have : sa K = 64 * sa J := sa6
      linarith
    have y0 : dist n0 p0 ≤ sa K / 2 := hb0.trans m0.1
    have y1 : dist n1 p0 ≤ sa K / 2 := by
      have t := dist_triangle n1 p1 p0
      rw [dist_comm p1] at t
      have : sa K = 64 * sa J := sa6
      linarith
    have placed : ∀ G : Set ℂ, G ⊆ F → ∀ f ∈ G, Placed V (sc K) p0 f := by
      intro G hG f hf
      rcases hG hf with rfl | rfl
      exacts [Or.inl x0, Or.inl xr]
    have one : ∀ G : Set ℂ, G ⊆ F → ∀ x y : ℂ, x ∈ V ∪ G → y ∈ V ∪ G → dist x p0 ≤ sa K / 2 →
        dist y p0 ≤ sa K / 2 → ∃ l : List ℂ, Connects E (V ∪ G) {x} {y} l ∧
          pathLength l ≤ 30 * sa K ^ 4 := by
      intro G hG x y hx hy hxp hyp
      obtain ⟨a, w, hw, a1, a2, a3, a4, a5⟩ :=
        reach K p0 γ hR hγ hRK.1.2 G hG (placed G hG) x hx hxp
      obtain ⟨b, w', hw', b1, b2, b3, b4, b5⟩ :=
        reach K p0 γ hR hγ hRK.1.2 G hG (placed G hG) y hy hyp
      obtain ⟨f, f1, f2, f3, f4, f5⟩ :=
        along hE (four_le_sc K) hg hγ (placed G hG) hw hw'
      have fw : f.IsChain (E (V ∪ G)) := f1
      have single : ∀ z : ℂ, z ∈ V ∪ G → [z].IsChain (E (V ∪ G)) ∧ ∀ u ∈ [z], u ∈ V ∪ G :=
        fun z hz => ⟨List.isChain_singleton z, fun u hu => List.mem_singleton.1 hu ▸ hz⟩
      have hw'V : w' ∈ V ∪ G := Or.inl (hγ.mem w' hw')
      obtain ⟨l, l1, l2, -⟩ := splice hE a1 fw (single w' hw'V).1 (single w' hw'V).1 b1 a2
        (fun z hz => Or.inl (f4 z hz)) (single w' hw'V).2 (single w' hw'V).2 b2 a3 a4 f2 f3
        (md := [w']) (f1 := [w']) rfl rfl rfl rfl b3 b4
      refine ⟨l, l1, ?_⟩
      have e1 : pathLength [w'] = 0 := by simp [pathLength]
      have : rad (sc K) = sa K := rfl
      rw [this] at f5
      rw [l2, e1]
      have := pow_nonneg (show (0 : ℝ) ≤ sa K by linarith [sa0 K]) 4
      linarith
    have hn0V : n0 ∈ V ∪ (∅ : Set ℂ) := Or.inl hn0.1
    have hn1V : n1 ∈ V ∪ (∅ : Set ℂ) := Or.inl hn1.1
    obtain ⟨l0, c0, e0⟩ := one ∅ (empty_subset _) n0 n1 hn0V hn1V y0 y1
    rw [union_empty] at c0
    have B0 : routeDist E V (nearest V 0) (nearest V (r : ℂ)) ≤ 30 * sa K ^ 4 := by
      refine (routeDist_le (l := l0) ⟨c0.mem, c0.chain, ?_, ?_⟩).trans e0
      · obtain ⟨x, hx, h⟩ := c0.head
        rw [mem_singleton_iff] at hx
        exact ⟨n0, hn0, hx ▸ h⟩
      · obtain ⟨x, hx, h⟩ := c0.last
        rw [mem_singleton_iff] at hx
        exact ⟨n1, hn1, hx ▸ h⟩
    obtain ⟨l1, c1, e1⟩ := one F Subset.rfl 0 (r : ℂ) (Or.inr (by simp [hF]))
      (Or.inr (by simp [hF])) x0 xr
    have B1 : routeDist E (V ∪ F) {0} {(r : ℂ)} ≤ 30 * sa K ^ 4 := (routeDist_le c1).trans e1
    rw [abs_le]
    constructor <;> linarith
  -- two fences far apart
  rw [not_lt] at hnear
  have hR0J := (hJ J le_rfl).1
  have hR1J := (hJ J le_rfl).2
  have hR0 : Irregular.Ring V J p0 := hR0J.2 J le_rfl
  have hR1 : Irregular.Ring V J p1 := hR1J.2 J le_rfl
  obtain ⟨γ0, h0⟩ := exists_fence hVf (four_le_sc J) hR0.1
  obtain ⟨γ1, h1⟩ := exists_fence hVf (four_le_sc J) hR1.1
  have hrad : rad (sc J) = sa J := rfl
  have d01 : r - 2 ≤ dist p0 p1 := by
    have t := dist_triangle4 (0 : ℂ) p0 p1 (r : ℂ)
    rw [dist_comm p1] at t
    have : dist (0 : ℂ) (r : ℂ) = r := by
      rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr]
    linarith
  have far : ∀ v p q : ℂ, r - 2 ≤ dist p q → dist v p ≤ 155 / 100 * sa J →
      155 / 100 * sa J ≤ dist v q := by
    intro v p q hpq hv
    have t := dist_triangle p v q
    rw [dist_comm p v] at t
    linarith
  have d10 : r - 2 ≤ dist p1 p0 := by rw [dist_comm]; exact d01
  have x0 : dist (0 : ℂ) p0 ≤ sa J / 2 := by linarith
  have x1 : dist (r : ℂ) p1 ≤ sa J / 2 := by linarith
  have y0 : dist n0 p0 ≤ sa J / 2 := by linarith
  have y1 : dist n1 p1 ≤ sa J / 2 := by linarith
  have placed0 : ∀ f ∈ F, Placed V (sc J) p0 f := by
    intro f hf
    rcases hf with rfl | hf
    · exact Or.inl x0
    rw [mem_singleton_iff] at hf
    subst f
    refine Or.inr ⟨sc J, p1, four_le_sc J, hR1.1, x1, fun v hv => ?_⟩
    rw [hrad] at hv ⊢
    have := far v p0 p1 d01 hv
    linarith
  have placed1 : ∀ f ∈ F, Placed V (sc J) p1 f := by
    intro f hf
    rcases hf with rfl | hf
    swap
    · rw [mem_singleton_iff] at hf
      subst f
      exact Or.inl x1
    refine Or.inr ⟨sc J, p0, four_le_sc J, hR0.1, x0, fun v hv => ?_⟩
    rw [hrad] at hv ⊢
    have := far v p1 p0 d10 hv
    linarith
  have far0 : ∀ v, dist v p0 ≤ 155 / 100 * rad (sc J) → 155 / 100 * rad (sc J) ≤ dist v p1 :=
    fun v hv => far v p0 p1 d01 hv
  have far1 : ∀ v, dist v p1 ≤ 145 / 100 * rad (sc J) → 155 / 100 * rad (sc J) ≤ dist v p0 :=
    fun v hv => far v p1 p0 d10 (by rw [hrad] at hv; linarith)
  have p4 : 0 ≤ sa J ^ 4 := pow_nonneg (by linarith) 4
  have big : 28 * sa J ^ 4 ≤ 30 * sa (J + 6) ^ 4 := by
    have : sa J ^ 4 ≤ sa (J + 6) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by rw [sa6]; linarith) 4
    linarith
  -- a route with the points gives one without, and the other way round
  have up : routeDist E (V ∪ F) {0} {(r : ℂ)}
      ≤ routeDist E V (nearest V 0) (nearest V (r : ℂ)) + 28 * sa J ^ 4 := by
    obtain ⟨g, gc, ge⟩ := ex0
    obtain ⟨a, ha, gh⟩ := gc.head
    obtain ⟨b, hb, gl⟩ := gc.last
    obtain ⟨md, u, v, hu, hv, mc, mm, mh, ml, -, mp, mfar⟩ := middle hE hV h0 h1 far0 far1
      gc.chain gc.mem gh gl
      (by have := near0 a ha; rw [hrad]; linarith)
      (by have := near1 b hb; rw [hrad]; linarith)
    have mc' : md.IsChain (E (V ∪ F)) := by
      refine List.IsChain.imp_of_mem_imp (fun z t hz _ h => adj_union hE h fun f hf => ?_) mc
      have hz' := mfar z hz
      rcases hf with rfl | hf
      · exact ⟨sc J, p0, four_le_sc J, hR0.1, by rw [hrad]; linarith,
          by have := hz'.1; rw [hrad] at this ⊢; linarith⟩
      rw [mem_singleton_iff] at hf
      subst f
      exact ⟨sc J, p1, four_le_sc J, hR1.1, by rw [hrad]; linarith,
        by have := hz'.2; rw [hrad] at this ⊢; linarith⟩
    obtain ⟨a0, w0, hw0, a1, a2, a3, a4, a5⟩ :=
      reach J p0 γ0 hR0 h0 hR0J.1.2 F Subset.rfl placed0 0 (Or.inr (by simp [hF])) x0
    obtain ⟨b0, w1, hw1, b1, b2, b3, b4, b5⟩ :=
      reach J p1 γ1 hR1 h1 hR1J.1.2 F Subset.rfl placed1 (r : ℂ) (Or.inr (by simp [hF])) x1
    obtain ⟨f, f1, f2, f3, f4, f5⟩ := along hE (four_le_sc J) hR0.1 h0 placed0 hw0 hu
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := along hE (four_le_sc J) hR1.1 h1 placed1 hv hw1
    obtain ⟨l, l1, l2, -⟩ := splice hE a1 f1 mc' k1 b1 a2 (fun z hz => Or.inl (f4 z hz))
      (fun z hz => Or.inl (mm z hz)) (fun z hz => Or.inl (k4 z hz)) b2 a3 a4 f2 f3 mh ml k2 k3
      b3 b4
    refine (routeDist_le l1).trans ?_
    rw [hrad] at f5 k5
    rw [l2, ← ge]
    linarith
  have down : routeDist E V (nearest V 0) (nearest V (r : ℂ))
      ≤ routeDist E (V ∪ F) {0} {(r : ℂ)} + 28 * sa J ^ 4 := by
    obtain ⟨g, gc, ge⟩ := ex1
    obtain ⟨x, hx, gh⟩ := gc.head
    obtain ⟨y, hy, gl⟩ := gc.last
    rw [mem_singleton_iff] at hx hy
    subst x y
    obtain ⟨n, ⟨n1', n2, n3, n4, n5, n6⟩⟩ := exists_nodup g 0 (r : ℂ) gc.chain gh gl
    -- the inner points of the route
    have hr0 : (0 : ℂ) ≠ (r : ℂ) := by
      intro h
      have : r = 0 := by exact_mod_cast h.symm
      linarith
    obtain ⟨t, rfl⟩ : ∃ t, n = 0 :: t := by
      cases n with
      | nil => simp at n2
      | cons z t => exact ⟨t, by rw [show z = 0 by simpa using n2]⟩
    have tne : t ≠ [] := by
      rintro rfl
      exact hr0 (by simpa using n3)
    obtain ⟨m, z, rfl⟩ : ∃ m z, t = m ++ [z] :=
      ⟨t.dropLast, t.getLast tne, (List.dropLast_concat_getLast tne).symm⟩
    obtain rfl : z = (r : ℂ) := by
      rw [← List.cons_append, List.getLast?_concat] at n3
      simpa using n3
    have hnd := List.nodup_cons.1 n4
    have rm : (r : ℂ) ∉ m := fun h => by
      have := (List.nodup_append.1 hnd.2).2.2 (r : ℂ) h (r : ℂ) (by simp)
      exact this rfl
    have mV : ∀ v ∈ m, v ∈ V := by
      intro v hv
      have hvn : v ∈ 0 :: (m ++ [(r : ℂ)]) :=
        List.mem_cons_of_mem _ (List.mem_append_left _ hv)
      rcases gc.mem v (n5 v hvn) with h | h
      · exact h
      rcases h with rfl | h
      · exact (hnd.1 (List.mem_append_left _ hv)).elim
      rw [mem_singleton_iff] at h
      exact (rm (h ▸ hv)).elim
    have mne : m ≠ [] := by
      rintro rfl
      have e : E (V ∪ F) 0 (r : ℂ) := (List.isChain_cons_cons.1 n1').1
      have far' := far (r : ℂ) p1 p0 d10 (by linarith)
      exact no_jump hE (four_le_sc J) hR0.1 subset_union_left e (by rw [hrad]; linarith)
        (by rw [hrad]; linarith) (by
          rw [hrad, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr]
          linarith)
    obtain ⟨a, ha⟩ : ∃ a, m.head? = some a := by
      cases m with
      | nil => exact (mne rfl).elim
      | cons a m => exact ⟨a, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, m.getLast? = some b :=
      ⟨m.getLast mne, List.getLast?_eq_some_getLast mne⟩
    have mc : m.IsChain (E V) := by
      have inf : m <:+: 0 :: (m ++ [(r : ℂ)]) := ⟨[0], [(r : ℂ)], by simp⟩
      exact (n1'.infix inf).imp fun _ _ h => adj_of_subset hE subset_union_left h
    have e0a : E (V ∪ F) 0 a := by
      cases m with
      | nil => exact (mne rfl).elim
      | cons c m =>
        obtain rfl : c = a := by simpa using ha
        exact (List.isChain_cons_cons.1 n1').1
    have ebr : E (V ∪ F) b (r : ℂ) := by
      have e : 0 :: (m ++ [(r : ℂ)]) = (0 :: m.dropLast) ++ [b, (r : ℂ)] := by
        have hbl : m.getLast mne = b := by
          rw [List.getLast?_eq_some_getLast mne] at hb
          exact Option.some.inj hb
        conv_lhs => rw [← List.dropLast_concat_getLast mne]
        rw [hbl]
        simp
      rw [e] at n1'
      exact (List.isChain_cons_cons.1 (n1'.suffix (List.suffix_append _ _))).1
    have hap : dist a p0 ≤ 145 / 100 * sa J := by
      by_contra h
      have t' := dist_triangle a 0 p0
      rw [dist_comm a 0] at t'
      exact no_jump hE (four_le_sc J) hR0.1 subset_union_left e0a (by rw [hrad]; linarith)
        (by rw [hrad]; linarith) (by rw [hrad]; linarith)
    have hbp : dist b p1 ≤ 145 / 100 * sa J := by
      by_contra h
      have t' := dist_triangle b (r : ℂ) p1
      exact no_jump hE (four_le_sc J) hR1.1 subset_union_left (Rate.adj_symm hE ebr)
        (by rw [hrad]; linarith) (by rw [hrad]; linarith)
        (by rw [hrad, dist_comm]; linarith)
    obtain ⟨md, u, v, hu, hv, mc', mm, mh, ml, -, mp, -⟩ := middle hE hV h0 h1 far0 far1
      mc mV ha hb (by rw [hrad]; exact hap) (by rw [hrad]; exact hbp)
    have mpg : pathLength md ≤ pathLength g := by
      refine mp.trans (le_trans (pathLength_infix ?_) n6)
      exact ⟨[0], [(r : ℂ)], by simp⟩
    have none : ∀ (p : ℂ), ∀ f ∈ (∅ : Set ℂ), Placed V (sc J) p f := fun p f hf => hf.elim
    obtain ⟨a0, w0, hw0, a1, a2, a3, a4, a5⟩ := reach J p0 γ0 hR0 h0 hR0J.1.2 ∅
      (empty_subset _) (none p0) n0 (Or.inl hn0.1) y0
    obtain ⟨b0, w1, hw1, b1, b2, b3, b4, b5⟩ := reach J p1 γ1 hR1 h1 hR1J.1.2 ∅
      (empty_subset _) (none p1) n1 (Or.inl hn1.1) y1
    obtain ⟨f, f1, f2, f3, f4, f5⟩ := along hE (four_le_sc J) hR0.1 h0 (none p0) hw0 hu
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := along hE (four_le_sc J) hR1.1 h1 (none p1) hv hw1
    rw [union_empty] at a1 a2 b1 b2 f1 k1
    obtain ⟨l, l1, l2, -⟩ := splice hE a1 f1 mc' k1 b1 a2 f4 mm k4 b2 a3 a4 f2 f3 mh ml k2 k3 b3 b4
    have route : Connects E V (nearest V 0) (nearest V (r : ℂ)) l := by
      refine ⟨l1.mem, l1.chain, ?_, ?_⟩
      · obtain ⟨x, hx, h⟩ := l1.head
        rw [mem_singleton_iff] at hx
        exact ⟨n0, hn0, hx ▸ h⟩
      · obtain ⟨x, hx, h⟩ := l1.last
        rw [mem_singleton_iff] at hx
        exact ⟨n1, hn1, hx ▸ h⟩
    refine (routeDist_le route).trans ?_
    rw [hrad] at f5 k5
    rw [l2, ← ge]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ### How far the route strays when the points are added -/

lemma dist_head_le : ∀ (l : List ℂ) (x : ℂ), l.head? = some x → ∀ v ∈ l,
    dist v x ≤ pathLength l
  | [], _, h, _, _ => by simp at h
  | [a], x, h, v, hv => by
    obtain rfl : a = x := by simpa using h
    rw [List.mem_singleton.1 hv, dist_self]
    exact pathLength_nonneg _
  | a :: b :: l, x, h, v, hv => by
    obtain rfl : a = x := by simpa using h
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [dist_self]
      exact pathLength_nonneg _
    have h1 := dist_head_le (b :: l) b rfl v hv
    have t := dist_triangle v b a
    rw [dist_comm b a] at t
    simp only [pathLength] at h1 ⊢
    linarith

lemma dist_last_le (l : List ℂ) (y : ℂ) (h : l.getLast? = some y) (v : ℂ) (hv : v ∈ l) :
    dist v y ≤ pathLength l := by
  have := dist_head_le l.reverse y (by rw [List.head?_reverse]; exact h) v
    (List.mem_reverse.2 hv)
  rwa [Rate.pathLength_reverse] at this

lemma pathLength_mid (u : ℂ) (b : List ℂ) : ∀ a : List ℂ,
    pathLength (a ++ u :: b) = pathLength (a ++ [u]) + pathLength (u :: b)
  | [] => by simp [pathLength]
  | [x] => by simp [pathLength]
  | x :: y :: t => by
    have ih := pathLength_mid u b (y :: t)
    simp only [List.cons_append, pathLength] at ih ⊢
    linarith

/-- Moving the ends of a segment a little changes the distance from it a little. -/
lemma infDist_segment_le {a b c d v : ℂ} {δ : ℝ} (h1 : dist a c ≤ δ) (h2 : dist b d ≤ δ) :
    Metric.infDist v (segment ℝ a b) ≤ Metric.infDist v (segment ℝ c d) + δ := by
  have key : Metric.infDist v (segment ℝ a b) - δ ≤ Metric.infDist v (segment ℝ c d) := by
    refine (Metric.le_infDist ⟨c, left_mem_segment ℝ c d⟩).2 fun w hw => ?_
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hw
    have m : α • a + β • b ∈ segment ℝ a b := ⟨α, β, hα, hβ, hαβ, rfl⟩
    have e : dist (α • c + β • d) (α • a + β • b) ≤ δ := by
      rw [dist_comm, dist_eq_norm]
      have e' : α • a + β • b - (α • c + β • d) = α • (a - c) + β • (b - d) := by
        rw [smul_sub, smul_sub]
        abel
      rw [e']
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ,
        ← dist_eq_norm, ← dist_eq_norm]
      have x1 := mul_le_mul_of_nonneg_left h1 hα
      have x2 := mul_le_mul_of_nonneg_left h2 hβ
      have : α * δ + β * δ = δ := by rw [← add_mul, hαβ, one_mul]
      linarith
    have t := Metric.infDist_le_dist_of_mem (x := v) m
    have t' := dist_triangle v (α • c + β • d) (α • a + β • b)
    linarith
  linarith

lemma wandering_nonneg' (l : List ℂ) : 0 ≤ wandering l :=
  Real.sSup_nonneg (by rintro _ ⟨v, -, rfl⟩; exact Metric.infDist_nonneg)

/-- Two walks whose points are shared or close to the ends stray about equally far. -/
lemma wandering_le_of {l l' : List ℂ} {a b c d : ℂ} {δ K : ℝ}
    (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hc : l'.head? = some c) (hd : l'.getLast? = some d)
    (hac : dist a c ≤ δ) (hbd : dist b d ≤ δ) (hδ : 0 ≤ δ) (hδK : δ ≤ K)
    (h : ∀ v ∈ l, v ∈ l' ∨ dist v a ≤ K ∨ dist v b ≤ K) :
    wandering l ≤ wandering l' + K := by
  have e1 : l.headD 0 = a := by rw [List.headD_eq_head?_getD, ha]; rfl
  have e2 : l.getLastD 0 = b := by rw [List.getLastD_eq_getLast?, hb]; rfl
  have e3 : l'.headD 0 = c := by rw [List.headD_eq_head?_getD, hc]; rfl
  have e4 : l'.getLastD 0 = d := by rw [List.getLastD_eq_getLast?, hd]; rfl
  have w0 := wandering_nonneg' l'
  unfold wandering at w0 ⊢
  rw [e3, e4] at w0
  rw [e1, e2, e3, e4]
  refine Real.sSup_le ?_ (add_nonneg w0 (hδ.trans hδK))
  rintro _ ⟨v, hv, rfl⟩
  dsimp only
  rcases h v hv with h' | h' | h'
  · have t := infDist_segment_le (v := v) hac hbd
    have bdd : BddAbove ((fun v => Metric.infDist v (segment ℝ c d)) '' {v | v ∈ l'}) :=
      (l'.finite_toSet.image _).bddAbove
    have := le_csSup bdd (mem_image_of_mem _ (show v ∈ {v | v ∈ l'} from h'))
    linarith
  · have := Metric.infDist_le_dist_of_mem (x := v) (left_mem_segment ℝ a b)
    linarith
  · have := Metric.infDist_le_dist_of_mem (x := v) (right_mem_segment ℝ a b)
    linarith

/-- The way from a point well inside to some point of the fence. -/
lemma reach_fence (hE : IsNetworkRule E) (hV : GeneralPosition V)
    (hVf : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (hex : ∀ F : Set ℂ, F.Finite → ∀ S T : Set ℂ, S.Finite → S ⊆ V ∪ F → T ⊆ V ∪ F →
      S.Nonempty → T.Nonempty →
      ∃ l, Connects E (V ∪ F) S T l ∧ pathLength l = routeDist E (V ∪ F) S T)
    {i : ℕ} {p : ℂ} {γ : List ℂ} (hR : Irregular.Ring V i p) (hγ : IsFence V (sc i) p γ)
    (hcnt : (V ∩ ball p (sa i)).ncard ≤ ⌊sa i ^ 3⌋₊) {x : ℂ} (hx : x ∈ V)
    (hxp : dist x p ≤ sa i / 2) :
    ∃ (m : List ℂ) (w : ℂ), w ∈ γ ∧ m.IsChain (E V) ∧ (∀ v ∈ m, v ∈ V) ∧
      m.head? = some x ∧ m.getLast? = some w ∧ pathLength m ≤ 13 * sa i ^ 4 := by
  obtain ⟨w0, hw0, -⟩ := hγ.closed
  have hw0γ := List.mem_of_mem_head? hw0
  obtain ⟨l, hl, -⟩ := hex ∅ Set.finite_empty {x} {w0} (Set.finite_singleton _)
    (by rw [union_empty]; simpa using hx) (by rw [union_empty]; simpa using hγ.mem w0 hw0γ)
    (Set.singleton_nonempty _) (Set.singleton_nonempty _)
  obtain ⟨x', hx', hh⟩ := hl.head
  obtain ⟨y', hy', hlast⟩ := hl.last
  rw [mem_singleton_iff] at hx' hy'
  subst x' y'
  have := to_fence (F := ∅) hE (four_le_sc i) hR.1 hV hγ (fun f hf => hf.elim) Set.finite_empty
    (by simp) hVf hcnt hR.2 (Or.inl hx) hxp hl.chain hl.mem hh hlast hw0γ
  simp only [union_empty] at this
  exact this

/-- **The added points change the shortest route only near its ends.** For one configuration
which is regular at all scales from `J` on around both places, and `r` large compared with that
scale: a shortest route between the two added points is matched by a route between the points
nearest to `0` and `r` which is almost shortest and strays about equally far. -/
lemma wander_change (hE : IsNetworkRule E) (hVf : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (hV : GeneralPosition V)
    (hex : ∀ F : Set ℂ, F.Finite → ∀ S T : Set ℂ, S.Finite → S ⊆ V ∪ F → T ⊆ V ∪ F →
      S.Nonempty → T.Nonempty →
      ∃ l, Connects E (V ∪ F) S T l ∧ pathLength l = routeDist E (V ∪ F) S T)
    {r : ℝ} (hr : 0 ≤ r) {J : ℕ} (hJ : ∀ i, J ≤ i → Reg V i (cellOf 0) ∧ Reg V i (cellOf r))
    (hfar : 8 * sa J ≤ r) {g : List ℂ} (gc : Connects E (V ∪ {0, (r : ℂ)}) {0} {(r : ℂ)} g)
    (ge : pathLength g = routeDist E (V ∪ {0, (r : ℂ)}) {0} {(r : ℂ)}) :
    ∃ l, Connects E V (nearest V 0) (nearest V (r : ℂ)) l ∧
      pathLength l ≤ routeDist E V (nearest V 0) (nearest V (r : ℂ)) + 60 * sa (J + 6) ^ 4 ∧
      |wandering l - wandering g| ≤ 60 * sa (J + 6) ^ 4 := by
  have change := change_le hE hVf hV hex hr hJ
  set p0 : ℂ := xc (cellOf 0) with hp0
  set p1 : ℂ := xc (cellOf r) with hp1
  have d0 : dist (0 : ℂ) p0 ≤ 1 := by simpa using dist_cellOf 0
  have d1 : dist (r : ℂ) p1 ≤ 1 := dist_cellOf r
  obtain ⟨⟨n0, hn0⟩, near0⟩ := nearest_close (hJ J le_rfl).1.1 d0 hVf
  obtain ⟨⟨n1, hn1⟩, near1⟩ := nearest_close (hJ J le_rfl).2.1 d1 hVf
  have hb0 := near0 n0 hn0
  have hb1 := near1 n1 hn1
  have hsaJ : 400 * 4 ^ 10 ≤ sa J := by
    rw [sa_eq]
    have : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
    linarith
  have sa6 : sa (J + 6) = 64 * sa J := by
    rw [sa_eq, sa_eq, pow_add]
    ring
  have hR0J := (hJ J le_rfl).1
  have hR1J := (hJ J le_rfl).2
  have hR0 : Irregular.Ring V J p0 := hR0J.2 J le_rfl
  have hR1 : Irregular.Ring V J p1 := hR1J.2 J le_rfl
  obtain ⟨γ0, h0⟩ := exists_fence hVf (four_le_sc J) hR0.1
  obtain ⟨γ1, h1⟩ := exists_fence hVf (four_le_sc J) hR1.1
  have hrad : rad (sc J) = sa J := rfl
  have nr : dist (0 : ℂ) (r : ℂ) = r := by
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr]
  have d01 : r - 2 ≤ dist p0 p1 := by
    have t := dist_triangle4 (0 : ℂ) p0 p1 (r : ℂ)
    rw [dist_comm p1] at t
    linarith
  have far : ∀ v p q : ℂ, r - 2 ≤ dist p q → dist v p ≤ 155 / 100 * sa J →
      155 / 100 * sa J ≤ dist v q := by
    intro v p q hpq hv
    have t := dist_triangle p v q
    rw [dist_comm p v] at t
    linarith
  have d10 : r - 2 ≤ dist p1 p0 := by rw [dist_comm]; exact d01
  have y0 : dist n0 p0 ≤ sa J / 2 := by linarith
  have y1 : dist n1 p1 ≤ sa J / 2 := by linarith
  have far0 : ∀ v, dist v p0 ≤ 155 / 100 * rad (sc J) → 155 / 100 * rad (sc J) ≤ dist v p1 :=
    fun v hv => far v p0 p1 d01 hv
  have far1 : ∀ v, dist v p1 ≤ 145 / 100 * rad (sc J) → 155 / 100 * rad (sc J) ≤ dist v p0 :=
    fun v hv => far v p1 p0 d10 (by rw [hrad] at hv; linarith)
  -- the part of the route between its last visit to `0` and the next visit to `r`
  obtain ⟨x, hx, gh⟩ := gc.head
  obtain ⟨y, hy, gl⟩ := gc.last
  rw [mem_singleton_iff] at hx hy
  subst x y
  have ne0r : (r : ℂ) ≠ 0 := by
    intro h
    have : r = 0 := by exact_mod_cast h
    linarith
  obtain ⟨c, z0, e, eg, hz0, he⟩ := exists_last (Q := fun v => v = 0) g
    ⟨0, List.mem_of_head? gh, rfl⟩
  subst z0
  have re : (r : ℂ) ∈ e := by
    have := List.mem_of_getLast? gl
    rw [eg] at gl
    rw [List.getLast?_append_cons] at gl
    rcases List.mem_cons.1 (List.mem_of_getLast? gl) with h | h
    exacts [(ne0r h).elim, h]
  obtain ⟨m, z1, d, ee, hz1, hm⟩ := exists_first (Q := fun v => v = (r : ℂ)) e ⟨_, re, rfl⟩
  subst z1
  have inf : 0 :: (m ++ [(r : ℂ)]) <:+: g := ⟨c, d, by rw [eg, ee]; simp⟩
  have n1' : (0 :: (m ++ [(r : ℂ)])).IsChain (E (V ∪ {0, (r : ℂ)})) := gc.chain.infix inf
  have mV : ∀ v ∈ m, v ∈ V := by
    intro v hv
    have hve : v ∈ e := by rw [ee]; exact List.mem_append_left _ hv
    have hvg : v ∈ g := by
      rw [eg]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hve)
    rcases gc.mem v hvg with h | h
    · exact h
    rcases h with h | h
    · exact (he v hve h).elim
    rw [mem_singleton_iff] at h
    exact (hm v hv h).elim
  have mne : m ≠ [] := by
    rintro rfl
    have e' : E (V ∪ {0, (r : ℂ)}) 0 (r : ℂ) := (List.isChain_cons_cons.1 n1').1
    have far' := far (r : ℂ) p1 p0 d10 (by linarith)
    exact no_jump hE (four_le_sc J) hR0.1 subset_union_left e' (by rw [hrad]; linarith)
      (by rw [hrad]; linarith) (by rw [hrad, nr]; linarith)
  obtain ⟨a, ha⟩ : ∃ a, m.head? = some a := by
    cases m with
    | nil => exact (mne rfl).elim
    | cons a m => exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, m.getLast? = some b :=
    ⟨m.getLast mne, List.getLast?_eq_some_getLast mne⟩
  have mc : m.IsChain (E V) := by
    have inf' : m <:+: 0 :: (m ++ [(r : ℂ)]) := ⟨[0], [(r : ℂ)], by simp⟩
    exact (n1'.infix inf').imp fun _ _ h => adj_of_subset hE subset_union_left h
  have e0a : E (V ∪ {0, (r : ℂ)}) 0 a := by
    cases m with
    | nil => exact (mne rfl).elim
    | cons c' m =>
      obtain rfl : c' = a := by simpa using ha
      exact (List.isChain_cons_cons.1 n1').1
  have ebr : E (V ∪ {0, (r : ℂ)}) b (r : ℂ) := by
    have e' : 0 :: (m ++ [(r : ℂ)]) = (0 :: m.dropLast) ++ [b, (r : ℂ)] := by
      have hbl : m.getLast mne = b := by
        rw [List.getLast?_eq_some_getLast mne] at hb
        exact Option.some.inj hb
      conv_lhs => rw [← List.dropLast_concat_getLast mne]
      rw [hbl]
      simp
    rw [e'] at n1'
    exact (List.isChain_cons_cons.1 (n1'.suffix (List.suffix_append _ _))).1
  have hap : dist a p0 ≤ 145 / 100 * sa J := by
    by_contra h
    have t' := dist_triangle a 0 p0
    rw [dist_comm a 0] at t'
    exact no_jump hE (four_le_sc J) hR0.1 subset_union_left e0a (by rw [hrad]; linarith)
      (by rw [hrad]; linarith) (by rw [hrad]; linarith)
  have hbp : dist b p1 ≤ 145 / 100 * sa J := by
    by_contra h
    have t' := dist_triangle b (r : ℂ) p1
    exact no_jump hE (four_le_sc J) hR1.1 subset_union_left (Rate.adj_symm hE ebr)
      (by rw [hrad]; linarith) (by rw [hrad]; linarith)
      (by rw [hrad, dist_comm]; linarith)
  obtain ⟨md, u, v, hu, hv, mc', mm, mh, ml, minf, -, -⟩ := middle hE hV h0 h1 far0 far1
    mc mV ha hb (by rw [hrad]; exact hap) (by rw [hrad]; exact hbp)
  obtain ⟨a0, w0, hw0, a1, a2, a3, a4, a5⟩ :=
    reach_fence hE hV hVf hex hR0 h0 hR0J.1.2 hn0.1 y0
  obtain ⟨b0, w1, hw1, b1, b2, b3, b4, b5⟩ :=
    reach_fence hE hV hVf hex hR1 h1 hR1J.1.2 hn1.1 y1
  have none : ∀ (p : ℂ), ∀ f ∈ (∅ : Set ℂ), Placed V (sc J) p f := fun p f hf => hf.elim
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := along hE (four_le_sc J) hR0.1 h0 (none p0) hw0 hu
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := along hE (four_le_sc J) hR1.1 h1 (none p1) hv hw1
  rw [union_empty] at f1 k1
  obtain ⟨l, l1, l2, lsrc, lmd⟩ := splice hE a1 f1 mc' k1 b1 a2 f4 mm k4 b2 a3 a4 f2 f3 mh ml k2 k3
    b3 b4
  have route : Connects E V (nearest V 0) (nearest V (r : ℂ)) l := by
    refine ⟨l1.mem, l1.chain, ?_, ?_⟩
    · obtain ⟨x, hx, h⟩ := l1.head
      rw [mem_singleton_iff] at hx
      exact ⟨n0, hn0, hx ▸ h⟩
    · obtain ⟨x, hx, h⟩ := l1.last
      rw [mem_singleton_iff] at hx
      exact ⟨n1, hn1, hx ▸ h⟩
  have lh : l.head? = some n0 := by
    obtain ⟨x, hx, h⟩ := l1.head
    rw [mem_singleton_iff] at hx
    exact hx ▸ h
  have ll : l.getLast? = some n1 := by
    obtain ⟨x, hx, h⟩ := l1.last
    rw [mem_singleton_iff] at hx
    exact hx ▸ h
  -- the lengths
  have p4 : 0 ≤ sa J ^ 4 := pow_nonneg (by linarith) 4
  have hK : sa (J + 6) ^ 4 = 16777216 * sa J ^ 4 := by rw [sa6]; ring
  rw [hrad] at f5 k5
  have llen : pathLength l ≤ pathLength md + 28 * sa J ^ 4 := by rw [l2]; linarith
  have Dl := routeDist_le route
  -- the route with the added points around the shared part
  obtain ⟨m1, m2, em⟩ := minf
  obtain ⟨t1, et1⟩ : ∃ t, md = u :: t := by
    cases md with
    | nil => simp at mh
    | cons z t => exact ⟨t, by rw [show z = u by simpa using mh]⟩
  obtain ⟨t2, et2⟩ : ∃ t, md = t ++ [v] := by
    have ne : md ≠ [] := by rw [et1]; simp
    refine ⟨md.dropLast, ?_⟩
    have hbl : md.getLast ne = v := by
      rw [List.getLast?_eq_some_getLast ne] at ml
      exact Option.some.inj ml
    rw [← hbl, List.dropLast_concat_getLast]
  set P : List ℂ := c ++ 0 :: m1 with hP
  set S : List ℂ := m2 ++ (r : ℂ) :: d with hS
  have gsplit : g = P ++ md ++ S := by
    rw [eg, ee, ← em, hP, hS]
    simp
  have len1 : pathLength g = pathLength (P ++ [u]) + pathLength (md ++ S) := by
    have e' : g = P ++ u :: (t1 ++ S) := by rw [gsplit, et1]; simp
    have e'' : md ++ S = u :: (t1 ++ S) := by rw [et1]; simp
    rw [e', pathLength_mid, e'']
  have len2 : pathLength (md ++ S) = pathLength md + pathLength (v :: S) := by
    have e' : md ++ S = t2 ++ v :: S := by rw [et2]; simp
    rw [e', pathLength_mid, ← et2]
  have gh' : (P ++ [u]).head? = some 0 := by
    have e' : g = (P ++ [u]) ++ (t1 ++ S) := by rw [gsplit, et1]; simp
    have ne : P ++ [u] ≠ [] := by simp
    rw [e', List.head?_append_of_ne_nil _ ne] at gh
    exact gh
  have gl' : (v :: S).getLast? = some (r : ℂ) := by
    have e' : g = (P ++ t2) ++ v :: S := by rw [gsplit, et2]; simp
    rw [e', List.getLast?_append_cons] at gl
    exact gl
  rw [abs_le] at change
  have ends : pathLength (P ++ [u]) + pathLength (v :: S) ≤ 58 * sa (J + 6) ^ 4 := by
    rw [hK] at change ⊢
    linarith [change.2]
  have n01 := pathLength_nonneg (P ++ [u])
  have n02 := pathLength_nonneg (v :: S)
  have mdg : pathLength md ≤ pathLength g := by linarith
  have e0n : dist n0 0 ≤ sa J := by
    have t := dist_triangle n0 p0 0
    rw [dist_comm p0] at t
    linarith
  have ern : dist n1 (r : ℂ) ≤ sa J := by
    have t := dist_triangle n1 p1 (r : ℂ)
    rw [dist_comm p1] at t
    linarith
  have saK : sa J ≤ 60 * sa (J + 6) ^ 4 := by
    have : sa J ≤ sa J ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    rw [hK]
    linarith
  refine ⟨l, route, by rw [hK] at change ⊢; linarith [change.1, change.2], ?_⟩
  have near_l : ∀ z ∈ l, z ∈ g ∨ dist z n0 ≤ 60 * sa (J + 6) ^ 4
      ∨ dist z n1 ≤ 60 * sa (J + 6) ^ 4 := by
    intro z hz
    have big : 28 * sa J ^ 4 ≤ 60 * sa (J + 6) ^ 4 := by rw [hK]; linarith
    rcases lsrc z hz with h | h | h | h | h
    · have := dist_head_le a0 n0 a3 z h
      exact Or.inr (Or.inl (by linarith))
    · have x1 := dist_head_le f w0 f2 z h
      have x2 := dist_head_le a0 n0 a3 w0 (List.mem_of_getLast? a4)
      have t := dist_triangle z w0 n0
      exact Or.inr (Or.inl (by linarith))
    · refine Or.inl ?_
      rw [gsplit]
      exact List.mem_append_left _ (List.mem_append_right _ h)
    · have x1 := dist_last_le k w1 k3 z h
      have x2 := dist_head_le b0 n1 b3 w1 (List.mem_of_getLast? b4)
      have t := dist_triangle z w1 n1
      exact Or.inr (Or.inr (by linarith))
    · have := dist_head_le b0 n1 b3 z h
      exact Or.inr (Or.inr (by linarith))
  have near_g : ∀ z ∈ g, z ∈ l ∨ dist z 0 ≤ 60 * sa (J + 6) ^ 4
      ∨ dist z (r : ℂ) ≤ 60 * sa (J + 6) ^ 4 := by
    intro z hz
    have s6 : 0 ≤ sa (J + 6) ^ 4 := by rw [hK]; linarith
    rw [gsplit, List.mem_append, List.mem_append] at hz
    rcases hz with (h | h) | h
    · have := dist_head_le (P ++ [u]) 0 gh' z (List.mem_append_left _ h)
      exact Or.inr (Or.inl (by linarith))
    swap
    · have := dist_last_le (v :: S) (r : ℂ) gl' z (List.mem_cons_of_mem _ h)
      exact Or.inr (Or.inr (by linarith))
    exact Or.inl (lmd z h)
  have hδ : 0 ≤ sa J := by linarith
  have w1' := wandering_le_of (l := l) (l' := g) lh ll gh gl e0n ern hδ saK near_l
  have w2' := wandering_le_of (l := g) (l' := l) gh gl lh ll (by rw [dist_comm]; exact e0n)
    (by rw [dist_comm]; exact ern) hδ saK near_g
  rw [abs_le]
  constructor <;> linarith

/-! ### The length with added points is a random variable -/

/-- The length of a shortest route between two added points is a random variable. -/
theorem measurable_added {Ω : Type u} [MeasurableSpace Ω] {ω : Ω → Set ℂ} {F : Set ℂ}
    (h : Meas.RandomPoints ω) (hF : F.Finite) (hE : IsNetworkRule E) {y z : ℂ} :
    Measurable fun a => routeDist E (ω a ∪ F) {y} {z} := by
  classical
  refine measurable_of_Iio fun r => ?_
  have ev : ∀ (k : ℕ) (B : Set (Fin (k + 1) → ℂ)), MeasurableSet B →
      MeasurableSet {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a ∪ F) ∧
        Connects E (ω a ∪ F) {y} {z} (List.ofFn x) ∧ x ∈ B} := by
    intro k B hB
    set G : Set (Ω × (Fin (k + 1) → ℂ)) :=
      (⋂ i : Fin k, {q | E (ω q.1 ∪ F) (q.2 i.castSucc) (q.2 i.succ)}) ∩
      {q | q.2 0 = y} ∩ {q | q.2 (Fin.last k) = z} ∩ (Prod.snd ⁻¹' B) with hG
    have hGm : MeasurableSet G := by
      refine (((MeasurableSet.iInter fun i => ?_).inter ?_).inter ?_).inter
        (hB.preimage measurable_snd)
      · exact Meas.meas_adj h hF hE (f := fun q : Ω × (Fin (k + 1) → ℂ) => q.1) measurable_fst
          ((measurable_pi_apply _).comp measurable_snd)
          ((measurable_pi_apply _).comp measurable_snd)
      · exact measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const
      · exact measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const
    have := h.meas_tuple hF (k + 1) (f := fun a : Ω => a) measurable_id hGm
    have e : {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a ∪ F) ∧
        Connects E (ω a ∪ F) {y} {z} (List.ofFn x) ∧ x ∈ B}
        = {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a ∪ F) ∧ (a, x) ∈ G} := by
      ext a
      refine exists_congr fun x => and_congr_right fun hx => ?_
      have chain : (List.ofFn x).IsChain (E (ω a ∪ F)) ↔
          ∀ i : Fin k, E (ω a ∪ F) (x i.castSucc) (x i.succ) := by
        rw [List.isChain_iff_getElem]
        simp only [List.length_ofFn, List.getElem_ofFn]
        constructor
        · exact fun hc i => hc i.1 (by omega)
        · exact fun hc i hi => hc ⟨i, by omega⟩
      have hhead : (List.ofFn x).head? = some (x 0) := by rw [List.ofFn_succ]; rfl
      have hlast : (List.ofFn x).getLast? = some (x (Fin.last k)) := by
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn]
        rfl
      simp only [hG, mem_inter_iff, mem_iInter, mem_setOf_eq, mem_preimage]
      constructor
      · rintro ⟨⟨-, hc, ⟨s, hs, hsh⟩, ⟨t, ht, htl⟩⟩, hxB⟩
        rw [hhead] at hsh
        rw [hlast] at htl
        rw [mem_singleton_iff] at hs ht
        exact ⟨⟨⟨chain.1 hc, (Option.some.inj hsh).trans hs⟩, (Option.some.inj htl).trans ht⟩,
          hxB⟩
      · rintro ⟨⟨⟨hc, hs⟩, ht⟩, hxB⟩
        refine ⟨⟨fun v hv => ?_, chain.2 hc, ⟨y, rfl, by rw [hhead, hs]⟩,
          ⟨z, rfl, by rw [hlast, ht]⟩⟩, hxB⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
        exact hx i
    rw [e]
    exact this
  have tup : ∀ (a : Ω) (l : List ℂ), Connects E (ω a ∪ F) {y} {z} l →
      ∃ (k : ℕ) (x : Fin (k + 1) → ℂ), l = List.ofFn x ∧ ∀ i, x i ∈ ω a ∪ F := by
    intro a l hl
    obtain ⟨s, -, hs⟩ := hl.head
    have hlen : l.length ≠ 0 := by
      intro h0
      rw [List.length_eq_zero_iff] at h0
      simp [h0] at hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hlen
    refine ⟨k, fun i => l[i.1]'(by omega), ?_, fun i => hl.mem _ (List.getElem_mem _)⟩
    refine List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_
    exact (List.getElem_ofFn h2).symm
  set R : Set Ω := ⋃ k : ℕ, {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a ∪ F) ∧
    Connects E (ω a ∪ F) {y} {z} (List.ofFn x) ∧ x ∈ {x | pathLength (List.ofFn x) < r}} with hR
  set N : Set Ω := (⋃ k : ℕ, {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a ∪ F) ∧
    Connects E (ω a ∪ F) {y} {z} (List.ofFn x) ∧ x ∈ (univ : Set (Fin (k + 1) → ℂ))})ᶜ with hN
  have hRm : MeasurableSet R := MeasurableSet.iUnion fun k =>
    ev k _ (measurableSet_lt (Meas.meas_pathLength (k + 1)) measurable_const)
  have hNm : MeasurableSet N := (MeasurableSet.iUnion fun k => ev k _ MeasurableSet.univ).compl
  have e : (fun a => routeDist E (ω a ∪ F) {y} {z}) ⁻¹' Iio r = R ∪ (N ∩ {_a | 0 < r}) := by
    ext a
    set L := pathLength '' {l | Connects E (ω a ∪ F) {y} {z} l} with hL
    have hbdd : BddBelow L := ⟨0, by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l⟩
    have hRa : a ∈ R ↔ ∃ v ∈ L, v < r := by
      simp only [hR, mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨k, x, -, hc, hlt⟩
        exact ⟨_, mem_image_of_mem _ hc, hlt⟩
      · rintro ⟨_, ⟨l, hl, rfl⟩, hlt⟩
        obtain ⟨k, x, rfl, hx⟩ := tup a l hl
        exact ⟨k, x, hx, hl, hlt⟩
    have hNa : a ∈ N ↔ L = ∅ := by
      simp only [hN, mem_compl_iff, mem_iUnion, mem_setOf_eq, mem_univ, and_true]
      constructor
      · intro hn
        rw [hL, image_eq_empty, eq_empty_iff_forall_notMem]
        intro l hl
        obtain ⟨k, x, rfl, hx⟩ := tup a l hl
        exact hn ⟨k, x, hx, hl⟩
      · rintro h0 ⟨k, x, -, hc⟩
        have m : pathLength (List.ofFn x) ∈ L := mem_image_of_mem _ hc
        rw [h0] at m
        exact notMem_empty _ m
    change sInf L < r ↔ a ∈ R ∨ a ∈ N ∧ 0 < r
    rw [hRa, hNa]
    rcases L.eq_empty_or_nonempty with h0 | hne
    · simp [h0, Real.sInf_empty]
    · rw [csInf_lt_iff hbdd hne]
      simp [hne.ne_empty]
  rw [e]
  exact hRm.union (hNm.inter (MeasurableSet.const _))

/-! ### The second moment of the change -/

lemma summable_tail : Summable fun k : ℕ => (256 : ℝ) ^ (k + 1) *
    Real.exp (-(4 * ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ k)) := by
  set q : ℝ := (2 : ℝ) ^ (1 / 5 : ℝ) with hq
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two (by norm_num)
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hq1
  have ev : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ 1 / q ^ k ≤ 4 / 7 :=
    h.eventually_le_const (by norm_num)
  have e7 : (512 : ℝ) ≤ Real.exp 7 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 7 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h3 : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 7
    rw [h2]
    exact le_trans (by norm_num) h3
  have geo : Summable fun k : ℕ => 256 * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine geo.of_norm_bounded_eventually_nat ?_
  filter_upwards [ev] with k hk
  rw [pow_one, div_le_iff₀ (pow_pos (by linarith) k)] at hk
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : Real.exp (-(4 * q ^ k)) ≤ Real.exp (-7) ^ k := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : 256 * Real.exp (-7) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  calc (256 : ℝ) ^ (k + 1) * Real.exp (-(4 * q ^ k))
      ≤ 256 ^ (k + 1) * Real.exp (-7) ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 256 * (256 * Real.exp (-7)) ^ k := by rw [pow_succ, mul_pow]; ring
    _ ≤ 256 * (1 / 2) ^ k := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h2 k) (by norm_num)

/-- **Adding the points `0` and `r` changes the length by a bounded amount in `L^2`**, uniformly
in `r`, in the network and in the process. -/
theorem exists_added_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω →
    ∀ E, IsNetworkRule E → ∀ r : ℝ, 0 ≤ r →
      (∫⁻ a, ENNReal.ofReal ((routeDist E (ω a ∪ {0, (r : ℂ)}) {0} {(r : ℂ)}
        - routeDist E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ))) ^ 2) ∂P)
        ≤ ENNReal.ofReal M := by
  obtain ⟨C, hC, j0, hreg⟩ := exists_reg_bound.{u}
  have S0 : Summable fun n : ℕ => Real.exp (-((n : ℝ) / 4)) := by
    have : (fun n : ℕ => Real.exp (-((n : ℝ) / 4))) = fun n : ℕ => Real.exp (-(1 / 4)) ^ n := by
      funext n
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [this]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))
  set Z : ℝ := ∑' n : ℕ, Real.exp (-((n : ℝ) / 4)) with hZ
  have Z0 : 0 ≤ Z := tsum_nonneg fun _ => (Real.exp_pos _).le
  set A : ℝ := 2 * C * Z with hA
  have A0 : 0 ≤ A := by positivity
  set B : ℝ := 30 * sa (j0 + 6) ^ 4 with hB
  set q : ℝ := (2 : ℝ) ^ (1 / 5 : ℝ) with hq
  set w : ℕ → ℝ := fun k => (256 : ℝ) ^ (k + 1) * Real.exp (-(4 * q ^ k)) with hw
  have hws : Summable w := summable_tail
  have w0 : ∀ k, 0 ≤ w k := fun k => by positivity
  refine ⟨B ^ 2 * (1 + A * ∑' k, w k), by
    have : 0 ≤ ∑' k, w k := tsum_nonneg w0
    positivity, fun Ω _ P _ ω hω E hE r hr => ?_⟩
  set Bad : ℕ → Set Ω := fun k => ⋃ n : ℕ,
    ({a | ¬ Reg (ω a) (j0 + k + n) (cellOf 0)} ∪ {a | ¬ Reg (ω a) (j0 + k + n) (cellOf r)})
    with hBad
  have regm : ∀ (j : ℕ) (c : ℤ × ℤ), MeasurableSet {a | ¬ Reg (ω a) j c} := fun j c =>
    ((measurableSet_in hω j c).inter (measurableSet_out hω j c)).compl
  have Badm : ∀ k, MeasurableSet (Bad k) := fun k =>
    MeasurableSet.iUnion fun n => (regm _ _).union (regm _ _)
  have scq : ∀ k : ℕ, 4 * q ^ k ≤ sc (j0 + k) ^ 2 / 4 := by
    intro k
    have e : sc (j0 + k) ^ 2 / 4 = 4 * q ^ (j0 + k) := by
      have : ((2 : ℝ) ^ (((j0 + k : ℕ) : ℝ) / 10)) ^ 2 = q ^ (j0 + k) := by
        rw [← Real.rpow_mul_natCast zero_le_two, hq, ← Real.rpow_mul_natCast zero_le_two]
        congr 1
        push_cast
        ring
      unfold sc
      rw [mul_pow, this]
      ring
    have q1 : 1 ≤ q := Real.one_le_rpow one_le_two (by norm_num)
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by omega)) (by norm_num)
  have PBad : ∀ k, P (Bad k) ≤ ENNReal.ofReal (A * Real.exp (-(4 * q ^ k))) := by
    intro k
    have one : ∀ n : ℕ, P ({a | ¬ Reg (ω a) (j0 + k + n) (cellOf 0)}
          ∪ {a | ¬ Reg (ω a) (j0 + k + n) (cellOf r)})
        ≤ ENNReal.ofReal (2 * C * Real.exp (-(4 * q ^ k)) * Real.exp (-((n : ℝ) / 4))) := by
      intro n
      have b : C * Real.exp (-(sc (j0 + k + n) ^ 2 / 4))
          ≤ C * Real.exp (-(4 * q ^ k)) * Real.exp (-((n : ℝ) / 4)) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
        have := sc_sq_add (j0 + k) n
        have := scq k
        linarith
      have b0 : 0 ≤ C * Real.exp (-(4 * q ^ k)) * Real.exp (-((n : ℝ) / 4)) := by positivity
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add
        ((hreg _ (by omega) Ω P ω hω _).trans (ENNReal.ofReal_le_ofReal b))
        ((hreg _ (by omega) Ω P ω hω _).trans (ENNReal.ofReal_le_ofReal b))).trans ?_
      rw [← ENNReal.ofReal_add b0 b0]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum one).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (S0.mul_left _),
      tsum_mul_left, ← hZ]
    congr 1
    rw [hA]
    ring
  have qs : Summable fun k : ℕ => A * Real.exp (-(4 * q ^ k)) := by
    refine Summable.mul_left _ (hws.of_nonneg_of_le (fun k => (Real.exp_pos _).le) fun k => ?_)
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num))
  have fin : (∑' k, P (Bad k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum PBad)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) qs]
    exact ENNReal.ofReal_ne_top
  set S : ℕ → Set Ω := fun k => Nat.casesOn k univ Bad with hS
  have Sm : ∀ k, MeasurableSet (S k) := by
    rintro (_ | k)
    exacts [MeasurableSet.univ, Badm k]
  set G : Ω → ℝ≥0∞ := fun a =>
    ∑' k, (S k).indicator (fun _ => ENNReal.ofReal (B ^ 2 * 256 ^ k)) a with hG
  have key : ∀ᵐ a ∂P, ENNReal.ofReal ((routeDist E (ω a ∪ {0, (r : ℂ)}) {0} {(r : ℂ)}
      - routeDist E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ))) ^ 2) ≤ G a := by
    filter_upwards [ae_eventually_notMem fin, hω.ae_generalPosition,
      hω.ae_exists_shortest hE] with a ha hgp hex
    classical
    have ex : ∃ K, a ∉ Bad K := ha.exists
    set K := Nat.find ex with hK
    have hKn : a ∉ Bad K := Nat.find_spec ex
    have hSK : a ∈ S K := by
      cases hKc : K with
      | zero => exact mem_univ _
      | succ n =>
        have := Nat.find_min ex (show n < Nat.find ex by omega)
        exact not_not.1 this
    have hreg' : ∀ i, j0 + K ≤ i → Reg (ω a) i (cellOf 0) ∧ Reg (ω a) i (cellOf r) := by
      intro i hi
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
      simp only [hBad, mem_iUnion, mem_union, mem_setOf_eq, not_exists, not_or, not_not] at hKn
      exact hKn n
    have h := change_le hE (hω.locallyFinite a) hgp hex hr hreg'
    have e : 30 * sa (j0 + K + 6) ^ 4 = B * 16 ^ K := by
      have : sa (j0 + K + 6) = sa (j0 + 6) * 2 ^ K := by
        rw [sa_eq, sa_eq, show j0 + K + 6 = j0 + 6 + K by omega, pow_add _ (j0 + 6)]
        ring
      have p : ((2 : ℝ) ^ K) ^ 4 = 16 ^ K := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [this, hB, mul_pow, p]
      ring
    rw [e] at h
    have sq : (routeDist E (ω a ∪ {0, (r : ℂ)}) {0} {(r : ℂ)}
        - routeDist E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ))) ^ 2 ≤ B ^ 2 * 256 ^ K := by
      have p : ((16 : ℝ) ^ K) ^ 2 = 256 ^ K := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [← sq_abs, ← p, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    refine (ENNReal.ofReal_le_ofReal sq).trans (le_trans ?_ (ENNReal.le_tsum K))
    rw [indicator_of_mem hSK]
  refine (lintegral_mono_ae key).trans ?_
  rw [hG, lintegral_tsum fun k => (measurable_const.indicator (Sm k)).aemeasurable]
  have term : ∀ k, (∫⁻ a, (S k).indicator (fun _ => ENNReal.ofReal (B ^ 2 * 256 ^ k)) a ∂P)
      = ENNReal.ofReal (B ^ 2 * 256 ^ k) * P (S k) := fun k => lintegral_indicator_const (Sm k) _
  rw [tsum_congr term, tsum_eq_zero_add' ENNReal.summable]
  have h0 : ENNReal.ofReal (B ^ 2 * 256 ^ 0) * P (S 0) = ENNReal.ofReal (B ^ 2) := by
    have : S 0 = univ := rfl
    rw [this, measure_univ, mul_one, pow_zero, mul_one]
  have h1 : ∀ k, ENNReal.ofReal (B ^ 2 * 256 ^ (k + 1)) * P (S (k + 1))
      ≤ ENNReal.ofReal (B ^ 2 * A * w k) := by
    intro k
    have : S (k + 1) = Bad k := rfl
    rw [this]
    refine (show _ ≤ ENNReal.ofReal (B ^ 2 * 256 ^ (k + 1))
        * ENNReal.ofReal (A * Real.exp (-(4 * q ^ k))) by gcongr; exact PBad k).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hw]
    ring
  rw [h0]
  refine (add_le_add le_rfl (ENNReal.tsum_le_tsum h1)).trans (le_of_eq ?_)
  have n1 : ∀ k, 0 ≤ B ^ 2 * A * w k := fun k => mul_nonneg (by positivity) (w0 k)
  rw [← ENNReal.ofReal_tsum_of_nonneg n1 (hws.mul_left _),
    ← ENNReal.ofReal_add (sq_nonneg B) (tsum_nonneg n1), tsum_mul_left]
  congr 1
  ring

/-! ### The bounds for the length between `0` and `r` -/

lemma variance_add_le_two {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    variance (fun a => X a + Y a) P ≤ 2 * variance X P + 2 * variance Y P := by
  have hXY : MemLp (fun a => X a + Y a) 2 P := hX.add hY
  have iX : Integrable X P := hX.integrable one_le_two
  have iY : Integrable Y P := hY.integrable one_le_two
  have sX : Integrable (fun a => (X a - ∫ b, X b ∂P) ^ 2) P :=
    (hX.sub (memLp_const _)).integrable_sq
  have sY : Integrable (fun a => (Y a - ∫ b, Y b ∂P) ^ 2) P :=
    (hY.sub (memLp_const _)).integrable_sq
  have sS : Integrable (fun a => (X a + Y a - ∫ b, (X b + Y b) ∂P) ^ 2) P :=
    (hXY.sub (memLp_const _)).integrable_sq
  rw [variance_eq_integral hXY.aemeasurable, variance_eq_integral hX.aemeasurable,
    variance_eq_integral hY.aemeasurable, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (sX.const_mul 2) (sY.const_mul 2)]
  refine integral_mono sS ((sX.const_mul 2).add (sY.const_mul 2)) fun a => ?_
  simp only [integral_add iX iY]
  have := sq_nonneg ((X a - ∫ b, X b ∂P) - (Y a - ∫ b, Y b ∂P))
  nlinarith

/-- **The bounds for the length between the nearest points give those between `0` and `r`.** -/
theorem lengthOrder_added {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ω : Ω → Set ℂ} (hω : IsPoissonProcess P ω)
    {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) {μ : ℝ} (h : LengthBounds P μ E ω) :
    LengthOrder P μ E (fun r a => ω a ∪ {0, (r : ℂ)}) (fun _ _ => {0})
      (fun r _ => {(r : ℂ)}) := by
  obtain ⟨c, C, r₀, hc, hC, h⟩ := h
  obtain ⟨_, _, hm⟩ := Linear.exists_moment_bound
  obtain ⟨M, M0, hM⟩ := exists_added_bound.{u}
  have big : ∀ᶠ r : ℝ in atTop, 4 * M / c ^ 2 ≤ r ^ (2 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 big
  refine ⟨c / 2, 2 * C + 2 * M + 2, max (max r₀ r₁) 1, by positivity, by positivity,
    fun r hr => ?_⟩
  have hr0 : r₀ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr1 : r₁ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have r1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  intro D'
  set D : Ω → ℝ := fun a => routeDist E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) with hD
  set Δ : Ω → ℝ := fun a => D' a - D a with hΔ
  have hDL : MemLp D 2 P := (hm Ω P ω hω E hE r r1).1
  have hRP : Meas.RandomPoints ω := ⟨hω.locallyFinite, hω.measurable_count⟩
  have D'm : Measurable D' :=
    measurable_added hRP (Set.toFinite {(0 : ℂ), (r : ℂ)}) hE (y := 0) (z := (r : ℂ))
  have Δm : AEStronglyMeasurable Δ P :=
    D'm.aestronglyMeasurable.sub hDL.aestronglyMeasurable
  have Δ2 : (∫⁻ a, ENNReal.ofReal (Δ a ^ 2) ∂P) ≤ ENNReal.ofReal M :=
    hM Ω P ω hω E hE r (by linarith)
  have Δi : Integrable (fun a => Δ a ^ 2) P := by
    refine ⟨Δm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
    exact Δ2.trans_lt ENNReal.ofReal_lt_top
  have ΔL : MemLp Δ 2 P := (memLp_two_iff_integrable_sq Δm).2 Δi
  have ΔM : ∫ a, Δ a ^ 2 ∂P ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => sq_nonneg _) Δi.1]
    exact ENNReal.toReal_le_of_le_ofReal M0 Δ2
  have D'e : D' = fun a => D a + Δ a := by
    funext a
    simp [hΔ]
  have D'L : MemLp D' 2 P := by
    rw [D'e]
    exact hDL.add ΔL
  have vΔ : variance Δ P ≤ M := (variance_le_expectation_sq Δm).trans ΔM
  have up := variance_add_le_two hDL ΔL
  have low := variance_add_le_two D'L ΔL.neg
  have e1 : (fun a => D' a + (-Δ) a) = D := by
    funext a
    simp [hΔ]
  rw [e1, variance_neg] at low
  rw [← D'e] at up
  obtain ⟨h1, h2, h3⟩ := h r hr0
  set t : ℝ := r ^ (1 / 3 : ℝ) with ht
  have t1 : 1 ≤ t := Real.one_le_rpow r1 (by norm_num)
  have t2 : r ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [ht, ← Real.rpow_mul_natCast (by linarith : (0 : ℝ) ≤ r)]
    norm_num
  have tM : 4 * M ≤ c ^ 2 * t ^ 2 := by
    have := hr₁ r hr1
    rw [div_le_iff₀ (by positivity), t2] at this
    linarith
  have tt : 1 ≤ t ^ 2 := one_le_pow₀ t1
  have vD0 := variance_nonneg D P
  have vD'0 := variance_nonneg D' P
  have lo : c ^ 2 * t ^ 2 ≤ variance D P := by
    rw [← mul_pow]
    exact (Real.le_sqrt (by positivity) vD0).1 h1
  have hi : variance D P ≤ C ^ 2 * t ^ 2 := by
    rw [← mul_pow]
    exact (Real.sqrt_le_left (by positivity)).1 h2
  have Mt : M ≤ M * t ^ 2 := le_mul_of_one_le_right M0 tt
  refine ⟨D'L, ?_, ?_, ?_⟩
  · refine (Real.le_sqrt (by positivity) vD'0).2 ?_
    have e : (c / 2 * t) ^ 2 = c ^ 2 * t ^ 2 / 4 := by ring
    linarith
  · refine (Real.sqrt_le_left (by positivity)).2 ?_
    have x : 2 * (C ^ 2 * t ^ 2) + 2 * (M * t ^ 2) ≤ ((2 * C + 2 * M + 2) * t) ^ 2 := by
      have y : 2 * C ^ 2 + 2 * M ≤ (2 * C + 2 * M + 2) ^ 2 := by nlinarith
      have z := mul_le_mul_of_nonneg_right y (sq_nonneg t)
      rw [mul_pow]
      linarith
    linarith
  · have iD : Integrable D P := hDL.integrable one_le_two
    have iΔ : Integrable Δ P := ΔL.integrable one_le_two
    have mΔ : |∫ a, Δ a ∂P| ≤ (M + 1) / 2 := by
      have ig : Integrable (fun a => (Δ a ^ 2 + 1) / 2) P :=
        (Δi.add (integrable_const 1)).div_const 2
      have hb : |∫ a, Δ a ∂P| ≤ ∫ a, (Δ a ^ 2 + 1) / 2 ∂P := by
        refine abs_integral_le_integral_abs.trans (integral_mono iΔ.abs ig fun a => ?_)
        have := sq_nonneg (|Δ a| - 1)
        rw [sub_sq, sq_abs] at this
        linarith
      have he : ∫ a, (Δ a ^ 2 + 1) / 2 ∂P = (∫ a, Δ a ^ 2 ∂P + 1) / 2 := by
        rw [integral_div, integral_add Δi (integrable_const 1), integral_const]
        simp
      linarith
    have e : ∫ a, D' a ∂P = ∫ a, D a ∂P + ∫ a, Δ a ∂P := by
      rw [D'e]
      exact integral_add iD iΔ
    rw [e]
    have a := abs_add_le ((∫ a, D a ∂P) - μ * r) (∫ a, Δ a ∂P)
    have e' : (∫ a, D a ∂P) + (∫ a, Δ a ∂P) - μ * r
        = ((∫ a, D a ∂P) - μ * r) + ∫ a, Δ a ∂P := by ring
    rw [e']
    have x : (M + 1) / 2 ≤ (M + 2) * t := by
      have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ M + 2 by linarith)
      linarith
    have y : (2 * C + 2 * M + 2) * t = C * t + (M + 2) * t + (C + M) * t := by ring
    have z : 0 ≤ (C + M) * t := mul_nonneg (by linarith) (by linarith)
    linarith

/-! ### The wandering with the two points added -/

/-- All scales from some index on are regular around `0` and around `r`, except with small
probability, uniformly in `r`. -/
lemma exists_regular_tail : ∃ j0 : ℕ, ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ (Ω : Type u)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
    IsPoissonProcess P ω → ∀ r : ℝ,
    P {a | ¬ ∀ i, j0 + K ≤ i → Reg (ω a) i (cellOf 0) ∧ Reg (ω a) i (cellOf r)}
      ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, j0, hreg⟩ := exists_reg_bound.{u}
  have S0 : Summable fun n : ℕ => Real.exp (-((n : ℝ) / 4)) := by
    have : (fun n : ℕ => Real.exp (-((n : ℝ) / 4))) = fun n : ℕ => Real.exp (-(1 / 4)) ^ n := by
      funext n
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [this]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))
  set Z : ℝ := ∑' n : ℕ, Real.exp (-((n : ℝ) / 4)) with hZ
  have Z0 : 0 ≤ Z := tsum_nonneg fun _ => (Real.exp_pos _).le
  set A : ℝ := 2 * C * Z with hA
  set q : ℝ := (2 : ℝ) ^ (1 / 5 : ℝ) with hq
  have q1 : 1 < q := Real.one_lt_rpow one_lt_two (by norm_num)
  refine ⟨j0, fun ε hε => ?_⟩
  have lim : Tendsto (fun k : ℕ => A * Real.exp (-(4 * q ^ k))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (-4 : ℝ) * q ^ k) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt q1)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul A
    rw [mul_zero] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, neg_mul]
  obtain ⟨K, hK⟩ := (lim.eventually_le_const hε).exists
  refine ⟨K, fun Ω _ P _ ω hω r => ?_⟩
  have scq : 4 * q ^ K ≤ sc (j0 + K) ^ 2 / 4 := by
    have e : sc (j0 + K) ^ 2 / 4 = 4 * q ^ (j0 + K) := by
      have : ((2 : ℝ) ^ (((j0 + K : ℕ) : ℝ) / 10)) ^ 2 = q ^ (j0 + K) := by
        rw [← Real.rpow_mul_natCast zero_le_two, hq, ← Real.rpow_mul_natCast zero_le_two]
        congr 1
        push_cast
        ring
      unfold sc
      rw [mul_pow, this]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1.le (by omega)) (by norm_num)
  have one : ∀ n : ℕ, P ({a | ¬ Reg (ω a) (j0 + K + n) (cellOf 0)}
        ∪ {a | ¬ Reg (ω a) (j0 + K + n) (cellOf r)})
      ≤ ENNReal.ofReal (2 * C * Real.exp (-(4 * q ^ K)) * Real.exp (-((n : ℝ) / 4))) := by
    intro n
    have b : C * Real.exp (-(sc (j0 + K + n) ^ 2 / 4))
        ≤ C * Real.exp (-(4 * q ^ K)) * Real.exp (-((n : ℝ) / 4)) := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
      have := sc_sq_add (j0 + K) n
      linarith
    have b0 : 0 ≤ C * Real.exp (-(4 * q ^ K)) * Real.exp (-((n : ℝ) / 4)) := by positivity
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add
      ((hreg _ (by omega) Ω P ω hω _).trans (ENNReal.ofReal_le_ofReal b))
      ((hreg _ (by omega) Ω P ω hω _).trans (ENNReal.ofReal_le_ofReal b))).trans ?_
    rw [← ENNReal.ofReal_add b0 b0]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have sub : {a | ¬ ∀ i, j0 + K ≤ i → Reg (ω a) i (cellOf 0) ∧ Reg (ω a) i (cellOf r)}
      ⊆ ⋃ n : ℕ, ({a | ¬ Reg (ω a) (j0 + K + n) (cellOf 0)}
        ∪ {a | ¬ Reg (ω a) (j0 + K + n) (cellOf r)}) := by
    intro a ha
    by_contra h
    refine ha fun i hi => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [mem_iUnion, mem_union, mem_setOf_eq, not_exists, not_or, not_not] at h
    exact h n
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum one).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (S0.mul_left _),
    tsum_mul_left, ← hZ]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hK)
  rw [hA]
  ring

/-- The wandering of all almost shortest routes between the points nearest to `0` and `r`:
with high probability a route which is longer than a shortest one by at most a constant strays
neither much less nor much more than `r ^ (2/3)`. -/
def WanderingNear {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set ℂ → ℂ → ℂ → Prop) (ω : Ω → Set ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ L : ℝ, 0 ≤ L → ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ r ≥ r₀,
    P {a | ∃ l, Connects E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) l ∧
        pathLength l ≤ routeDist E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) + L ∧
        ¬ (c * r ^ (2 / 3 : ℝ) ≤ wandering l ∧ wandering l ≤ C * r ^ (2 / 3 : ℝ))}
      ≤ ENNReal.ofReal ε

theorem wanderingOrder_nearest {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → Set ℂ} {E : Set ℂ → ℂ → ℂ → Prop} (h : WanderingNear P E ω) :
    WanderingOrder P E (fun _ a => ω a) (fun _ a => nearest (ω a) 0)
      (fun r a => nearest (ω a) (r : ℂ)) := by
  intro ε hε
  obtain ⟨c, C, r₀, hc, hC, h⟩ := h ε hε 0 le_rfl
  refine ⟨c, C, r₀, hc, hC, fun r hr => (measure_mono ?_).trans (h r hr)⟩
  rintro a ⟨l, h1, h2, h3⟩
  exact ⟨l, h1, by rw [add_zero]; exact h2.le, h3⟩

/-- **The wandering of almost shortest routes between the nearest points gives the wandering of
shortest routes between the two added points.** -/
theorem wanderingOrder_added {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ω : Ω → Set ℂ} (hω : IsPoissonProcess P ω)
    {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) (h : WanderingNear P E ω) :
    WanderingOrder P E (fun r a => ω a ∪ {0, (r : ℂ)}) (fun _ _ => {0})
      (fun r _ => {(r : ℂ)}) := by
  intro ε hε
  obtain ⟨j0, htail⟩ := exists_regular_tail.{u}
  obtain ⟨K, hK⟩ := htail (ε / 2) (by linarith)
  set J : ℕ := j0 + K with hJ
  set L : ℝ := 60 * sa (J + 6) ^ 4 with hL
  have L0 : 0 ≤ L := by
    have := one_le_sa (J + 6)
    positivity
  obtain ⟨c, C, r₀, hc, hC, h⟩ := h (ε / 2) (by linarith) L L0
  have big : ∀ᶠ r : ℝ in atTop, 4 * L / c ≤ r ^ (2 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 big
  refine ⟨c / 2, C + c, max (max r₀ r₁) (max (8 * sa J) 1), by positivity, by positivity,
    fun r hr => ?_⟩
  have hr0 : r₀ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr1 : r₁ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hr8 : 8 * sa J ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have r1 : 1 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  have r0 : (0 : ℝ) < r := by linarith
  set t : ℝ := r ^ (2 / 3 : ℝ) with ht
  have t0 : 0 < t := Real.rpow_pos_of_pos r0 _
  have Lt : 4 * L ≤ c * t := by
    have := hr₁ r hr1
    rw [div_le_iff₀ hc] at this
    linarith
  set Irr : Set Ω :=
    {a | ¬ ∀ i, J ≤ i → Reg (ω a) i (cellOf 0) ∧ Reg (ω a) i (cellOf r)} with hIrr
  set Far : Set Ω :=
    {a | ∃ l, Connects E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) l ∧
      pathLength l ≤ routeDist E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) + L ∧
      ¬ (c * t ≤ wandering l ∧ wandering l ≤ C * t)} with hFar
  have main : P (Irr ∪ Far) ≤ ENNReal.ofReal ε := by
    refine (measure_union_le _ _).trans ((add_le_add (hK Ω P ω hω r) (h r hr0)).trans ?_)
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  refine le_trans (measure_mono_ae ?_) main
  filter_upwards [hω.ae_generalPosition, hω.ae_exists_shortest hE] with a hgp hex
  rintro ⟨g, gc, ge, bad⟩
  by_cases hI : a ∈ Irr
  · exact Or.inl hI
  refine Or.inr ?_
  have hreg : ∀ i, J ≤ i → Reg (ω a) i (cellOf 0) ∧ Reg (ω a) i (cellOf r) := not_not.1 hI
  obtain ⟨l, l1, l2, l3⟩ := wander_change hE (hω.locallyFinite a) hgp hex r0.le hreg hr8 gc ge
  rw [← hL] at l2 l3
  refine ⟨l, l1, l2, fun hl => bad ?_⟩
  obtain ⟨w1, w2⟩ := abs_le.1 l3
  have p : 0 < c * t := mul_pos hc t0
  have e1 : c / 2 * t = c * t / 2 := by ring
  have e2 : (C + c) * t = C * t + c * t := by ring
  constructor
  · linarith [hl.1]
  · linarith [hl.2]

/-- What remains open concerns only the points nearest to `0` and `r`: the bounds for the
length and the wandering of almost shortest routes give all of `OpenBounds`. -/
theorem openBounds_of_nearest
    (h : ∀ E : Set ℂ → ℂ → ℂ → Prop, IsNetworkRule E → ∀ μ : ℝ, 1 < μ →
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω →
          Filter.Tendsto (fun r => Rate.f P ω E r / r) Filter.atTop (nhds μ)) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → LengthBounds P μ E ω ∧ WanderingNear P E ω) :
    OpenBounds.{u} := by
  intro E hE μ hμ hrate Ω _ P _ ω hω
  obtain ⟨h1, h2⟩ := h E hE μ hμ hrate Ω P ω hω
  exact ⟨⟨h1, wanderingOrder_nearest h2⟩, lengthOrder_added hω hE h1,
    wanderingOrder_added hω hE h2⟩

end Added
end ProximityRoutesKPZ
