/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Irregular
public import ProximityRoutesKPZ.Rate

/-!
# The map cut along two lines (section 6 of chapter 1)

The strip `0 ≤ re ≤ n` holds the part of the network inside it, and its two boundary lines are roads
as well. The cost of a road of the network is its length divided by `μ`, the cost along a face is
`K` per unit length.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace ProximityRoutesKPZ
namespace Cut

/-- The data of a cut map: the network rule, the points, the width and the two prices. -/
structure Map where
  E : Set ℂ → ℂ → ℂ → Prop
  V : Set ℂ
  n : ℝ
  μ : ℝ
  K : ℝ

variable (M : Map)

/-- The strip. -/
def strip : Set ℂ := {p | 0 ≤ p.re ∧ p.re ≤ M.n}

/-- Two points on one edge of the network. -/
def OnEdge (p q : ℂ) : Prop :=
  ∃ a b, a ∈ M.V ∧ b ∈ M.V ∧ M.E M.V a b ∧ p ∈ segment ℝ a b ∧ q ∈ segment ℝ a b

/-- Two points on one face. -/
def OnFace (p q : ℂ) : Prop := p.re = q.re ∧ (p.re = 0 ∨ p.re = M.n)

/-- A step of the cut map. -/
def Step (p q : ℂ) : Prop := p ∈ strip M ∧ q ∈ strip M ∧ (OnEdge M p q ∨ OnFace M p q)

open Classical in
/-- The cost of a step. -/
noncomputable def stepCost (p q : ℂ) : ℝ := if OnEdge M p q then dist p q / M.μ else M.K * dist p q

/-- The cost of a walk. -/
noncomputable def cost : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => stepCost M a b + cost (b :: l)

/-- A walk of the cut map from `x` to `y`. -/
structure Walk (x y : ℂ) (l : List ℂ) : Prop where
  chain : l.IsChain (Step M)
  head : l.head? = some x
  last : l.getLast? = some y

/-- The smallest cost of a walk. -/
noncomputable def d (x y : ℂ) : ℝ := sInf (cost M '' {l | Walk M x y l})

/-- There is a walk. -/
def Joined (x y : ℂ) : Prop := ∃ l, Walk M x y l

/-- The prices are sensible. -/
structure Valid : Prop where
  one_le_μ : 1 ≤ M.μ
  one_le_K : 1 ≤ M.K
  n_nonneg : 0 ≤ M.n

variable {M}

lemma stepCost_nonneg (h : Valid M) (p q : ℂ) : 0 ≤ stepCost M p q := by
  unfold stepCost
  split
  · exact div_nonneg dist_nonneg (le_trans zero_le_one h.one_le_μ)
  · exact mul_nonneg (le_trans zero_le_one h.one_le_K) dist_nonneg

/-- A step costs at least the distance divided by `μ`. -/
lemma le_stepCost (h : Valid M) (p q : ℂ) : dist p q / M.μ ≤ stepCost M p q := by
  unfold stepCost
  split
  · exact le_rfl
  · have h1 : dist p q / M.μ ≤ dist p q := div_le_self dist_nonneg h.one_le_μ
    exact h1.trans (le_mul_of_one_le_left dist_nonneg h.one_le_K)

lemma stepCost_le (h : Valid M) (p q : ℂ) : stepCost M p q ≤ M.K * dist p q := by
  unfold stepCost
  split
  · have h1 : dist p q / M.μ ≤ dist p q := div_le_self dist_nonneg h.one_le_μ
    exact h1.trans (le_mul_of_one_le_left dist_nonneg h.one_le_K)
  · exact le_rfl

lemma cost_nonneg (h : Valid M) : ∀ l, 0 ≤ cost M l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => add_nonneg (stepCost_nonneg h a b) (cost_nonneg h (b :: l))

lemma bddBelow_cost (h : Valid M) (x y : ℂ) : BddBelow (cost M '' {l | Walk M x y l}) :=
  ⟨0, by rintro _ ⟨l, -, rfl⟩; exact cost_nonneg h l⟩

lemma d_nonneg (h : Valid M) (x y : ℂ) : 0 ≤ d M x y :=
  Real.sInf_nonneg (by rintro _ ⟨l, -, rfl⟩; exact cost_nonneg h l)

lemma d_le_cost (h : Valid M) {x y : ℂ} {l : List ℂ} (hl : Walk M x y l) : d M x y ≤ cost M l :=
  csInf_le (bddBelow_cost h x y) ⟨l, hl, rfl⟩

lemma le_d {x y : ℂ} (hj : Joined M x y) {c : ℝ} (hc : ∀ l, Walk M x y l → c ≤ cost M l) :
    c ≤ d M x y := by
  obtain ⟨l, hl⟩ := hj
  exact le_csInf ⟨_, l, hl, rfl⟩ (by rintro _ ⟨m, hm, rfl⟩; exact hc m hm)

/-- **The cost is at least the distance divided by `μ`.** -/
lemma dist_le_cost (h : Valid M) : ∀ (l : List ℂ) (x y : ℂ), l.head? = some x →
    l.getLast? = some y → dist x y / M.μ ≤ cost M l
  | [], _, _, hx, _ => by simp at hx
  | [a], x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
    simp [← hx, ← hy, cost]
  | a :: b :: l, x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    have ih := dist_le_cost h (b :: l) b y rfl (by simpa using hy)
    have h1 := le_stepCost h a b
    have μ0 : 0 ≤ M.μ := le_trans zero_le_one h.one_le_μ
    have t := div_le_div_of_nonneg_right (dist_triangle a b y) μ0
    rw [add_div] at t
    simp only [cost]
    linarith

lemma dist_le_d (h : Valid M) {x y : ℂ} (hj : Joined M x y) : dist x y / M.μ ≤ d M x y :=
  le_d hj fun l hl => dist_le_cost h l x y hl.head hl.last

lemma cost_concat : ∀ (l : List ℂ) (x y : ℂ), l.getLast? = some x →
    cost M (l ++ [y]) = cost M l + stepCost M x y
  | [], _, _, h => by simp at h
  | [a], x, y, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp [cost, h]
  | a :: b :: l, x, y, h => by
    have := cost_concat (b :: l) x y (by simpa using h)
    simp only [List.cons_append, cost] at this ⊢
    rw [this]
    ring

lemma cost_append : ∀ (l m : List ℂ) (x : ℂ), l.getLast? = some x →
    cost M (l ++ m) = cost M l + cost M (x :: m)
  | [], _, _, h => by simp at h
  | [a], m, x, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp [cost, h]
  | a :: b :: l, m, x, h => by
    have := cost_append (b :: l) m x (by simpa using h)
    simp only [List.cons_append, cost] at this ⊢
    rw [this]
    ring

/-- Walks can be put one after the other. -/
lemma Walk.trans {x y z : ℂ} {l m : List ℂ} (hl : Walk M x y l) (hm : Walk M y z m) :
    Walk M x z (l ++ m.tail) ∧ cost M (l ++ m.tail) = cost M l + cost M m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = y :: r := by
    rcases m with _ | ⟨a, r⟩
    · exact absurd hm.head (by simp)
    · have := hm.head
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨r, by rw [this]⟩
  have hl0 : l ≠ [] := fun e => by simpa [e] using hl.head
  have c2 := List.isChain_cons.1 hm.chain
  refine ⟨⟨List.isChain_append.2 ⟨hl.chain, c2.2, fun a ha b hb => ?_⟩, ?_, ?_⟩,
    cost_append l r y hl.last⟩
  · rw [hl.last] at ha
    cases ha
    exact c2.1 b hb
  · rw [List.head?_append_of_ne_nil _ hl0, hl.head]
  · have := hm.last
    cases r with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at this
      simp [hl.last, this]
    | cons b r =>
      rw [List.getLast?_cons_cons] at this
      rw [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), this]

lemma Joined.trans {x y z : ℂ} (h1 : Joined M x y) (h2 : Joined M y z) : Joined M x z := by
  obtain ⟨l, hl⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨_, (hl.trans hm).1⟩

lemma d_triangle (h : Valid M) {x y z : ℂ} (h1 : Joined M x y) (h2 : Joined M y z) :
    d M x z ≤ d M x y + d M y z := by
  have key : ∀ l, Walk M x y l → d M x z - cost M l ≤ d M y z := by
    intro l hl
    refine le_d h2 fun m hm => ?_
    obtain ⟨w, c⟩ := hl.trans hm
    have := d_le_cost h w
    linarith
  have : d M x z - d M y z ≤ d M x y := by
    refine le_d h1 fun l hl => ?_
    linarith [key l hl]
  linarith

lemma Step.symm {p q : ℂ} (h : Step M p q) : Step M q p := by
  refine ⟨h.2.1, h.1, h.2.2.imp ?_ ?_⟩
  · rintro ⟨a, b, ha, hb, e, hp, hq⟩
    exact ⟨a, b, ha, hb, e, hq, hp⟩
  · rintro ⟨e, h⟩
    exact ⟨e.symm, e ▸ h⟩

lemma onEdge_comm (p q : ℂ) : OnEdge M p q ↔ OnEdge M q p := by
  constructor <;>
  · rintro ⟨a, b, ha, hb, e, hp, hq⟩
    exact ⟨a, b, ha, hb, e, hq, hp⟩

lemma stepCost_comm (p q : ℂ) : stepCost M p q = stepCost M q p := by
  unfold stepCost
  rw [dist_comm]
  by_cases h : OnEdge M p q
  · rw [if_pos h, if_pos ((onEdge_comm p q).1 h)]
  · rw [if_neg h, if_neg fun h' => h ((onEdge_comm q p).1 h')]

lemma cost_reverse : ∀ l : List ℂ, cost M l.reverse = cost M l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have h := cost_reverse (b :: l)
    rw [List.reverse_cons, cost_concat _ b a (by simp), h]
    simp only [cost, stepCost_comm a b]
    ring

lemma Walk.reverse {x y : ℂ} {l : List ℂ} (h : Walk M x y l) : Walk M y x l.reverse := by
  refine ⟨?_, by rw [List.head?_reverse]; exact h.last, by rw [List.getLast?_reverse]; exact h.head⟩
  rw [List.isChain_reverse]
  exact h.chain.imp fun _ _ e => e.symm

lemma Joined.symm {x y : ℂ} (h : Joined M x y) : Joined M y x := by
  obtain ⟨l, hl⟩ := h
  exact ⟨_, hl.reverse⟩

lemma d_comm (x y : ℂ) : d M x y = d M y x := by
  have sub : ∀ x y, cost M '' {l | Walk M x y l} ⊆ cost M '' {l | Walk M y x l} := by
    rintro x y _ ⟨l, hl, rfl⟩
    exact ⟨l.reverse, hl.reverse, cost_reverse l⟩
  unfold d
  rw [Subset.antisymm (sub x y) (sub y x)]

/-! ### Clamping into the strip -/

variable (M) in
/-- The nearest point of the strip. -/
noncomputable def clamp (p : ℂ) : ℂ := ⟨max 0 (min M.n p.re), p.im⟩

lemma clamp_mem (h : Valid M) (p : ℂ) : clamp M p ∈ strip M :=
  ⟨le_max_left _ _, max_le h.n_nonneg (min_le_left _ _)⟩

lemma clamp_of_mem {p : ℂ} (hp : p ∈ strip M) : clamp M p = p := by
  refine Complex.ext ?_ rfl
  change max 0 (min M.n p.re) = p.re
  rw [min_eq_right hp.2, max_eq_right hp.1]

lemma dist_clamp_le (p q : ℂ) : dist (clamp M p) (clamp M q) ≤ dist p q := by
  have h : |max 0 (min M.n p.re) - max 0 (min M.n q.re)| ≤ |p.re - q.re| := by
    have h1 : |max 0 (min M.n p.re) - max 0 (min M.n q.re)| ≤ |min M.n p.re - min M.n q.re| := by
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    refine h1.trans ((abs_min_sub_min_le_max M.n p.re M.n q.re).trans ?_)
    simp
  rw [dist_eq_norm, dist_eq_norm, Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, clamp, Complex.sub_re, Complex.sub_im]
  have := mul_self_le_mul_self (abs_nonneg _) h
  rw [abs_mul_abs_self, abs_mul_abs_self] at this
  linarith

/-- The walk of one step. -/
lemma walk_step {p q : ℂ} (h : Step M p q) : Walk M p q [p, q] :=
  ⟨List.isChain_pair.2 h, rfl, rfl⟩

/-- What one step gives. -/
def Cheap (M : Map) (x y : ℂ) (c : ℝ) : Prop := Joined M x y ∧ d M x y ≤ c

lemma Cheap.of_step (h : Valid M) {p q : ℂ} (s : Step M p q) : Cheap M p q (M.K * dist p q) := by
  refine ⟨⟨_, walk_step s⟩, (d_le_cost h (walk_step s)).trans ?_⟩
  simp only [cost, add_zero]
  exact stepCost_le h p q

lemma Cheap.trans (h : Valid M) {x y z : ℂ} {a b : ℝ} (h1 : Cheap M x y a) (h2 : Cheap M y z b) :
    Cheap M x z (a + b) :=
  ⟨h1.1.trans h2.1, (d_triangle h h1.1 h2.1).trans (add_le_add h1.2 h2.2)⟩

lemma Cheap.symm {x y : ℂ} {c : ℝ} (h : Cheap M x y c) : Cheap M y x c :=
  ⟨h.1.symm, d_comm x y ▸ h.2⟩

lemma Cheap.mono {x y : ℂ} {a b : ℝ} (h : Cheap M x y a) (hab : a ≤ b) : Cheap M x y b :=
  ⟨h.1, h.2.trans hab⟩

/-- A part of an edge on one side of the left face, or of the right one, or inside. -/
lemma cheap_one_side (h : Valid M) {p q : ℂ} (e : OnEdge M p q)
    (side : (p.re ≤ 0 ∧ q.re ≤ 0) ∨ (M.n ≤ p.re ∧ M.n ≤ q.re) ∨ (p ∈ strip M ∧ q ∈ strip M)) :
    Cheap M (clamp M p) (clamp M q) (M.K * dist p q) := by
  have K0 : 0 ≤ M.K := le_trans zero_le_one h.one_le_K
  rcases side with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have re : ∀ r : ℂ, r.re ≤ 0 → (clamp M r).re = 0 := fun r hr =>
      max_eq_left ((min_le_right _ _).trans hr)
    refine (Cheap.of_step h ⟨clamp_mem h p, clamp_mem h q, Or.inr ⟨?_, Or.inl (re p hp)⟩⟩).mono
      (mul_le_mul_of_nonneg_left (dist_clamp_le p q) K0)
    rw [re p hp, re q hq]
  · have re : ∀ r : ℂ, M.n ≤ r.re → (clamp M r).re = M.n := fun r hr => by
      change max 0 (min M.n r.re) = M.n
      rw [min_eq_left hr, max_eq_right h.n_nonneg]
    refine (Cheap.of_step h ⟨clamp_mem h p, clamp_mem h q, Or.inr ⟨?_, Or.inr (re p hp)⟩⟩).mono
      (mul_le_mul_of_nonneg_left (dist_clamp_le p q) K0)
    rw [re p hp, re q hq]
  · rw [clamp_of_mem hp, clamp_of_mem hq]
    exact Cheap.of_step h ⟨hp, hq, Or.inl e⟩

/-- A part of an edge which does not cross a given vertical line can be cut where it crosses. -/
lemma exists_cross {p q : ℂ} {t : ℝ} (h1 : p.re ≤ t) (h2 : t ≤ q.re) :
    ∃ r ∈ segment ℝ p q, r.re = t ∧ dist p r + dist r q = dist p q := by
  have hcont : Continuous fun θ : ℝ => (AffineMap.lineMap p q θ : ℂ).re :=
    Complex.continuous_re.comp AffineMap.lineMap_continuous
  obtain ⟨θ, hθ, e⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show t ∈ Icc _ _ by
      simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
      exact ⟨h1, h2⟩)
  have m : (AffineMap.lineMap p q θ : ℂ) ∈ segment ℝ p q := by
    rw [segment_eq_image_lineMap]
    exact ⟨θ, hθ, rfl⟩
  exact ⟨_, m, e, dist_add_dist_of_mem_segment m⟩

lemma OnEdge.sub {p q r : ℂ} (e : OnEdge M p q) (hr : r ∈ segment ℝ p q) :
    OnEdge M p r ∧ OnEdge M r q := by
  obtain ⟨a, b, ha, hb, e, hp, hq⟩ := e
  have := (convex_segment a b).segment_subset hp hq hr
  exact ⟨⟨a, b, ha, hb, e, hp, this⟩, ⟨a, b, ha, hb, e, this, hq⟩⟩

/-- **A part of an edge, clamped into the strip, costs at most `K` times its length.** -/
lemma cheap_clamp (h : Valid M) {p q : ℂ} (e : OnEdge M p q) :
    Cheap M (clamp M p) (clamp M q) (M.K * dist p q) := by
  have K0 : 0 ≤ M.K := le_trans zero_le_one h.one_le_K
  have join : ∀ {p q r : ℂ}, dist p r + dist r q = dist p q →
      Cheap M (clamp M p) (clamp M r) (M.K * dist p r) →
      Cheap M (clamp M r) (clamp M q) (M.K * dist r q) →
      Cheap M (clamp M p) (clamp M q) (M.K * dist p q) := by
    intro p q r s c1 c2
    have := c1.trans h c2
    rwa [← mul_add, s] at this
  -- parts which do not cross the left face
  have right : ∀ p q : ℂ, OnEdge M p q → p.re ≤ q.re → 0 ≤ p.re →
      Cheap M (clamp M p) (clamp M q) (M.K * dist p q) := by
    intro p q e hpq hp
    rcases le_total q.re M.n with hq | hq
    · exact cheap_one_side h e (Or.inr (Or.inr ⟨⟨hp, hpq.trans hq⟩, ⟨hp.trans hpq, hq⟩⟩))
    rcases le_total M.n p.re with hp' | hp'
    · exact cheap_one_side h e (Or.inr (Or.inl ⟨hp', hq⟩))
    obtain ⟨r, hr, re, s⟩ := exists_cross hp' hq
    obtain ⟨e1, e2⟩ := e.sub hr
    refine join s (cheap_one_side h e1 (Or.inr (Or.inr ⟨⟨hp, hp'⟩, ?_⟩)))
      (cheap_one_side h e2 (Or.inr (Or.inl ⟨re.ge, hq⟩)))
    exact ⟨re ▸ h.n_nonneg, re.le⟩
  have all : ∀ p q : ℂ, OnEdge M p q → p.re ≤ q.re →
      Cheap M (clamp M p) (clamp M q) (M.K * dist p q) := by
    intro p q e hpq
    rcases le_total 0 p.re with hp | hp
    · exact right p q e hpq hp
    rcases le_total q.re 0 with hq | hq
    · exact cheap_one_side h e (Or.inl ⟨hp, hq⟩)
    obtain ⟨r, hr, re, s⟩ := exists_cross hp hq
    obtain ⟨e1, e2⟩ := e.sub hr
    exact join s (cheap_one_side h e1 (Or.inl ⟨hp, re.le⟩))
      (right r q e2 (re.le.trans hq) re.ge)
  rcases le_total p.re q.re with hpq | hpq
  · exact all p q e hpq
  · have := (all q p ((onEdge_comm p q).1 e) hpq).symm
    rwa [dist_comm] at this

/-- **A walk of the network, clamped into the strip, costs at most `K` times its length.** -/
lemma cheap_walk (h : Valid M) : ∀ (l : List ℂ) (x y : ℂ), l.IsChain (OnEdge M) →
    l.head? = some x → l.getLast? = some y → clamp M x ∈ strip M →
    (∀ v ∈ l, ∃ w, OnEdge M v w) → Cheap M (clamp M x) (clamp M y) (M.K * pathLength l)
  | [], x, _, _, hx, _, _, _ => by simp at hx
  | [a], x, y, _, hx, hy, _, hv => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
    subst hx hy
    obtain ⟨w, a', b, ha, hb, e, h1, -⟩ := hv a (by simp)
    have := cheap_clamp h (p := a) (q := a) ⟨a', b, ha, hb, e, h1, h1⟩
    simpa [pathLength] using this
  | a :: b :: l, x, y, hc, hx, hy, _, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hc
    have c1 := cheap_clamp h hc.1
    have c2 := cheap_walk h (b :: l) b y hc.2 rfl (by simpa using hy) (clamp_mem h b)
      fun v hv' => hv v (List.mem_cons_of_mem _ hv')
    have := c1.trans h c2
    rwa [← mul_add] at this

end Cut
end ProximityRoutesKPZ
