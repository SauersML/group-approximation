/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Planarity
public import ProximityRoutesKPZ.Geometry

/-!
# Winding of polygons, in place of the theorem of Jordan

The written proof uses simple closed paths in the plane and their insides. Here a closed walk need
not be simple: a point is *inside* when the walk turns around it. The turning is the sum of the
angles under which the steps are seen. It is a multiple of `2 π`, it does not change on connected
sets which avoid the walk, and it vanishes for points outside a disc which holds the walk.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open scoped Real

namespace ProximityRoutesKPZ
namespace Winding

/-- The angle by which the walk `l` turns as seen from `x`. -/
noncomputable def turn (x : ℂ) : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => Complex.arg ((b - x) / (a - x)) + turn x (b :: l)

/-- No step of the walk passes through `x`. -/
def Avoids (x : ℂ) (l : List ℂ) : Prop := l.IsChain fun a b => x ∉ segment ℝ a b

lemma avoids_cons_cons {x a b : ℂ} {l : List ℂ} :
    Avoids x (a :: b :: l) ↔ x ∉ segment ℝ a b ∧ Avoids x (b :: l) :=
  List.isChain_cons_cons

lemma ne_of_notMem_segment {x a b : ℂ} (h : x ∉ segment ℝ a b) : a ≠ x ∧ b ≠ x :=
  ⟨fun e => h (e ▸ left_mem_segment ℝ a b), fun e => h (e ▸ right_mem_segment ℝ a b)⟩

lemma ratio_mem_slitPlane {x a b : ℂ} (h : x ∉ segment ℝ a b) :
    (b - x) / (a - x) ∈ Complex.slitPlane := by
  obtain ⟨ha, hb⟩ := ne_of_notMem_segment h
  have ha' : a - x ≠ 0 := sub_ne_zero.2 ha
  by_contra hs
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, ne_eq, not_not] at hs
  set z := (b - x) / (a - x) with hz
  set t := z.re with ht
  have hzt : z = (t : ℂ) := Complex.ext (by simp [ht]) (by simp [hs.2])
  have hbx : b - x = (t : ℂ) * (a - x) := by
    rw [← hzt, hz, div_mul_cancel₀ _ ha']
  have h1 : (0 : ℝ) < 1 - t := by linarith [hs.1]
  refine h ⟨-t / (1 - t), 1 / (1 - t), div_nonneg (by linarith [hs.1]) h1.le,
    div_nonneg zero_le_one h1.le, by field_simp; ring, ?_⟩
  have h1' : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have key : ((-t : ℝ) : ℂ) * a + b = ((1 - t : ℝ) : ℂ) * x := by
    push_cast
    linear_combination hbx
  rw [Complex.real_smul, Complex.real_smul]
  push_cast at key h1' ⊢
  field_simp
  linear_combination key

lemma exp_turn (x : ℂ) : ∀ (l : List ℂ) (a b : ℂ), Avoids x l → l.head? = some a →
    l.getLast? = some b → a ≠ x →
    (b - x) * (‖a - x‖ : ℂ) = Complex.exp (turn x l * Complex.I) * (a - x) * (‖b - x‖ : ℂ)
  | [], a, b, _, h, _, _ => by simp at h
  | [c], a, b, _, h, h', _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h h'
    subst h h'
    simp [turn, mul_comm]
  | c :: d :: l, a, b, hav, h, h', ha => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [avoids_cons_cons] at hav
    obtain ⟨hc, hd⟩ := ne_of_notMem_segment hav.1
    have ih := exp_turn x (d :: l) d b hav.2 rfl (by simpa using h') hd
    have hc' : c - x ≠ 0 := sub_ne_zero.2 hc
    have hcn : (‖c - x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hc')
    have hdn : (‖d - x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 (sub_ne_zero.2 hd))
    set z := (d - x) / (c - x) with hz
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    have hzn : (‖z‖ : ℂ) = (‖d - x‖ : ℂ) / (‖c - x‖ : ℂ) := by
      rw [hz, norm_div]
      push_cast
      rfl
    have step : (d - x) * (‖c - x‖ : ℂ)
        = Complex.exp (z.arg * Complex.I) * (c - x) * (‖d - x‖ : ℂ) := by
      have e : d - x = z * (c - x) := by rw [hz, div_mul_cancel₀ _ hc']
      rw [hzn] at hpolar
      conv_lhs => rw [e, ← hpolar]
      field_simp
    have e : turn x (c :: d :: l) = z.arg + turn x (d :: l) := rfl
    rw [e, Complex.ofReal_add, add_mul, Complex.exp_add]
    refine mul_right_cancel₀ hdn ?_
    linear_combination (‖c - x‖ : ℂ) * ih +
      Complex.exp (turn x (d :: l) * Complex.I) * (‖b - x‖ : ℂ) * step

/-- A closed walk turns by a multiple of `2 π`. -/
lemma turn_closed {x a : ℂ} {l : List ℂ} (h : Avoids x l) (h1 : l.head? = some a)
    (h2 : l.getLast? = some a) (ha : a ≠ x) : ∃ n : ℤ, turn x l = n * (2 * π) := by
  have key := exp_turn x l a a h h1 h2 ha
  have ha' : a - x ≠ 0 := sub_ne_zero.2 ha
  have hn : (‖a - x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 ha')
  have : Complex.exp (turn x l * Complex.I) = 1 := by
    refine mul_right_cancel₀ (mul_ne_zero ha' hn) ?_
    linear_combination -key
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 this
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

lemma continuousOn_turn (S : Set ℂ) : ∀ l : List ℂ, (∀ x ∈ S, Avoids x l) →
    ContinuousOn (fun x => turn x l) S
  | [], _ => continuousOn_const
  | [_], _ => continuousOn_const
  | a :: b :: l, h => by
    have ih := continuousOn_turn S (b :: l) fun x hx => (avoids_cons_cons.1 (h x hx)).2
    refine ContinuousOn.add (fun x hx => ?_) ih
    have hx' := (avoids_cons_cons.1 (h x hx)).1
    have ha : a - x ≠ 0 := sub_ne_zero.2 (ne_of_notMem_segment hx').1
    have c : ContinuousAt (fun x : ℂ => (b - x) / (a - x)) x :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) ha
    exact (ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (ratio_mem_slitPlane hx')) c).continuousWithinAt

/-- The turning of a closed walk is the same on a connected set which avoids it. -/
lemma turn_eq_of_preconnected {S : Set ℂ} (hS : IsPreconnected S) {l : List ℂ} {a : ℂ}
    (h1 : l.head? = some a) (h2 : l.getLast? = some a) (h : ∀ x ∈ S, Avoids x l ∧ a ≠ x)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : turn x l = turn y l := by
  have key : ∀ x ∈ S, ∀ y ∈ S, ¬ turn x l < turn y l := by
    intro x hx y hy hlt
    obtain ⟨n, hn⟩ := turn_closed (h x hx).1 h1 h2 (h x hx).2
    obtain ⟨m, hm⟩ := turn_closed (h y hy).1 h1 h2 (h y hy).2
    have hπ := Real.pi_pos
    have hnm : (n : ℝ) + 1 ≤ m := by
      have : (n : ℝ) < m := by
        rw [hn, hm] at hlt
        exact lt_of_mul_lt_mul_right hlt (by positivity)
      have : n < m := by exact_mod_cast this
      exact_mod_cast this
    have mem : turn x l + π ∈ Icc (turn x l) (turn y l) := by
      refine ⟨by linarith, ?_⟩
      rw [hn, hm]
      have := mul_le_mul_of_nonneg_right hnm (show 0 ≤ 2 * π by positivity)
      linarith
    obtain ⟨z, hz, e⟩ := hS.intermediate_value hx hy
      (continuousOn_turn S l fun z hz => (h z hz).1) mem
    obtain ⟨k, hk⟩ := turn_closed (h z hz).1 h1 h2 (h z hz).2
    change turn z l = _ at e
    rw [hk, hn] at e
    have : (2 * (k : ℝ) - 2 * n - 1) * π = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · have : (2 * k - 2 * n - 1 : ℤ) = 0 := by exact_mod_cast h0
      omega
    · exact hπ.ne' h0
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-- Seen from `x`, a walk in a half plane turns by the difference of the angles of its ends. -/
lemma turn_halfPlane (x u : ℂ) : ∀ (l : List ℂ) (a b : ℂ),
    (∀ v ∈ l, 0 < ((v - x) / u).re) → l.head? = some a → l.getLast? = some b →
    turn x l = Complex.arg ((b - x) / u) - Complex.arg ((a - x) / u)
  | [], a, _, _, h, _ => by simp at h
  | [c], a, b, _, h, h' => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h h'
    subst h h'
    simp [turn]
  | c :: d :: l, a, b, hv, h, h' => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    have ih := turn_halfPlane x u (d :: l) d b (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
      rfl (by simpa using h')
    have hc := hv c (by simp)
    have hd := hv d (by simp)
    set z1 := (c - x) / u with hz1
    set z2 := (d - x) / u with hz2
    have u0 : u ≠ 0 := fun e => by simp [hz1, e] at hc
    have z10 : z1 ≠ 0 := fun e => by simp [e] at hc
    have z20 : z2 ≠ 0 := fun e => by simp [e] at hd
    have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hc))
    have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hd))
    have step : Complex.arg ((d - x) / (c - x)) = z2.arg - z1.arg := by
      have e : (d - x) / (c - x) = z2 / z1 := by
        rw [hz1, hz2, div_div_div_cancel_right₀ u0]
      have p : z2 / z1 = ((‖z2‖ / ‖z1‖ : ℝ) : ℂ) *
          (Complex.cos (z2.arg - z1.arg : ℝ) + Complex.sin (z2.arg - z1.arg : ℝ) * Complex.I) := by
        have q1 := Complex.norm_mul_exp_arg_mul_I z1
        have q2 := Complex.norm_mul_exp_arg_mul_I z2
        rw [← Complex.exp_mul_I]
        conv_lhs => rw [← q1, ← q2]
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, mul_div_mul_comm]
      rw [e, p]
      exact Complex.arg_mul_cos_add_sin_mul_I
        (div_pos (norm_pos_iff.2 z20) (norm_pos_iff.2 z10))
        ⟨by linarith [a1.2, a2.1], by linarith [a1.1, a2.2]⟩
    have e : turn x (c :: d :: l) = Complex.arg ((d - x) / (c - x)) + turn x (d :: l) := rfl
    rw [e, step, ih, ← hz2]
    ring

/-- The points of a disc which does not hold `x` lie in a half plane as seen from `x`. -/
lemma re_pos_of_disc {x c v : ℂ} {R : ℝ} (hv : dist v c ≤ R) (hx : R < dist x c) :
    0 < ((v - x) / (c - x)).re := by
  have hR : 0 ≤ R := dist_nonneg.trans hv
  have hcx : c - x ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    rw [dist_self] at hx
    linarith
  have e : (v - x) / (c - x) = 1 + (v - c) / (c - x) := by
    field_simp
    ring
  have n : ‖(v - c) / (c - x)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hcx), ← dist_eq_norm, ← dist_eq_norm, dist_comm c]
    linarith
  have := neg_le_of_abs_le (Complex.abs_re_le_norm ((v - c) / (c - x)))
  rw [e, Complex.add_re, Complex.one_re]
  linarith

lemma turn_disc {x c : ℂ} {R : ℝ} (hx : R < dist x c) {l : List ℂ} {a b : ℂ}
    (hl : ∀ v ∈ l, dist v c ≤ R) (h1 : l.head? = some a) (h2 : l.getLast? = some b) :
    turn x l = Complex.arg ((b - x) / (c - x)) - Complex.arg ((a - x) / (c - x)) :=
  turn_halfPlane x (c - x) l a b (fun v hv => re_pos_of_disc (hl v hv) hx) h1 h2

/-- A closed walk in a disc does not turn around points outside the disc. -/
lemma turn_eq_zero {x c a : ℂ} {R : ℝ} (hx : R < dist x c) {l : List ℂ}
    (hl : ∀ v ∈ l, dist v c ≤ R) (h1 : l.head? = some a) (h2 : l.getLast? = some a) :
    turn x l = 0 := by
  rw [turn_disc hx hl h1 h2, sub_self]

/-- A walk in a disc avoids the points outside the disc. -/
lemma avoids_of_disc {x c : ℂ} {R : ℝ} (hx : R < dist x c) {l : List ℂ}
    (hl : ∀ v ∈ l, dist v c ≤ R) : Avoids x l := by
  refine List.isChain_iff_getElem.2 fun i hi h => ?_
  have : segment ℝ (l[i]'(by omega)) l[i + 1] ⊆ closedBall c R :=
    (convex_closedBall c R).segment_subset (mem_closedBall.2 (hl _ (List.getElem_mem _)))
      (mem_closedBall.2 (hl _ (List.getElem_mem _)))
  have := mem_closedBall.1 (this h)
  linarith

/-- **A walk from inside to outside meets the closed walk.** -/
lemma meets {l : List ℂ} {a : ℂ} (h1 : l.head? = some a) (h2 : l.getLast? = some a) {x y : ℂ}
    (ha : ∀ z ∈ segment ℝ x y, a ≠ z) (hxy : turn x l ≠ turn y l) :
    ∃ z ∈ segment ℝ x y, ¬ Avoids z l := by
  by_contra h
  push Not at h
  exact hxy (turn_eq_of_preconnected (convex_segment x y).isPreconnected h1 h2
    (fun z hz => ⟨h z hz, ha z hz⟩) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y))

lemma exists_of_not_avoids {z : ℂ} {l : List ℂ} (h : ¬ Avoids z l) :
    ∃ i, ∃ hi : i + 1 < l.length, z ∈ segment ℝ (l[i]'(by omega)) l[i + 1] := by
  by_contra h'
  refine h (List.isChain_iff_getElem.2 fun i hi hz => h' ⟨i, hi, hz⟩)

/-! ### Crossings of network edges -/

variable {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ}

lemma delaunayAdj_of_adj (hE : IsNetworkRule E) {x y : ℂ} (h : E V x y) : delaunayAdj V x y := by
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · refine delaunayAdj_of_gabrielAdj ⟨h.1, h.2.mono_left fun w hw => ?_⟩
    have hyx : y - x ≠ 0 := sub_ne_zero.2 h.1.symm
    have h2 : (y - x) / 2 ≠ 0 := div_ne_zero hyx two_ne_zero
    refine ⟨(w - (x + y) / 2) / ((y - x) / 2), hS.disc_subset ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h2), ← dist_eq_norm,
        norm_div, norm_sub_rev, ← dist_eq_norm]
      simpa using mem_ball.1 hw
    · dsimp only
      rw [mul_div_cancel₀ _ h2]
      ring
  · exact h

/-- Two edges which meet have a common end. -/
lemma share_end (hE : IsNetworkRule E) (hV : GeneralPosition V) {a b c d z : ℂ} (ha : a ∈ V)
    (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (h1 : E V a b) (h2 : E V c d)
    (hz : z ∈ segment ℝ a b) (hz' : z ∈ segment ℝ c d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra h
  simp only [not_or] at h
  have d1 := delaunayAdj_of_adj hE h1
  have d2 := delaunayAdj_of_adj hE h2
  have inj : Function.Injective ![a, b, c, d] := by
    have ab := d1.1
    have cd := d2.1
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  exact Set.disjoint_left.1 (delaunay_edges_disjoint hV ha hb hc hd inj d1 d2) hz hz'

/-- **A route which leaves the inside of a closed walk of the network passes through one of its
points.** -/
lemma route_meets (hE : IsNetworkRule E) (hV : GeneralPosition V) {π : List ℂ} {p : ℂ}
    (h1 : π.head? = some p) (h2 : π.getLast? = some p) (hπ : π.IsChain (E V))
    (hπV : ∀ v ∈ π, v ∈ V) : ∀ (l : List ℂ) (x y : ℂ), l.IsChain (E V) → (∀ v ∈ l, v ∈ V) →
    l.head? = some x → l.getLast? = some y → Avoids x π → Avoids y π → p ≠ x → p ≠ y →
    turn x π ≠ turn y π → ∃ v ∈ l, v ∈ π
  | [], x, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | [c], x, y, _, _, h, h', _, _, _, _, ht => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h h'
    exact absurd (by rw [← h, ← h']) ht
  | c :: d :: l, x, y, hc, hV', h, h', ax, ay, px, py, ht => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    by_cases hd : d ∈ π
    · exact ⟨d, by simp, hd⟩
    by_cases hcπ : c ∈ π
    · exact ⟨c, by simp, hcπ⟩
    have hcd := List.isChain_cons_cons.1 hc
    have hcV := hV' c (by simp)
    have hdV := hV' d (by simp)
    have clear : ∀ z ∈ segment ℝ c d, Avoids z π := by
      intro z hz
      by_contra hn
      obtain ⟨i, hi, hz'⟩ := exists_of_not_avoids hn
      have m1 : π[i]'(by omega) ∈ π := List.getElem_mem _
      have m2 : π[i + 1] ∈ π := List.getElem_mem _
      rcases share_end hE hV hcV hdV (hπV _ m1) (hπV _ m2) hcd.1
        (List.isChain_iff_getElem.1 hπ i hi) hz hz' with e | e | e | e
      exacts [hcπ (e ▸ m1), hcπ (e ▸ m2), hd (e ▸ m1), hd (e ▸ m2)]
    have hp : p ∈ π := List.mem_of_head? h1
    have pz : ∀ z ∈ segment ℝ c d, p ≠ z := by
      intro z hz e
      -- a point of an edge which is a point of the walk is an end of the edge
      have := clear z hz
      rcases π with _ | ⟨a1, _ | ⟨a2, r⟩⟩
      · simp at h1
      · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1
        exact absurd (by simp [turn]) ht
      · simp only [List.head?_cons, Option.some.injEq] at h1
        rw [avoids_cons_cons] at this
        exact this.1 (by rw [← e, h1]; exact left_mem_segment ℝ _ _)
    have same : turn c π = turn d π :=
      turn_eq_of_preconnected (convex_segment c d).isPreconnected h1 h2
        (fun z hz => ⟨clear z hz, pz z hz⟩) (left_mem_segment ℝ c d) (right_mem_segment ℝ c d)
    obtain ⟨v, hv, hvπ⟩ := route_meets hE hV h1 h2 hπ hπV (d :: l) d y hcd.2
      (fun v hv => hV' v (List.mem_cons_of_mem _ hv)) rfl (by simpa using h')
      (clear d (right_mem_segment ℝ c d)) ay (pz d (right_mem_segment ℝ c d)) py
      (same ▸ ht)
    exact ⟨v, List.mem_cons_of_mem _ hv, hvπ⟩

end Winding
end ProximityRoutesKPZ
