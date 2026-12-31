/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Lower
public import ProximityRoutesKPZ.Ch2.Upper
public import ProximityRoutesKPZ.Ch2.First
public import ProximityRoutesKPZ.Ch2.LocalErrors
public import ProximityRoutesKPZ.Ch2.Strips
public import ProximityRoutesKPZ.Ch2.Nondeg

/-!
# Chapter 2, §3: the upper bound of the variance

`Var T_L ≤ C (L / s) log ^ 2 (2 L / s) R(s) ^ 2` for `s ≤ L ≤ B s` and `s` large, by the
inequality of Efron and Stein on strips of width about `s`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Real Function
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V V' : Set ℂ} {μ α : ℝ}

/-! ### Parts of a route -/

lemma getD_take_of_lt {l : List ℂ} {n t : ℕ} (h : t < n) : (l.take n).getD t 0 = l.getD t 0 := by
  simp [List.getD_eq_getElem?_getD, h]

lemma getD_drop_add (l : List ℂ) (n t : ℕ) : (l.drop n).getD t 0 = l.getD (n + t) 0 := by
  simp [List.getD_eq_getElem?_getD]

lemma pathLength_split {l : List ℂ} {α β : ℕ} (h : α ≤ β) (hβ : β < l.length) :
    pathLength l = pathLength (l.take (α + 1))
      + ∑ n ∈ Finset.Ico α β, dist (l.getD n 0) (l.getD (n + 1) 0) + pathLength (l.drop β) := by
  set δ : ℕ → ℝ := fun n => dist (l.getD n 0) (l.getD (n + 1) 0) with hδ
  have h1 : pathLength (l.take (α + 1)) = ∑ n ∈ Finset.range α, δ n := by
    rw [pathLength_eq_sum 0, List.length_take, min_eq_left (by omega), Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := Finset.mem_range.1 hn
    rw [getD_take_of_lt (by omega), getD_take_of_lt (by omega)]
  have h2 : pathLength (l.drop β) = ∑ n ∈ Finset.Ico β (l.length - 1), δ n := by
    rw [pathLength_eq_sum 0, List.length_drop, Finset.sum_Ico_eq_sum_range,
      show l.length - β - 1 = l.length - 1 - β by omega]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [getD_drop_add, getD_drop_add]
    rfl
  rw [h1, h2, pathLength_eq_sum 0 l, Finset.sum_range_add_sum_Ico δ h,
    Finset.sum_range_add_sum_Ico δ (show β ≤ l.length - 1 by omega)]

lemma connects_take {s t : Set ℂ} {l : List ℂ} (hl : Connects E V s t l) {α : ℕ}
    (hα : α < l.length) {S : Set ℂ} (hmem : ∀ n ≤ α, l.getD n 0 ∈ V')
    (hadj : ∀ n < α, E V' (l.getD n 0) (l.getD (n + 1) 0)) (hS : l.getD 0 0 ∈ S) :
    Connects E V' S {l.getD α 0} (l.take (α + 1)) := by
  have hlen : (l.take (α + 1)).length = α + 1 := by rw [List.length_take]; omega
  have get : ∀ n (hn : n < l.length), l.getD n 0 = l[n] := fun n hn =>
    List.getD_eq_getElem _ _ hn
  refine ⟨fun v hv => ?_, ?_, ⟨l.getD 0 0, hS, ?_⟩, ⟨l.getD α 0, rfl, ?_⟩⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hv
    rw [List.getElem_take, ← get n (by omega)]
    exact hmem n (by omega)
  · rw [List.isChain_iff_getElem]
    intro n hn
    rw [List.getElem_take, List.getElem_take, ← get n (by omega), ← get (n + 1) (by omega)]
    exact hadj n (by omega)
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take,
      ← get 0 (by omega)]
  · rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), List.getElem_take, ← get α hα]

/-! ### One end of a route -/

/-- The coordinates in the frame at `x` with direction `e`. -/
lemma frame_dist {x e : ℂ} (he : ‖e‖ = 1) (w z : ℂ) :
    dist w (x + e * z) = ‖(starRingEnd ℂ) e * (w - x) - z‖ := by
  have hee : e * (starRingEnd ℂ) e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    simp
  have e1 : w - (x + e * z) = e * ((starRingEnd ℂ) e * (w - x) - z) := by
    rw [mul_sub, ← mul_assoc, hee, one_mul]
    ring
  rw [dist_eq_norm, e1, norm_mul, he, one_mul]

lemma frame_re_le {x e : ℂ} (he : ‖e‖ = 1) (w z : ℂ) :
    ((starRingEnd ℂ) e * (w - x)).re ≤ ((starRingEnd ℂ) e * (z - x)).re + dist w z := by
  have h1 := Complex.re_le_norm ((starRingEnd ℂ) e * (w - z))
  rw [norm_mul, Complex.norm_conj, he, one_mul, ← dist_eq_norm] at h1
  have e1 : (starRingEnd ℂ) e * (w - x)
      = (starRingEnd ℂ) e * (z - x) + (starRingEnd ℂ) e * (w - z) := by ring
  rw [e1, Complex.add_re]
  linarith

/-- The route from `x` up to its first crossing of the cut `c` can be moved to any set which agrees
left of the next cut, and it can be tied to a grid point. -/
lemma end_route (hE : IsNetworkRule E) {x e : ℂ} (he : ‖e‖ = 1) {a W Q : ℝ} {n c : ℕ} {j : ℤ}
    {l : List ℂ} {T : Set ℂ} (hW : 1000 ≤ W) (ha : 1000 * W ≤ a) (hQ : 0 ≤ Q)
    (hocc : AllOcc V 0 n (W / 100)) (hocc' : AllOcc V' 0 n (W / 100))
    (hR : ∀ t ∈ sqr n, RoadErr E V (cellAt 0 t) Q)
    (hR' : ∀ t ∈ sqr n, RoadErr E V' (cellAt 0 t) Q)
    (hag : 1 ≤ c → ∀ w : ℂ, ((starRingEnd ℂ) e * (w - x)).re < (c + 1) * a → (w ∈ V ↔ w ∈ V'))
    (hl : Connects E V (nearest V x) T l) (hbox : ∀ w ∈ l, dist w 0 + 2 ≤ n)
    (hx : dist x 0 + 2 ≤ n) (hne : (nearest V' x).Nonempty)
    (hcut : 1 ≤ c → CutVertex x e a W l c j) (hj : c = 0 → j = 0) :
    ∃ (α : ℕ) (y : ℂ) (p : List ℂ), α < l.length ∧
      (∀ t ≤ α, ((starRingEnd ℂ) e * (l.getD t 0 - x)).re ≤ c * a + W) ∧
      (y = x ∨ ∃ t ∈ sqr n, y = xc (cellAt 0 t)) ∧ dist y (x + e * ⟨c * a, j * W⟩) ≤ 2 * W ∧
      Connects E V {l.getD α 0} (nearest V y) p ∧ pathLength p ≤ Q ∧
      ∃ r, Connects E V' (nearest V' x) (nearest V' y) r ∧
        pathLength r ≤ pathLength (l.take (α + 1)) + Q := by
  set σ : ℝ := W / 100 with hσ
  have hσ10 : 10 ≤ σ := by rw [hσ]; linarith
  have hσ0 : 0 < σ := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨u0, hu0, hhead⟩ := hl.head
  have hlne : 0 < l.length := by
    rcases l with _ | ⟨b, l⟩
    · simp at hhead
    · simp
  have h0 : l.getD 0 0 = u0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlne] at hhead
    rw [List.getD_eq_getElem _ _ hlne]
    exact Option.some.inj hhead
  have hmem : ∀ t < l.length, l.getD t 0 ∈ l := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem _
  -- there is a point near `x`
  have hole : ∀ U : Set ℂ, AllOcc U 0 n σ → ∃ v ∈ U, dist v x < 3 / 2 * σ := by
    intro U hU
    obtain ⟨t, ht, hxt⟩ := exists_cell (n := n) (w := x) (x := 0) hx
    exact (hU t ht).fill hσ0 (by linarith)
  have near0 : dist x u0 < 3 / 2 * σ := by
    obtain ⟨v, hv, hvx⟩ := hole V hocc
    rw [dist_comm] at hvx
    exact (hu0.2 v hv).trans_lt hvx
  have re0 : ∀ w : ℂ, dist x w < 3 / 2 * σ → ((starRingEnd ℂ) e * (w - x)).re ≤ W := by
    intro w hw
    have h1 := frame_re_le (x := x) he w x
    rw [sub_self, mul_zero, Complex.zero_re, zero_add, dist_comm] at h1
    rw [hσ] at hw
    linarith
  rcases Nat.eq_zero_or_pos c with hc | hc
  · have jz := hj hc
    subst hc jz
    obtain ⟨w, hw⟩ := hne
    have single : ∀ (U S T : Set ℂ) (v : ℂ), v ∈ U → v ∈ S → v ∈ T → Connects E U S T [v] :=
      fun U S T v h1 h2 h3 => ⟨fun z hz => by rw [List.mem_singleton.1 hz]; exact h1,
        List.isChain_singleton v, ⟨v, h2, rfl⟩, ⟨v, h3, rfl⟩⟩
    refine ⟨0, x, [u0], hlne, fun t ht => ?_, Or.inl rfl, ?_, ?_, ?_, [w], ?_, ?_⟩
    · rw [Nat.le_zero.1 ht, h0, Nat.cast_zero, zero_mul, zero_add]
      exact re0 u0 near0
    · have e1 : (⟨((0 : ℕ) : ℝ) * a, ((0 : ℤ) : ℝ) * W⟩ : ℂ) = 0 := by
        apply Complex.ext <;> simp
      rw [e1, mul_zero, add_zero, dist_self]
      linarith
    · rw [h0]
      exact single V _ _ u0 hu0.1 rfl hu0
    · simpa only [pathLength] using hQ
    · exact single V' _ _ w hw.1 hw hw
    · have := pathLength_nonneg (l.take (0 + 1))
      simp only [pathLength] at this ⊢
      linarith
  obtain ⟨q, hq, hbef, hge, him⟩ := hcut hc
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have adj : ∀ t, t + 1 < l.length → E V (l.getD t 0) (l.getD (t + 1) 0) := by
    intro t ht
    rw [List.getD_eq_getElem _ _ (by omega : t < l.length), List.getD_eq_getElem _ _ ht]
    exact (List.isChain_iff_getElem.1 hl.chain) t ht
  have cell : ∀ t < l.length, ∃ s ∈ sqr n, dist (l.getD t 0) (xc (cellAt 0 s)) ≤ 1 :=
    fun t ht => exists_cell (hbox _ (hmem t ht))
  set v : ℂ := l.getD q 0 with hv
  set w : ℂ := l.getD (q + 1) 0 with hw
  have hvw : E V v w := adj q hq
  have short : dist v w ≤ 14 * σ := by
    obtain ⟨s, hs, hsv⟩ := cell q (by omega)
    have h1 := (hocc s hs).near hσ10 hE hvw (left_mem_segment ℝ v w) hsv
    have h2 := dist_triangle_right v w (xc (cellAt 0 s))
    linarith [h1.1, h1.2]
  have hre : ∀ t ≤ q + 1, ((starRingEnd ℂ) e * (l.getD t 0 - x)).re ≤ c * a + W / 5 := by
    intro t ht
    rcases Nat.lt_or_ge t (q + 1) with h | h
    · have := hbef t (by omega)
      linarith
    · rw [show t = q + 1 by omega, ← hw]
      have h1 := frame_re_le (x := x) he w v
      rw [dist_comm] at h1
      have h2 := hbef q le_rfl
      rw [← hv] at h2
      rw [hσ] at short
      linarith
  have inV' : ∀ t ≤ q + 1, l.getD t 0 ∈ V' := fun t ht => by
    refine (hag hc _ ?_).1 (hl.mem _ (hmem t (by omega)))
    have := hre t ht
    linarith
  have adj' : ∀ t < q + 1, E V' (l.getD t 0) (l.getD (t + 1) 0) := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := cell t (by omega)
    refine adj_of_agree hE hσ10 (hocc s hs) ?_ (adj t (by omega)) (left_mem_segment ℝ _ _) hst
    ext z
    refine and_congr_left fun hz => hag hc z ?_
    have h1 := frame_re_le (x := x) he z (l.getD t 0)
    have h2 := dist_triangle_right z (l.getD t 0) (xc (cellAt 0 s))
    have h3 := mem_ball.1 hz
    have h4 := hre t (by omega)
    rw [hσ] at h3
    linarith
  obtain ⟨s, hs, hsw⟩ := cell (q + 1) hq
  rw [← hw] at hsw
  set y : ℂ := xc (cellAt 0 s) with hy
  have road : ∀ U : Set ℂ, RoadErr E U (cellAt 0 s) Q → w ∈ U → E U w v →
      ∃ p, Connects E U {w} (nearest U y) p ∧ pathLength p ≤ Q :=
    fun U hU h1 h2 => hU w h1 v w h2 (left_mem_segment ℝ w v) hsw
  obtain ⟨p, hp, hpl⟩ := road V (hR s hs) (hl.mem _ (hmem (q + 1) hq))
    (Rate.adj_symm hE hvw)
  obtain ⟨p', hp', hpl'⟩ := road V' (hR' s hs) (inV' (q + 1) le_rfl)
    (Rate.adj_symm hE (adj' q (by omega)))
  have start : u0 ∈ nearest V' x := by
    refine ⟨h0 ▸ inV' 0 (by omega), fun z hz => ?_⟩
    obtain ⟨z0, hz0, hzx⟩ := hole V' hocc'
    rw [dist_comm] at hzx
    have hz0V : z0 ∈ V := by
      refine (hag hc _ ?_).2 hz0
      have h1 := re0 z0 hzx
      have h2 := mul_le_mul_of_nonneg_right hcR ha0.le
      linarith
    obtain ⟨z1, hz1⟩ := hne
    have hz1x : dist x z1 < 3 / 2 * σ := (hz1.2 z0 hz0).trans_lt hzx
    have hz1V : z1 ∈ V := by
      refine (hag hc _ ?_).2 hz1.1
      have h1 := re0 z1 hz1x
      have h2 := mul_le_mul_of_nonneg_right hcR ha0.le
      linarith
    exact (hu0.2 z1 hz1V).trans (hz1.2 z hz)
  have pre := connects_take (V' := V') (S := nearest V' x) hl hq inV' adj' (h0 ▸ start)
  rw [← hw] at pre
  obtain ⟨r, hr, hrl⟩ := connects_trans pre hp'
  refine ⟨q + 1, y, p, hq, fun t ht => ?_, Or.inr ⟨s, hs, hy⟩, ?_, hp, hpl, r, hr, ?_⟩
  · have := hre t ht
    linarith
  · have h1 := dist_triangle y w (x + e * ⟨c * a, j * W⟩)
    rw [dist_comm y w, frame_dist he w] at h1
    have h2 := Complex.norm_le_abs_re_add_abs_im
      ((starRingEnd ℂ) e * (w - x) - ⟨c * a, j * W⟩)
    rw [Complex.sub_re, Complex.sub_im] at h2
    change _ ≤ |((starRingEnd ℂ) e * (w - x)).re - c * a|
      + |((starRingEnd ℂ) e * (w - x)).im - j * W| at h2
    have h3 : |((starRingEnd ℂ) e * (w - x)).re - c * a| ≤ W / 5 := by
      have h4 := hre (q + 1) le_rfl
      rw [← hw] at h4
      rw [abs_le]
      constructor <;> linarith
    rw [hσ] at short
    linarith [dist_comm w y]
  · rw [hrl]
    linarith

/-! ### Both ends -/

/-- **Drawing one strip anew** raises the cost of a shortest route by at most the change between two
grid points near the two cuts next to the strip. -/
lemma two_ends (hE : IsNetworkRule E) {a W Q L : ℝ} {n N i : ℕ} {jf jb : ℕ → ℤ} {l : List ℂ}
    (hW : 1000 ≤ W) (ha : 1000 * W ≤ a) (hQ : 0 ≤ Q) (hN : 4 ≤ N) (hi : i < N)
    (hL : (N : ℝ) * a = L)
    (hocc : AllOcc V 0 n (W / 100)) (hocc' : AllOcc V' 0 n (W / 100))
    (hR : ∀ t ∈ sqr n, RoadErr E V (cellAt 0 t) Q)
    (hR' : ∀ t ∈ sqr n, RoadErr E V' (cellAt 0 t) Q)
    (hag : ∀ w : ℂ, (1 ≤ i - 1 → w.re < (i : ℝ) * a → (w ∈ V ↔ w ∈ V')) ∧
      (i + 3 ≤ N → ((i : ℝ) + 1) * a < w.re → (w ∈ V ↔ w ∈ V')))
    (hl : Connects E V (nearest V 0) (nearest V (L : ℂ)) l)
    (hlen : pathLength l = Rate.T E V 0 (L : ℂ))
    (hbox : ∀ w ∈ l, dist w 0 + 2 ≤ n) (hx : dist (L : ℂ) 0 + 2 ≤ n)
    (hne : (nearest V' 0).Nonempty) (hne' : (nearest V' (L : ℂ)).Nonempty)
    (huni : ∀ y : ℂ, (y = 0 ∨ y = L ∨ ∃ t ∈ sqr n, y = xc (cellAt 0 t)) →
      (nearest V' y).Subsingleton)
    (hex : ∀ y y' : ℂ, (y = 0 ∨ y = L ∨ ∃ t ∈ sqr n, y = xc (cellAt 0 t)) →
      (y' = 0 ∨ y' = L ∨ ∃ t ∈ sqr n, y' = xc (cellAt 0 t)) →
      ∃ m, Connects E V' (nearest V' y) (nearest V' y') m ∧ pathLength m = Rate.T E V' y y')
    (hcut : ∀ c, 1 ≤ c → c < N → CutVertex 0 1 a W l c (jf c))
    (hcut' : ∀ c, 1 ≤ c → c < N → CutVertex (L : ℂ) (-1) a W l.reverse c (jb c))
    (hj : jf 0 = 0) (hj' : jb 0 = 0) :
    ∃ y y' : ℂ, (y = 0 ∨ y = L ∨ ∃ t ∈ sqr n, y = xc (cellAt 0 t)) ∧
      (y' = 0 ∨ y' = L ∨ ∃ t ∈ sqr n, y' = xc (cellAt 0 t)) ∧
      dist y ⟨((i - 1 : ℕ) : ℝ) * a, jf (i - 1) * W⟩ ≤ 2 * W ∧
      dist y' ⟨((N - (N - 2 - i) : ℕ) : ℝ) * a, -(jb (N - 2 - i)) * W⟩ ≤ 2 * W ∧
      Rate.T E V' 0 (L : ℂ)
        ≤ Rate.T E V 0 (L : ℂ) + (Rate.T E V' y y' - Rate.T E V y y') + 4 * Q := by
  have ha0 : 0 < a := by linarith
  set c : ℕ := i - 1 with hc
  set c' : ℕ := N - 2 - i with hc'
  have hcN : c < N := by omega
  have hcN' : c' < N := by omega
  have re1 : ∀ w : ℂ, ((starRingEnd ℂ) 1 * (w - 0)).re = w.re := fun w => by simp
  have re2 : ∀ w : ℂ, ((starRingEnd ℂ) (-1) * (w - (L : ℂ))).re = L - w.re := fun w => by
    simp
  have hx0 : dist (0 : ℂ) 0 + 2 ≤ n := by
    have h1 := dist_nonneg (x := (L : ℂ)) (y := 0)
    rw [dist_self]
    linarith
  obtain ⟨α, y, p, hα, hre, hy, hyd, hp, hpl, r, hr, hrl⟩ :=
    end_route (V := V) (V' := V') (x := 0) (e := 1) (a := a) (c := c) (j := jf c) hE norm_one
      hW ha hQ hocc hocc' hR hR'
      (fun h1 w hw => by
        rw [re1] at hw
        refine (hag w).1 h1 (hw.trans_le (le_of_eq ?_))
        have e : c + 1 = i := by omega
        rw [show (c : ℝ) + 1 = i by exact_mod_cast e])
      hl hbox hx0 hne (fun h => hcut c h hcN) (fun h => by rw [h, hj])
  have hrev := connects_symm hE hl
  have hboxr : ∀ w ∈ l.reverse, dist w 0 + 2 ≤ n := fun w hw => hbox w (List.mem_reverse.1 hw)
  obtain ⟨α', y', p', hα', hre', hy', hyd', hp', hpl', r', hr', hrl'⟩ :=
    end_route (V := V) (V' := V') (x := (L : ℂ)) (e := -1) (a := a) (c := c') (j := jb c') hE
      (by rw [norm_neg, norm_one]) hW ha hQ hocc hocc' hR hR'
      (fun h1 w hw => by
        rw [re2] at hw
        have h3 : i + 3 ≤ N := by omega
        refine (hag w).2 h3 ?_
        have e : c' + 1 + (i + 1) = N := by omega
        have e' : (c' : ℝ) + 1 + ((i : ℝ) + 1) = N := by exact_mod_cast e
        have e2 : ((c' : ℝ) + 1) * a + ((i : ℝ) + 1) * a = L := by
          rw [← add_mul, e', hL]
        linarith)
      hrev hboxr hx hne' (fun h => hcut' c' h hcN') (fun h => by rw [h, hj'])
  rw [List.length_reverse] at hα'
  have hy0 : y = 0 ∨ y = L ∨ ∃ t ∈ sqr n, y = xc (cellAt 0 t) := hy.imp id Or.inr
  have hy0' : y' = 0 ∨ y' = L ∨ ∃ t ∈ sqr n, y' = xc (cellAt 0 t) :=
    hy'.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h)
  set β : ℕ := l.length - 1 - α' with hβ
  have hβl : β < l.length := by omega
  have erev : l.reverse.getD α' 0 = l.getD β 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hα']
  have hcc : c + 1 ≤ N - c' := by omega
  have hαβ : α < β := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := hre α le_rfl
    have h2 := hre' (l.length - 1 - α) (by omega)
    have e : l.reverse.getD (l.length - 1 - α) 0 = l.getD α 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_reverse (by omega), show l.length - 1 - (l.length - 1 - α) = α by omega]
    rw [e, re2] at h2
    rw [re1] at h1
    have h3 : ((c : ℝ) + 1) * a ≤ ((N : ℝ) - c') * a := by
      refine mul_le_mul_of_nonneg_right ?_ ha0.le
      have : c + 1 + c' ≤ N := by omega
      have : (c : ℝ) + 1 + c' ≤ N := by exact_mod_cast this
      linarith
    rw [sub_mul, hL, add_mul] at h3
    linarith
  -- the middle part
  obtain ⟨m, hm, hml⟩ := sub_route (E := E) (V := V) (S := {l.getD α 0}) (T := {l.getD β 0}) 0 hl
    hαβ.le hβl rfl rfl
  have low : Rate.T E V y y' ≤ pathLength p + pathLength m + pathLength p' := by
    rw [erev] at hp'
    obtain ⟨k1, hk1, len1⟩ := connects_trans (connects_symm hE hp) hm
    obtain ⟨k2, hk2, len2⟩ := connects_trans hk1 hp'
    have h1 : Rate.T E V y y' ≤ pathLength k2 := routeDist_le hk2
    rw [len2, len1, Rate.pathLength_reverse] at h1
    exact h1
  -- the new route
  have up : Rate.T E V' 0 (L : ℂ) ≤ pathLength r + Rate.T E V' y y' + pathLength r' := by
    obtain ⟨g, hg, hgl⟩ := hex y y' hy0 hy0'
    obtain ⟨v, hv, -⟩ := hg.head
    obtain ⟨v', hv', -⟩ := hg.last
    have e1 : nearest V' y = {v} := (huni y hy0).eq_singleton_of_mem hv
    have e2 : nearest V' y' = {v'} := (huni y' hy0').eq_singleton_of_mem hv'
    rw [e1] at hr hg
    rw [e2] at hr' hg
    obtain ⟨k1, hk1, len1⟩ := connects_trans hr hg
    obtain ⟨k2, hk2, len2⟩ := connects_trans hk1 (connects_symm hE hr')
    have h1 : Rate.T E V' 0 (L : ℂ) ≤ pathLength k2 := routeDist_le hk2
    rw [len2, len1, Rate.pathLength_reverse, hgl] at h1
    exact h1
  have suf : pathLength (l.reverse.take (α' + 1)) = pathLength (l.drop β) := by
    rw [List.take_reverse, Rate.pathLength_reverse,
      show l.length - (α' + 1) = β by omega]
  have split := pathLength_split (l := l) hαβ.le hβl
  rw [← hml, hlen] at split
  refine ⟨y, y', hy0, hy0', ?_, ?_, ?_⟩
  · have e : (0 : ℂ) + 1 * ⟨(c : ℝ) * a, (jf c : ℝ) * W⟩ = ⟨(c : ℝ) * a, (jf c : ℝ) * W⟩ := by
      rw [zero_add, one_mul]
    rwa [e] at hyd
  · have e : (L : ℂ) + (-1) * ⟨(c' : ℝ) * a, (jb c' : ℝ) * W⟩
        = ⟨((N - c' : ℕ) : ℝ) * a, -(jb c' : ℝ) * W⟩ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, neg_one_mul, Complex.neg_re]
        rw [Nat.cast_sub hcN'.le, sub_mul, hL]
        ring
      · simp
    rwa [e] at hyd'
  · rw [suf] at hrl'
    linarith

/-! ### Moments -/

/-- Six moments of the logarithm of a variable with mean at most `C ^ N`. -/
lemma moment_log6 {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → ℝ} (hg : Integrable g ν) (hg0 : ∀ a, 0 ≤ g a) {C : ℝ} (hC : 1 ≤ C) {N : ℕ}
    (hN : 1 ≤ N) (hgi : ∫ a, g a ∂ν ≤ C ^ N) :
    Integrable (fun a => log (exp 1 + g a) ^ 6) ν ∧
      ∫ a, log (exp 1 + g a) ^ 6 ∂ν ≤ 32 * (log C ^ 6 + 6 ^ 6 * (exp 1 + 1)) * N ^ 6 := by
  have hC0 : 0 < C := one_pos.trans_le hC
  have hCN : 0 < C ^ N := pow_pos hC0 _
  have h1CN : 1 ≤ C ^ N := one_le_pow₀ hC
  have he : (0 : ℝ) < exp 1 := exp_pos _
  have he1 : (1 : ℝ) ≤ exp 1 := one_le_exp zero_le_one
  set B : α → ℝ := fun a =>
    32 * ((N * log C) ^ 6 + 6 ^ 6 * ((exp 1 + g a) / C ^ N)) with hB
  have key : ∀ a, log (exp 1 + g a) ^ 6 ≤ B a := by
    intro a
    have ht : 0 < (exp 1 + g a) / C ^ N := div_pos (by linarith [hg0 a]) hCN
    set r : ℝ := ((exp 1 + g a) / C ^ N) ^ ((1 : ℝ) / 6) with hr
    have hr0 : 0 < r := rpow_pos_of_pos ht _
    have hr6 : r ^ 6 = (exp 1 + g a) / C ^ N := by
      rw [hr, ← rpow_natCast, ← rpow_mul ht.le]
      norm_num
    have h2 : log (exp 1 + g a) = N * log C + 6 * log r := by
      have h3 : log ((exp 1 + g a) / C ^ N) = 6 * log r := by
        rw [← hr6, log_pow]
        norm_num
      rw [log_div (by linarith [hg0 a]) hCN.ne', log_pow] at h3
      linarith
    have h4 : 0 ≤ log (exp 1 + g a) := log_nonneg (by linarith [hg0 a])
    have h5 : log (exp 1 + g a) ≤ N * log C + 6 * r := by
      have := log_le_sub_one_of_pos hr0
      linarith
    have h6 : 0 ≤ (N : ℝ) * log C := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hC)
    refine (pow_le_pow_left₀ h4 h5 6).trans ?_
    refine (add_pow_le h6 (by positivity) 6).trans ?_
    simp only [hB]
    rw [mul_pow 6 r, hr6]
    exact le_of_eq (by norm_num)
  have hBi : Integrable B ν :=
    ((((integrable_const (exp 1)).add hg).div_const _).const_mul _ |> fun h =>
      ((integrable_const ((N * log C) ^ 6)).add h).const_mul 32)
  have hm : AEStronglyMeasurable (fun a => log (exp 1 + g a) ^ 6) ν :=
    ((measurable_log.comp_aemeasurable
      (hg.aemeasurable.const_add _)).pow_const 6).aestronglyMeasurable
  have hi : Integrable (fun a => log (exp 1 + g a) ^ 6) ν :=
    hBi.mono' hm (ae_of_all _ fun a => by
      rw [norm_of_nonneg (by positivity)]
      exact key a)
  refine ⟨hi, (integral_mono hi hBi key).trans ?_⟩
  have e : ∫ a, B a ∂ν
      = 32 * ((N * log C) ^ 6 + 6 ^ 6 * ((exp 1 + ∫ a, g a ∂ν) / C ^ N)) := by
    simp only [hB]
    have hg' : Integrable (fun a => exp 1 + g a) ν := (integrable_const _).add hg
    rw [integral_const_mul, integral_add (integrable_const _)
      ((hg'.div_const _).const_mul _), integral_const_mul,
      integral_div, integral_add (integrable_const _) hg]
    simp
  rw [e]
  have h7 : (exp 1 + ∫ a, g a ∂ν) / C ^ N ≤ exp 1 + 1 := by
    rw [div_le_iff₀ hCN]
    have h8 := le_mul_of_one_le_right he.le h1CN
    linarith
  have h9 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hN)
  have h10 : (6 : ℝ) ^ 6 * (exp 1 + 1) ≤ 6 ^ 6 * (exp 1 + 1) * N ^ 6 :=
    le_mul_of_one_le_right (by positivity) h9
  have h11 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 6 ^ 6 by norm_num)
  rw [mul_pow]
  nlinarith [h10, h11]

/-- The weights of the cells. -/
noncomputable def wgt (n : ℤ) : ℝ := 1 / (1 + |(n : ℝ)|) ^ 2

lemma wgt_pos (n : ℤ) : 0 < wgt n := by
  unfold wgt
  positivity

lemma summable_wgt : Summable wgt := by
  have h : Summable fun n : ℕ => 1 / (((n + 1 : ℕ)) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have e : ∀ n : ℕ, 1 / (((n + 1 : ℕ)) : ℝ) ^ 2 = 1 / (1 + (n : ℝ)) ^ 2 := fun n => by
    rw [Nat.cast_add_one, add_comm]
  refine Summable.of_nat_of_neg (h.congr fun n => ?_) (h.congr fun n => ?_)
  · rw [e]; simp [wgt]
  · rw [e]; simp [wgt]

/-- Logarithm of a weight. -/
lemma le_of_exp_mul_wgt {z M : ℝ} {j d : ℤ} (hM : 0 ≤ M) (h : exp z * (wgt j * wgt d) ≤ M) :
    z ≤ log (exp 1 + M) + 2 * log (1 + |(j : ℝ)|) + 2 * log (1 + |(d : ℝ)|) := by
  have hj : (0 : ℝ) < 1 + |(j : ℝ)| := by positivity
  have hd : (0 : ℝ) < 1 + |(d : ℝ)| := by positivity
  have he : (0 : ℝ) < exp 1 + M := add_pos_of_pos_of_nonneg (exp_pos _) hM
  have h1 : exp z ≤ (exp 1 + M) * (1 + |(j : ℝ)|) ^ 2 * (1 + |(d : ℝ)|) ^ 2 := by
    have e : exp z * (wgt j * wgt d)
        = exp z / ((1 + |(j : ℝ)|) ^ 2 * (1 + |(d : ℝ)|) ^ 2) := by
      unfold wgt
      field_simp
    rw [e, div_le_iff₀ (by positivity), ← mul_assoc] at h
    refine h.trans ?_
    gcongr
    linarith [exp_pos (1 : ℝ)]
  have h2 := log_le_log (exp_pos _) h1
  rw [log_exp, log_mul (by positivity) (by positivity), log_mul he.ne' (by positivity), log_pow,
    log_pow] at h2
  exact_mod_cast h2

lemma sq_log_le {t : ℝ} (ht : 1 ≤ t) : log t ^ 2 ≤ 4 * t := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have h1 := log_le_sub_one_of_pos (sqrt_pos.2 ht0)
  rw [log_sqrt ht0.le] at h1
  have h2 : log t ≤ 2 * √t := by linarith
  have h3 := pow_le_pow_left₀ (log_nonneg ht) h2 2
  rw [mul_pow, sq_sqrt ht0.le] at h3
  linarith

/-- A statement about all samples holds for the samples with one of them drawn anew. -/
lemma ae_update [IsProbabilityMeasure P] {N : ℕ} (i : Fin N) {p : (Fin N → Ω) → Prop}
    (h : ∀ᵐ z ∂(Measure.pi fun _ : Fin N => P), p z) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin N => P), ∀ᵐ b ∂P, p (update z i b) := by
  set Pz := Measure.pi fun _ : Fin N => P with hPz
  set S := toMeasurable Pz {z | ¬ p z} with hS
  have Sm : MeasurableSet S := measurableSet_toMeasurable _ _
  have S0 : Pz S = 0 := by
    rw [hS, measure_toMeasurable]
    exact ae_iff.1 h
  set F : (Fin N → Ω) → ℝ≥0∞ := S.indicator 1 with hF
  have Fm : Measurable F := measurable_one.indicator Sm
  have h1 : ∫⁻ z, ∫⁻ b, F (update z i b) ∂P ∂Pz = ∫⁻ z, ∫⁻ _b, F z ∂P ∂Pz :=
    lintegral_update_swap (P := P) i (G := fun y _ => F y) (Fm.comp measurable_fst)
  have h2 : ∫⁻ z, ∫⁻ _b, F z ∂P ∂Pz = 0 := by
    simp only [lintegral_const, measure_univ, mul_one]
    rw [hF, lintegral_indicator_one Sm, S0]
  have hup : Measurable fun q : (Fin N → Ω) × Ω => update q.1 i q.2 := measurable_update'
  have m : Measurable fun z => ∫⁻ b, F (update z i b) ∂P :=
    Measurable.lintegral_prod_right' (f := fun q : (Fin N → Ω) × Ω => F (update q.1 i q.2))
      (Fm.comp hup)
  rw [h2] at h1
  filter_upwards [(lintegral_eq_zero_iff m).1 h1] with z hz
  have mz : Measurable fun b => F (update z i b) := Fm.comp (measurable_update z)
  filter_upwards [(lintegral_eq_zero_iff mz).1 hz] with b hb
  by_contra hcon
  have : update z i b ∈ S := subset_toMeasurable _ _ hcon
  rw [Pi.zero_apply, hF, indicator_of_mem this] at hb
  exact one_ne_zero hb

/-! ### The setting is a property of the law -/

/-- The norm of the deviation is the same for all Poisson processes. -/
lemma qdev_congr {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} {ω' : Ω' → Set ℂ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (h : IsPoissonProcess P ω)
    (h' : IsPoissonProcess P' ω') (hE : IsNetworkRule E) (μ s : ℝ) :
    qdev E μ P' ω' s = qdev E μ P ω s := by
  set F : Law.Config → ℝ := fun V => Rate.T E V.1 0 (s : ℂ) / μ - s with hFdef
  have hF : Measurable F :=
    ((Meas.measurable_routeDist Law.randomPoints hE 0 (s : ℂ)).div_const μ).sub_const s
  have law : P'.map (fun a => F (Law.conf h' a)) = P.map fun a => F (Law.conf h a) := by
    have := congrArg (Measure.map F) (Law.map_conf_eq h' h)
    rw [Measure.map_map hF (Law.measurable_conf h'), Measure.map_map hF (Law.measurable_conf h)]
      at this
    exact this
  have key : ∀ c : ℝ, ExpBound P' (fun a => F (Law.conf h' a)) c
      ↔ ExpBound P (fun a => F (Law.conf h a)) c := by
    intro c
    have m : Measurable fun a => F (Law.conf h a) := hF.comp (Law.measurable_conf h)
    have m' : Measurable fun a => F (Law.conf h' a) := hF.comp (Law.measurable_conf h')
    have hid : IdentDistrib (fun a => F (Law.conf h' a)) (fun a => F (Law.conf h a)) P' P :=
      ⟨m'.aemeasurable, m.aemeasurable, law⟩
    have hu : Measurable fun t : ℝ => exp (|t| / c) :=
      measurable_exp.comp (continuous_abs.measurable.div_const c)
    have hid' := hid.comp hu
    constructor
    · intro hb
      exact ⟨hb.pos, m.aestronglyMeasurable, hid'.integrable_iff.1 hb.integrable,
        hid'.integral_eq.symm.trans_le hb.le_two⟩
    · intro hb
      exact ⟨hb.pos, m'.aestronglyMeasurable, hid'.integrable_iff.2 hb.integrable,
        hid'.integral_eq.trans_le hb.le_two⟩
  have e : {c | ExpBound P' (fun a => F (Law.conf h' a)) c}
      = {c | ExpBound P (fun a => F (Law.conf h a)) c} := Set.ext key
  exact congrArg sInf e

lemma Setting.congr {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} {ω' : Ω' → Set ℂ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {α L A : ℝ} (hS : Setting E μ P ω α L A)
    (h : IsPoissonProcess P ω) (h' : IsPoissonProcess P' ω') (hE : IsNetworkRule E) :
    Setting E μ P' ω' α L A :=
  ⟨hS.one_le, hS.rpow_le, fun s hs hsL => (qdev_congr h h' hE μ s).trans_le (hS.q_le s hs hsL)⟩

/-! ### The bound -/

lemma add4_pow6 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d) ^ 6 ≤ 1024 * (a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6) := by
  have h1 := add_pow_le (add_nonneg ha hb) (add_nonneg hc hd) 6
  have h2 := add_pow_le ha hb 6
  have h3 := add_pow_le hc hd 6
  norm_num at h1 h2 h3
  rw [← add_assoc] at h1
  linarith

set_option maxHeartbeats 3200000 in
/-- **The upper bound of the variance**, by the inequality of Efron and Stein on strips. -/
theorem exists_var_upper (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun n : ℕ => qdev E μ P ω n / n) atTop (𝓝 0) → ∃ s0 : ℝ, ∀ L : ℕ, ∀ s : ℝ,
          s0 ≤ s → s ≤ L → (L : ℝ) ≤ B * s →
            ∫ a, (tau E μ ω L a - ∫ b, tau E μ ω L b ∂P) ^ 2 ∂P
              ≤ C * (L / s) * log (2 * L / s) ^ 2
                * Rq (fun n : ℕ => qdev E μ P ω n) α s ^ 2 := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  obtain ⟨θ1, κ, C1, Bl, hθ1, hκ, hC1, hBl, hpaths⟩ := exists_lower_paths.{u} E hE α hα hα3 μ hμ
  obtain ⟨θ2, C2, hθ2, hC2, hupper⟩ := exists_upper.{u} E hE α hα hα3
  obtain ⟨Cf, hCf, hfirst⟩ := exists_first_bound.{u} E hE α hα hα3 2 one_le_two
  obtain ⟨Ke, Be, ce, hKe, hBe, hce, hroad⟩ := exists_roadErr.{u}
  obtain ⟨K0, Bk, ck, hK0, hBk, hck, hlin⟩ := Linear.exists_linear_bound.{u}
  obtain ⟨Ct, hCt, htail⟩ := exists_expBound_of_tail.{u} (K := K0) (B := Bk) (c := ck)
    hK0 hBk.le hck
  set K : ℝ := max K0 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKK : K0 ≤ K := le_max_left _ _
  set B1 : ℝ := max Bl (64 * (1 + 4 * μ)) with hB1
  have hB1l : Bl ≤ B1 := le_max_left _ _
  have hB1μ : 64 * (1 + 4 * μ) ≤ B1 := le_max_right _ _
  have hB164 : 64 ≤ B1 := by linarith
  have hB10 : 0 < B1 := by linarith
  set Cz : ℝ := Cf * (15 * μ) with hCz
  have hCz0 : 0 < Cz := by positivity
  set S2 : ℝ := ∑' p : ℤ × ℤ, wgt p.1 * wgt p.2 with hS2
  have hS2s : Summable fun p : ℤ × ℤ => wgt p.1 * wgt p.2 :=
    summable_wgt.mul_of_nonneg summable_wgt (fun n => (wgt_pos n).le) fun n => (wgt_pos n).le
  have hS20 : 0 ≤ S2 := tsum_nonneg fun p => (mul_pos (wgt_pos _) (wgt_pos _)).le
  set τ : ℝ := θ1 / θ2 with hτ
  have hτ0 : 0 < τ := div_pos hθ1 hθ2
  set m1 : ℝ := 32 * (log C1 ^ 6 + 6 ^ 6 * (exp 1 + 1)) with hm1
  set m2 : ℝ := 32 * (log C2 ^ 6 + 6 ^ 6 * (exp 1 + 1)) with hm2
  have hm10 : 0 ≤ m1 := by
    have : 0 ≤ log C1 := log_nonneg hC1
    positivity
  have hm20 : 0 ≤ m2 := by
    have : 0 ≤ log C2 := log_nonneg hC2
    positivity
  set cΛ : ℝ := 1024 * (1 + m1 / κ ^ 6 + m1 / κ ^ 6 + (2 * τ / κ) ^ 6 * m2) with hcΛ
  have hcΛ0 : 0 ≤ cΛ := by positivity
  set mM : ℝ := 4 * (exp 1 + 2 * S2) with hmM
  have hmM0 : 0 ≤ mM := by positivity
  set mT : ℝ := 768 * Ct ^ 4 with hmT
  have hmT0 : 0 ≤ mT := by positivity
  set A' : ℝ := 5 * Cz ^ 2 * mM + 320 * Cz ^ 2 * (4 + 2 * cΛ) + 80 + 80 * K ^ 2 * cΛ + mT + 1
    with hA'
  have hA'0 : 0 < A' := by positivity
  set cl : ℝ := log (3 * B1) / log 2 + 1 with hcl
  have hlog2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  have hcl0 : 0 < cl := by
    have : 0 ≤ log (3 * B1) := log_nonneg (by linarith)
    positivity
  clear_value K B1 Cz S2 τ m1 m2 cΛ mM mT A' cl
  refine ⟨8 * B1 * A' * cl ^ 2, by positivity, fun B hB Ω _ P _ ω hω hqo => ?_⟩
  set q : ℕ → ℝ := fun n : ℕ => qdev E μ P ω n with hqdef
  set Nm : ℝ := 2 * B1 * B with hNm
  have hB0 : 0 < B := one_pos.trans_le hB
  have hNm0 : 0 < Nm := by positivity
  set η : ℝ := min (1 / (2000000 * B1)) (1 / (2 * B1 * Nm ^ 6)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  set cm : ℝ := min (1 / 10000) (min (ce / Ke) ck) with hcm
  have hcm0 : 0 < cm := lt_min (by norm_num) (lt_min (div_pos hce hKe) hck)
  set Cb : ℝ := 9 * 1681 + 9 * (Be * exp (2 * ce)) + 100 * Bk with hCb
  have hCb0 : 0 < Cb := by positivity
  set Db : ℝ := Cb * (3 * K + 22) ^ 4 * B ^ 8 with hDb
  set c' : ℝ := cm / (2 * B1) ^ α with hc'
  have hc'0 : 0 < c' := div_pos hcm0 (rpow_pos_of_pos (by positivity) _)
  have hsB : Tendsto (fun s : ℝ => s / (2 * B1)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have ev1 : ∀ᶠ s : ℝ in atTop, Rq q α s / s ≤ η :=
    (tendsto_Rq_div (q := q) (α := α) hα.le (by linarith) hqo).eventually_le_const hη0
  have ev2 : ∀ᶠ s : ℝ in atTop, Nm ≤ (s / (2 * B1)) ^ (α / 2) :=
    ((tendsto_rpow_atTop (half_pos hα)).comp hsB).eventually_ge_atTop _
  have ev3 : ∀ᶠ s : ℝ in atTop, Ke + 1 ≤ (s / (2 * B1)) ^ α :=
    ((tendsto_rpow_atTop hα).comp hsB).eventually_ge_atTop _
  have ev4 : ∀ᶠ s : ℝ in atTop, Db * (s ^ 8 * exp (-c' * s ^ α)) ≤ 1 := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 / α) c' hc'0).comp
      (tendsto_rpow_atTop hα)
    have h2 := h1.const_mul Db
    rw [mul_zero] at h2
    filter_upwards [h2.eventually_le_const one_pos, eventually_ge_atTop 0] with s hs hs0
    have e : (s ^ α) ^ (8 / α) = s ^ 8 := by
      rw [← rpow_mul hs0, mul_div_cancel₀ _ hα.ne', ← rpow_natCast]
      norm_num
    simpa only [Function.comp_apply, e] using hs
  have ev5 : ∀ᶠ s : ℝ in atTop, 4000000 * B1 ≤ s := eventually_ge_atTop _
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and (ev4.and ev5))))
  refine ⟨s0, fun L s hs hsL hLB => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs0 s hs
  have hsbig : 4000000 ≤ s := le_trans (le_mul_of_one_le_right (by norm_num) (by linarith)) h5
  have hsp : 0 < s := by linarith
  set ℓ : ℝ := (L : ℝ) with hℓ
  have hℓs : 4000000 ≤ ℓ := hsbig.trans hsL
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  -- the number and width of the strips
  set N : ℕ := ⌈B1 * ℓ / s⌉₊ with hN
  have hLs : 1 ≤ ℓ / s := (one_le_div hsp).2 hsL
  have hBLs : B1 ≤ B1 * ℓ / s := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_right hB10.le hLs
  have hNlo : B1 * ℓ / s ≤ N := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ 2 * B1 * (ℓ / s) := by
    have h6 := (Nat.ceil_lt_add_one (show 0 ≤ B1 * ℓ / s by linarith)).le
    rw [← hN] at h6
    have e : 2 * B1 * (ℓ / s) = B1 * ℓ / s + B1 * ℓ / s := by ring
    linarith
  have hNR : (64 : ℝ) ≤ N := by linarith
  have hN4 : 4 ≤ N := by exact_mod_cast (show (4 : ℝ) ≤ N by linarith)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by linarith
  have hNNm : (N : ℝ) ≤ Nm := by
    refine hNhi.trans ?_
    rw [hNm]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hsp).2 hLB) (by positivity)
  set a : ℝ := ℓ / N with ha
  have hNa : (N : ℝ) * a = ℓ := by rw [ha]; field_simp
  have haB : a ≤ s / B1 := by
    rw [ha, div_le_div_iff₀ hNpos hB10]
    have := (div_le_iff₀ hsp).1 hNlo
    linarith
  have halo : s / (2 * B1) ≤ a := by
    rw [ha, div_le_div_iff₀ (by positivity) hNpos]
    have := mul_le_mul_of_nonneg_left hNhi hsp.le
    have e : s * (2 * B1 * (ℓ / s)) = ℓ * (2 * B1) := by field_simp
    linarith
  have ha6 : 1000000 ≤ a := by
    refine le_trans ?_ halo
    rw [le_div_iff₀ (by positivity)]
    linarith
  have ha0 : 0 < a := by linarith
  have has : a ≤ s := haB.trans (div_le_self hsp.le (by linarith))
  have haℓ : a ≤ ℓ := has.trans hsL
  -- the sizes
  set R : ℝ := Rq q α s with hR
  have hS : Setting E μ P ω α s R := setting_Rq (by linarith)
  have hR0 : 0 < R := (rpow_pos_of_pos hsp _).trans_le hS.rpow_le
  have hRη : R ≤ η * s := (div_le_iff₀ hsp).1 h1
  set Q : ℝ := Qs α s R a with hQ
  have haQ : a ^ α ≤ Q := rpow_le_Qs hsp hS.rpow_le ha0.le
  have hQ1 : 1 ≤ Q := (one_le_rpow (by linarith) hα.le).trans haQ
  have hQ0 : 0 < Q := one_pos.trans_le hQ1
  have hQR : Q ≤ R := by
    refine mul_le_of_le_one_left hR0.le ?_
    exact rpow_le_one (div_nonneg ha0.le hsp.le) ((div_le_one hsp).2 has) hα.le
  have hQa : Q ≤ a / 1000000 := by
    refine hQR.trans (hRη.trans ?_)
    have h6 : η ≤ 1 / (2000000 * B1) := hη ▸ min_le_left _ _
    refine (mul_le_mul_of_nonneg_right h6 hsp.le).trans ?_
    have e : 1 / (2000000 * B1) * s = s / (2 * B1) / 1000000 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right halo (by norm_num)
  have hQaa : Q ≤ a := hQa.trans (div_le_self ha0.le (by norm_num))
  have hQN : Q * (N : ℝ) ^ 6 ≤ a := by
    have h6 : η ≤ 1 / (2 * B1 * Nm ^ 6) := hη ▸ min_le_right _ _
    have h7 : Q ≤ s / (2 * B1) / Nm ^ 6 := by
      refine hQR.trans (hRη.trans ((mul_le_mul_of_nonneg_right h6 hsp.le).trans_eq ?_))
      ring
    have h8 := (le_div_iff₀ (pow_pos hNm0 6)).1 h7
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNpos.le hNNm 6) hQ0.le)
      (h8.trans halo)
  set W : ℝ := √(a * Q) with hW
  have hW2 : W ^ 2 = a * Q := sq_sqrt (by positivity)
  have hW0 : 0 ≤ W := sqrt_nonneg _
  have hW3 : 1000 ≤ W := by
    refine le_sqrt_of_sq_le ?_
    have := mul_le_mul ha6 hQ1 zero_le_one ha0.le
    linarith
  have hWa : 1000 * W ≤ a := by
    have : W ≤ a / 1000 := by
      refine (sqrt_le_left (by positivity)).2 ?_
      have := mul_le_mul_of_nonneg_left hQa ha0.le
      exact this.trans_eq (by ring)
    linarith
  have hQW : Q ≤ W := by
    refine le_sqrt_of_sq_le ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hQaa hQ0.le
  have hNa2 : (N : ℝ) ≤ a ^ (α / 2) :=
    hNNm.trans (h2.trans (rpow_le_rpow (div_nonneg hsp.le (by positivity)) halo
      (half_pos hα).le))
  have hKeQ : Ke ≤ Q := by
    have := h3.trans (rpow_le_rpow (div_nonneg hsp.le (by positivity)) halo hα.le)
    linarith
  -- the box of grid points
  set n : ℕ := ⌈(3 * K + 10) * ℓ⌉₊ + 10 with hn
  have hnlo : (3 * K + 10) * ℓ + 10 ≤ n := by
    have := Nat.le_ceil ((3 * K + 10) * ℓ)
    rw [hn]
    push_cast
    linarith
  have hnhi : (n : ℝ) ≤ (3 * K + 22) * ℓ := by
    have h6 := (Nat.ceil_lt_add_one (show 0 ≤ (3 * K + 10) * ℓ by positivity)).le
    have e : (n : ℝ) = (⌈(3 * K + 10) * ℓ⌉₊ : ℝ) + 10 := by rw [hn]; push_cast; ring
    have e2 : (3 * K + 22) * ℓ = (3 * K + 10) * ℓ + 12 * ℓ := by ring
    linarith
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
  set Gp : Finset ℂ := insert 0 (insert (ℓ : ℂ) ((sqr n).image fun t => xc (cellAt 0 t))) with hGp
  have memGp : ∀ y : ℂ, y ∈ Gp ↔ (y = 0 ∨ y = ℓ ∨ ∃ t ∈ sqr n, y = xc (cellAt 0 t)) := by
    intro y
    simp only [hGp, Finset.mem_insert, Finset.mem_image, eq_comm]
  have G0 : (0 : ℂ) ∈ Gp := (memGp 0).2 (Or.inl rfl)
  have Gℓ : (ℓ : ℂ) ∈ Gp := (memGp _).2 (Or.inr (Or.inl rfl))
  -- the strips
  set U : Fin N → Set ℂ := fun i => {z | ((i : ℕ) = 0 ∨ ((i : ℕ) : ℝ) * a ≤ z.re) ∧
    ((i : ℕ) + 1 = N ∨ z.re < (((i : ℕ) : ℝ) + 1) * a)} with hU
  have hUm : ∀ i, MeasurableSet (U i) := by
    intro i
    simp only [hU, setOf_and, setOf_or]
    exact ((MeasurableSet.const _).union
      (measurableSet_le measurable_const Complex.measurable_re)).inter
      ((MeasurableSet.const _).union
        (measurableSet_lt Complex.measurable_re measurable_const))
  have hUd : Pairwise (Function.onFun Disjoint U) := by
    have key : ∀ i k : Fin N, (i : ℕ) < k → Disjoint (U i) (U k) := by
      intro i k hik
      refine Set.disjoint_left.2 fun z hi hk => ?_
      have hkN := k.2
      rcases hi.2 with h | h
      · omega
      rcases hk.1 with h' | h'
      · omega
      have : (((i : ℕ) : ℝ) + 1) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hik
      have := mul_le_mul_of_nonneg_right this ha0.le
      linarith
    intro i k hik
    rcases lt_or_gt_of_ne (fun h => hik (Fin.ext h) : (i : ℕ) ≠ k) with h | h
    · exact key i k h
    · exact (key k i h).symm
  have hUc : ⋃ i, U i = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    set m : ℕ := ⌊max z.re 0 / a⌋₊ with hm
    refine ⟨⟨min m (N - 1), by omega⟩, ?_, ?_⟩
    · change min m (N - 1) = 0 ∨ ((min m (N - 1) : ℕ) : ℝ) * a ≤ z.re
      rcases Nat.eq_zero_or_pos (min m (N - 1)) with h | h
      · exact Or.inl h
      refine Or.inr ?_
      have h6 : ((min m (N - 1) : ℕ) : ℝ) ≤ max z.re 0 / a :=
        le_trans (by exact_mod_cast min_le_left _ _)
          (Nat.floor_le (div_nonneg (le_max_right _ _) ha0.le))
      rw [le_div_iff₀ ha0] at h6
      have h7 : 0 < ((min m (N - 1) : ℕ) : ℝ) * a := mul_pos (by exact_mod_cast h) ha0
      rcases le_total z.re 0 with h8 | h8
      · rw [max_eq_right h8] at h6
        linarith
      · rwa [max_eq_left h8] at h6
    · change min m (N - 1) + 1 = N ∨ z.re < (((min m (N - 1) : ℕ) : ℝ) + 1) * a
      rcases le_or_gt (N - 1) m with h | h
      · left
        rw [min_eq_right h]
        omega
      right
      rw [min_eq_left h.le]
      have h6 := Nat.lt_floor_add_one (max z.re 0 / a)
      rw [← hm, div_lt_iff₀ ha0] at h6
      exact (le_max_left _ _).trans_lt h6
  set Pz := Measure.pi fun _ : Fin N => P with hPz
  set W' : (Fin N → Ω) → Set ℂ := strips ω U with hW'
  have hQP : IsPoissonProcess Pz W' := isPoisson_strips hω hUm hUd hUc
  have hSPz : Setting E μ Pz W' α s R := Setting.congr hS hω hQP hE
  have agree : ∀ (z : Fin N → Ω) (i : Fin N) (b : Ω) (w : ℂ), w ∉ U i →
      (w ∈ W' z ↔ w ∈ W' (update z i b)) := by
    intro z i b w hw
    simp only [hW', strips, mem_iUnion, mem_inter_iff]
    refine exists_congr fun k => and_congr_left fun hk => ?_
    rw [update_of_ne]
    rintro rfl
    exact hw hk
  -- the variables of the whole route
  obtain ⟨Gf, hGfm, hGfi, hGf⟩ := hpaths (Fin N → Ω) Pz W' hQP s R hSPz 0 1 norm_one a N ha6 hQa
    ((mul_le_mul_of_nonneg_right hB1l ha0.le).trans (by
      have := (le_div_iff₀ hB10).1 haB
      linarith)) hN1
  obtain ⟨Gb, hGbm, hGbi, hGb⟩ := hpaths (Fin N → Ω) Pz W' hQP s R hSPz (ℓ : ℂ) (-1)
    (by rw [norm_neg, norm_one]) a N ha6 hQa
    ((mul_le_mul_of_nonneg_right hB1l ha0.le).trans (by
      have := (le_div_iff₀ hB10).1 haB
      linarith)) hN1
  have ef : (0 : ℂ) + 1 * (((N : ℝ) * a : ℝ) : ℂ) = (ℓ : ℂ) := by rw [hNa, zero_add, one_mul]
  have eb : (ℓ : ℂ) + (-1) * (((N : ℝ) * a : ℝ) : ℂ) = 0 := by rw [hNa]; ring
  simp only [ef] at hGf
  simp only [eb] at hGb
  have hup := hupper (Fin N → Ω) Pz W' hQP μ hμ s R hSPz 0 1 norm_one a N (by linarith) has hN1
    hNa2
  simp only [ef] at hup
  rw [hNa] at hup
  set f : (Fin N → Ω) → ℝ := fun z => cst E μ (W' z) 0 (ℓ : ℂ) with hf
  have fm : Measurable f := (Rate.measurable_T hQP hE 0 (ℓ : ℂ)).div_const μ
  have f0 : ∀ z, 0 ≤ f z := fun z => cst_nonneg hμ0.le _ _
  set Y : (Fin N → Ω) → ℝ := fun z => max (f z - ℓ) 0 with hY
  set gu : (Fin N → Ω) → ℝ := fun z => exp (θ2 * Y z / Q) with hgu
  have gum : Measurable gu :=
    measurable_exp.comp ((((fm.sub_const _).max measurable_const).const_mul _).div_const _)
  have gui : Integrable gu Pz :=
    (lintegral_ofReal_ne_top_iff_integrable gum.aestronglyMeasurable
      (ae_of_all _ fun _ => (exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup)
  have gub : ∫ z, gu z ∂Pz ≤ C2 ^ N := by
    have h6 := hup
    change ∫⁻ z, ENNReal.ofReal (gu z) ∂Pz ≤ _ at h6
    rw [← ofReal_integral_eq_lintegral_ofReal gui (ae_of_all _ fun _ => (exp_pos _).le)] at h6
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith) _)).1 h6
  have toR : ∀ (G : (Fin N → Ω) → ℝ≥0∞) (C : ℝ), 0 ≤ C → AEMeasurable G Pz →
      ∫⁻ z, G z ∂Pz ≤ ENNReal.ofReal C → Integrable (fun z => (G z).toReal) Pz ∧
        ∫ z, (G z).toReal ∂Pz ≤ C ∧ ∀ᵐ z ∂Pz, G z < ⊤ := by
    intro G C hC hm hi
    have hne : ∫⁻ z, G z ∂Pz ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
    have hlt := ae_lt_top' hm hne
    refine ⟨integrable_toReal_of_lintegral_ne_top hm hne, ?_, hlt⟩
    rw [integral_toReal hm hlt]
    exact ENNReal.toReal_le_of_le_ofReal hC hi
  obtain ⟨gfi, gfb, gft⟩ := toR Gf _ (pow_nonneg (by linarith) _) hGfm hGfi
  obtain ⟨gbi, gbb, gbt⟩ := toR Gb _ (pow_nonneg (by linarith) _) hGbm hGbi
  obtain ⟨lfi, lfb⟩ := moment_log6 gfi (fun _ => ENNReal.toReal_nonneg) hC1 hN1 gfb
  obtain ⟨lbi, lbb⟩ := moment_log6 gbi (fun _ => ENNReal.toReal_nonneg) hC1 hN1 gbb
  obtain ⟨lui, lub⟩ := moment_log6 gui (fun _ => (exp_pos _).le) hC2 hN1 gub
  rw [← hm1] at lfb lbb
  rw [← hm2] at lub
  set lf : (Fin N → Ω) → ℝ := fun z => log (exp 1 + (Gf z).toReal) with hlf
  set lb : (Fin N → Ω) → ℝ := fun z => log (exp 1 + (Gb z).toReal) with hlb
  set lu : (Fin N → Ω) → ℝ := fun z => log (exp 1 + gu z) with hlu
  have he1 : (1 : ℝ) ≤ exp 1 := one_le_exp zero_le_one
  have lf0 : ∀ z, 0 ≤ lf z := fun z =>
    log_nonneg (le_add_of_le_of_nonneg he1 ENNReal.toReal_nonneg)
  have lb0 : ∀ z, 0 ≤ lb z := fun z =>
    log_nonneg (le_add_of_le_of_nonneg he1 ENNReal.toReal_nonneg)
  have lu0 : ∀ z, 0 ≤ lu z := fun z => log_nonneg (le_add_of_le_of_nonneg he1 (exp_pos _).le)
  set Λ : (Fin N → Ω) → ℝ := fun z => 1 + lf z / κ + lb z / κ + 2 * τ / κ * lu z with hΛ
  have Λ1 : ∀ z, 1 ≤ Λ z := by
    intro z
    have h6 := div_nonneg (lf0 z) hκ.le
    have h7 := div_nonneg (lb0 z) hκ.le
    have h8 : 0 ≤ 2 * τ / κ * lu z := mul_nonneg (div_nonneg (by linarith) hκ.le) (lu0 z)
    simp only [hΛ]
    linarith
  have Λm : AEMeasurable Λ Pz := by
    have m1' : AEMeasurable lf Pz :=
      measurable_log.comp_aemeasurable (gfi.aemeasurable.const_add _)
    have m2' : AEMeasurable lb Pz :=
      measurable_log.comp_aemeasurable (gbi.aemeasurable.const_add _)
    have m3' : AEMeasurable lu Pz :=
      measurable_log.comp_aemeasurable (gui.aemeasurable.const_add _)
    exact (((m1'.div_const κ).const_add 1).add (m2'.div_const κ)).add (m3'.const_mul _)
  set Λ6 : (Fin N → Ω) → ℝ := fun z => Λ z ^ 6 / (N : ℝ) ^ 6 with hΛ6
  have hN6 : (0 : ℝ) < (N : ℝ) ^ 6 := pow_pos hNpos _
  have hN61 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hN1)
  set Λb : (Fin N → Ω) → ℝ := fun z =>
    1024 * (1 + lf z ^ 6 / κ ^ 6 + lb z ^ 6 / κ ^ 6 + (2 * τ / κ) ^ 6 * lu z ^ 6) with hΛb
  have Λbd : ∀ z, Λ z ^ 6 ≤ Λb z := by
    intro z
    have h6 := add4_pow6 zero_le_one (div_nonneg (lf0 z) hκ.le) (div_nonneg (lb0 z) hκ.le)
      (mul_nonneg (div_nonneg (show 0 ≤ 2 * τ by linarith) hκ.le) (lu0 z))
    rw [one_pow, div_pow, div_pow, mul_pow] at h6
    exact h6
  have Λbi : Integrable Λb Pz :=
    ((((integrable_const 1).add (lfi.div_const _)).add (lbi.div_const _)).add
      (lui.const_mul _)).const_mul _
  have Λbb : ∫ z, Λb z ∂Pz ≤ cΛ * (N : ℝ) ^ 6 := by
    have e : ∫ z, Λb z ∂Pz = 1024 * (1 + (∫ z, lf z ^ 6 ∂Pz) / κ ^ 6
        + (∫ z, lb z ^ 6 ∂Pz) / κ ^ 6 + (2 * τ / κ) ^ 6 * ∫ z, lu z ^ 6 ∂Pz) := by
      have i1 : Integrable (fun z => (1 : ℝ) + lf z ^ 6 / κ ^ 6) Pz :=
        (integrable_const 1).add (lfi.div_const _)
      have i2 : Integrable (fun z => 1 + lf z ^ 6 / κ ^ 6 + lb z ^ 6 / κ ^ 6) Pz :=
        i1.add (lbi.div_const _)
      simp only [hΛb]
      rw [integral_const_mul, integral_add i2 (lui.const_mul _), integral_add i1 (lbi.div_const _),
        integral_add (integrable_const _) (lfi.div_const _), integral_div, integral_div,
        integral_const_mul]
      simp [hlf, hlb, hlu]
    rw [e, hcΛ]
    have h6 := div_le_div_of_nonneg_right lfb (pow_nonneg hκ.le 6)
    have h7 := div_le_div_of_nonneg_right lbb (pow_nonneg hκ.le 6)
    have h8 := mul_le_mul_of_nonneg_left lub (show 0 ≤ (2 * τ / κ) ^ 6 by positivity)
    have e1 : m1 * (N : ℝ) ^ 6 / κ ^ 6 = m1 / κ ^ 6 * (N : ℝ) ^ 6 := by ring
    rw [e1] at h6 h7
    rw [← mul_assoc ((2 * τ / κ) ^ 6)] at h8
    have e2 : 1024 * (1 + m1 / κ ^ 6 + m1 / κ ^ 6 + (2 * τ / κ) ^ 6 * m2) * (N : ℝ) ^ 6
        = 1024 * ((N : ℝ) ^ 6 + m1 / κ ^ 6 * (N : ℝ) ^ 6 + m1 / κ ^ 6 * (N : ℝ) ^ 6
          + (2 * τ / κ) ^ 6 * m2 * (N : ℝ) ^ 6) := by ring
    rw [e2]
    linarith
  have Λ6m : AEStronglyMeasurable Λ6 Pz := ((Λm.pow_const 6).div_const _).aestronglyMeasurable
  have Λ60 : ∀ z, 0 ≤ Λ6 z := fun z =>
    div_nonneg (pow_nonneg (zero_le_one.trans (Λ1 z)) _) hN6.le
  have Λ6i : Integrable Λ6 Pz := by
    refine (Λbi.div_const ((N : ℝ) ^ 6)).mono' Λ6m (ae_of_all _ fun z => ?_)
    rw [norm_of_nonneg (Λ60 z)]
    exact div_le_div_of_nonneg_right (Λbd z) hN6.le
  have Λ6b : ∫ z, Λ6 z ∂Pz ≤ cΛ := by
    refine (integral_mono Λ6i (Λbi.div_const _) fun z =>
      div_le_div_of_nonneg_right (Λbd z) hN6.le).trans ?_
    rw [integral_div, div_le_iff₀ hN6]
    exact Λbb
  set lJ : (Fin N → Ω) → ℝ := fun z => log (1 + 2 * Λ z) with hlJ
  have h3N : (3 : ℝ) ≤ 3 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hlN : 1 ≤ log (3 * N) := by
    rw [← log_exp 1]
    refine log_le_log (exp_pos _) (le_trans ?_ h3N)
    exact exp_one_lt_d9.le.trans (by norm_num)
  have lJ0 : ∀ z, 0 ≤ lJ z := fun z => log_nonneg (by linarith [Λ1 z])
  have lJd : ∀ z, lJ z ^ 2 ≤ 2 * log (3 * N) ^ 2 + 2 + 2 * Λ6 z := by
    intro z
    have hΛ1 := Λ1 z
    have h6 : lJ z ≤ log (3 * N) + Λ z / N := by
      have h7 : lJ z ≤ log (3 * Λ z) := log_le_log (by linarith) (by linarith)
      have e : 3 * Λ z = 3 * N * (Λ z / N) := by field_simp
      rw [e, log_mul (by positivity) (div_pos (by linarith) hNpos).ne'] at h7
      have h8 := log_le_sub_one_of_pos (div_pos (by linarith : 0 < Λ z) hNpos)
      linarith
    have h9 := pow_le_pow_left₀ (lJ0 z) h6 2
    have h10 : (Λ z / N) ^ 2 ≤ 1 + Λ6 z := by
      have e : Λ6 z = (Λ z / N) ^ 6 := by simp only [hΛ6, div_pow]
      rw [e]
      have h11 : 0 ≤ Λ z / N := div_nonneg (by linarith) hNpos.le
      rcases le_total (Λ z / N) 1 with h | h
      · have := pow_le_one₀ (n := 2) h11 h
        have := pow_nonneg h11 6
        linarith
      · have := pow_le_pow_right₀ h (show 2 ≤ 6 by norm_num)
        linarith
    have h12 := two_mul_le_add_sq (log (3 * N)) (Λ z / N)
    rw [add_sq] at h9
    linarith
  have lJm : AEStronglyMeasurable (fun z => lJ z ^ 2) Pz :=
    ((measurable_log.comp_aemeasurable ((Λm.const_mul 2).const_add 1)).pow_const
      2).aestronglyMeasurable
  have lJbi : Integrable (fun z => 2 * log (3 * N) ^ 2 + 2 + 2 * Λ6 z) Pz :=
    (integrable_const _).add (Λ6i.const_mul _)
  have lJi : Integrable (fun z => lJ z ^ 2) Pz :=
    lJbi.mono' lJm (ae_of_all _ fun z => by
      rw [norm_of_nonneg (sq_nonneg _)]
      exact lJd z)
  have lJb : ∫ z, lJ z ^ 2 ∂Pz ≤ (4 + 2 * cΛ) * log (3 * N) ^ 2 := by
    refine (integral_mono lJi lJbi lJd).trans ?_
    rw [integral_add (integrable_const _) (Λ6i.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have h6 : (1 : ℝ) ≤ log (3 * N) ^ 2 := one_le_pow₀ hlN
    have h7 := le_mul_of_one_le_right (show 0 ≤ 2 + 2 * cΛ by positivity) h6
    linarith
  -- the variables of the single steps
  set ctr : ℕ → ℤ → ℂ := fun i j => ⟨((i - 1 : ℕ) : ℝ) * a, j * W⟩ with hctr
  set ctr' : ℕ → ℤ → ℂ := fun i k => ⟨((N - (N - 2 - i) : ℕ) : ℝ) * a, k * W⟩ with hctr'
  have stepZ : ∀ (i : ℕ) (j d : ℤ), ∃ Z : (Fin N → Ω) → ℝ, ExpBound Pz Z (Cz * Q) ∧
      (i < N → |(d : ℝ)| * W ≤ 12 * μ * a → ∀ᵐ z ∂Pz, ∀ y y' : ℂ,
        dist y (ctr i j) ≤ 2 * W → dist y' (ctr' i (j + d)) ≤ 2 * W →
        (nearest (W' z) y).Subsingleton → (nearest (W' z) y').Subsingleton →
          |cst E μ (W' z) y y' - dist y y'| ≤ Z z) := by
    intro i j d
    have triv : ExpBound Pz (fun _ => (0 : ℝ)) (Cz * Q) := by
      refine ⟨mul_pos hCz0 hQ0, aestronglyMeasurable_const, integrable_const _, ?_⟩
      simp
    by_cases hc : i < N ∧ |(d : ℝ)| * W ≤ 12 * μ * a
    swap
    · exact ⟨_, triv, fun hi hd => absurd ⟨hi, hd⟩ hc⟩
    obtain ⟨hi, hd⟩ := hc
    set c : ℂ := ctr i j with hc
    set c1 : ℂ := ctr' i (j + d) with hc1
    set σ : ℝ := dist c c1 with hσ
    set Δ : ℕ := (N - (N - 2 - i)) - (i - 1) with hΔ
    have hΔ1 : 1 ≤ Δ := by omega
    have hΔ3 : Δ ≤ 3 := by omega
    have hΔR1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
    have hΔR3 : (Δ : ℝ) ≤ 3 := by exact_mod_cast hΔ3
    have ecc : c1 - c = ⟨(Δ : ℝ) * a, (d : ℝ) * W⟩ := by
      have e : (Δ : ℝ) = ((N - (N - 2 - i) : ℕ) : ℝ) - ((i - 1 : ℕ) : ℝ) := by
        rw [hΔ, Nat.cast_sub (by omega : i - 1 ≤ N - (N - 2 - i))]
      apply Complex.ext
      · simp only [hc, hc1, hctr, hctr', Complex.sub_re, e]; ring
      · simp only [hc, hc1, hctr, hctr', Complex.sub_im]; push_cast; ring
    have eσ : σ = ‖(⟨(Δ : ℝ) * a, (d : ℝ) * W⟩ : ℂ)‖ := by
      rw [hσ, dist_comm, dist_eq_norm, ecc]
    have hσlo : a ≤ σ := by
      rw [eσ]
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      change a ≤ |(Δ : ℝ) * a|
      rw [abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left ha0.le hΔR1
    have hσhi : σ ≤ 15 * μ * a := by
      rw [eσ]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |(Δ : ℝ) * a| + |(d : ℝ) * W| ≤ 15 * μ * a
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hW0]
      have h6 := mul_le_mul_of_nonneg_right hΔR3 ha0.le
      have h7 := mul_le_mul_of_nonneg_right hμ ha0.le
      linarith
    have hσ0 : 0 < σ := ha0.trans_le hσlo
    set fd : ℂ := (c1 - c) / (σ : ℂ) with hfd
    have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
    have hfd1 : ‖fd‖ = 1 := by
      rw [hfd, norm_div, Complex.norm_real, norm_of_nonneg hσ0.le, ← dist_eq_norm, dist_comm,
        div_self hσ0.ne']
    have hfdσ : fd * (σ : ℂ) = c1 - c := by rw [hfd, div_mul_cancel₀ _ hσC]
    have hff : fd * (starRingEnd ℂ) fd = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hfd1]
      simp
    have hσs : 9 / 8 * σ ≤ s := by
      have h6 := (le_div_iff₀ hB10).1 haB
      have h7 := mul_le_mul_of_nonneg_left (show 256 * μ ≤ B1 by linarith) ha0.le
      have : 0 ≤ μ * a := by positivity
      linarith
    obtain ⟨Z, hZ, hZb⟩ := hfirst (Fin N → Ω) Pz W' hQP μ hμ s R hSPz c fd hfd1 σ
      (by linarith) hσs
    have hQσ : Qs α s R σ ≤ 15 * μ * Q := by
      refine (Qs_mono hα.le hsp hR0.le hσ0.le hσhi).trans ?_
      rw [Qs_mul hsp (by positivity) ha0.le, ← hQ]
      refine mul_le_mul_of_nonneg_right ?_ hQ0.le
      have := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 15 * μ by linarith)
        (show α ≤ 1 by linarith)
      rwa [rpow_one] at this
    have hQQσ : Q ≤ Qs α s R σ := Qs_mono hα.le hsp hR0.le ha0.le hσlo
    have hZ' : ExpBound Pz Z (Cz * Q) := by
      refine hZ.mono ?_
      rw [hCz, mul_assoc]
      exact mul_le_mul_of_nonneg_left hQσ hCf.le
    refine ⟨Z, hZ', fun _ _ => hZb.mono fun z hz y y' hy hy' nu nv => ?_⟩
    set w : ℂ := (starRingEnd ℂ) fd * (y - c) with hw
    set w' : ℂ := (starRingEnd ℂ) fd * (y' - c1) with hw'
    have nw : ‖w‖ ≤ 2 * W := by
      rw [hw, norm_mul, Complex.norm_conj, hfd1, one_mul, ← dist_eq_norm]
      exact hy
    have nw' : ‖w'‖ ≤ 2 * W := by
      rw [hw', norm_mul, Complex.norm_conj, hfd1, one_mul, ← dist_eq_norm]
      exact hy'
    have ez : c + fd * ⟨w.re, w.im⟩ = y := by
      rw [Complex.eta, hw, ← mul_assoc, hff, one_mul, add_sub_cancel]
    have ez' : c + fd * ⟨σ + w'.re, w'.im⟩ = y' := by
      have e1 : (⟨σ + w'.re, w'.im⟩ : ℂ) = (σ : ℂ) + w' := by
        apply Complex.ext <;> simp
      rw [e1, mul_add, hfdσ, hw', ← mul_assoc, hff, one_mul]
      ring
    have hWσ : 2 * W ≤ 2 * √(σ * Qs α s R σ) := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [hW]
      exact sqrt_le_sqrt (mul_le_mul hσlo hQQσ hQ0.le hσ0.le)
    have hWσ' : 2 * W ≤ σ / 256 := by linarith
    have hfb := hz w.re w.im w'.re w'.im
      (((Complex.abs_re_le_norm w).trans nw).trans hWσ')
      (((Complex.abs_im_le_norm w).trans nw).trans hWσ)
      (((Complex.abs_re_le_norm w').trans nw').trans hWσ')
      (((Complex.abs_im_le_norm w').trans nw').trans hWσ)
    rw [ez, ez'] at hfb
    exact hfb nu nv
  choose Z hZ hZb using stepZ
  set GM : ℕ → (Fin N → Ω) → ℝ≥0∞ := fun i z =>
    ∑' p : ℤ × ℤ, ENNReal.ofReal (exp (|Z i p.1 p.2 z| / (Cz * Q)) * (wgt p.1 * wgt p.2))
    with hGM
  have GMm : ∀ (i : ℕ) (p : ℤ × ℤ), AEMeasurable (fun z => ENNReal.ofReal
      (exp (|Z i p.1 p.2 z| / (Cz * Q)) * (wgt p.1 * wgt p.2))) Pz := fun i p =>
    ((aesm_exp_abs (hZ i p.1 p.2).meas _).aemeasurable.mul_const _).ennreal_ofReal
  have GMi : ∀ i, ∫⁻ z, GM i z ∂Pz ≤ ENNReal.ofReal (2 * S2) := by
    intro i
    simp only [hGM]
    rw [lintegral_tsum (GMm i), hS2, ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg
        (fun p => mul_nonneg zero_le_two (mul_pos (wgt_pos _) (wgt_pos _)).le) (hS2s.mul_left 2)]
    refine ENNReal.tsum_le_tsum fun p => ?_
    have h6 := hZ i p.1 p.2
    have hw := (mul_pos (wgt_pos p.1) (wgt_pos p.2)).le
    rw [← ofReal_integral_eq_lintegral_ofReal (h6.integrable.mul_const _)
      (ae_of_all _ fun _ => mul_nonneg (exp_pos _).le hw), integral_mul_const]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h6.le_two hw)
  have GMae : ∀ i, AEMeasurable (GM i) Pz := fun i => by
    simp only [hGM]
    exact aemeasurable_series (GMm i)
  set lM : ℕ → (Fin N → Ω) → ℝ := fun i z => log (exp 1 + (GM i z).toReal) with hlM
  have lMd : ∀ i z, lM i z ^ 2 ≤ 4 * (exp 1 + (GM i z).toReal) := fun i z =>
    sq_log_le (le_add_of_le_of_nonneg he1 ENNReal.toReal_nonneg)
  have lMall : ∀ i, Integrable (fun z => lM i z ^ 2) Pz ∧ ∫ z, lM i z ^ 2 ∂Pz ≤ mM := by
    intro i
    obtain ⟨mi, mb, -⟩ := toR (GM i) (2 * S2) (by positivity) (GMae i) (GMi i)
    have bi : Integrable (fun z => 4 * (exp 1 + (GM i z).toReal)) Pz :=
      ((integrable_const _).add mi).const_mul _
    have m : AEStronglyMeasurable (fun z => lM i z ^ 2) Pz :=
      ((measurable_log.comp_aemeasurable (mi.aemeasurable.const_add _)).pow_const
        2).aestronglyMeasurable
    have ii : Integrable (fun z => lM i z ^ 2) Pz :=
      bi.mono' m (ae_of_all _ fun z => by
        rw [norm_of_nonneg (sq_nonneg _)]
        exact lMd i z)
    refine ⟨ii, (integral_mono ii bi (lMd i)).trans ?_⟩
    rw [integral_const_mul, integral_add (integrable_const _) mi, hmM]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  -- the bad event
  set Good : (Fin N → Ω) → Prop := fun z => AllOcc (W' z) 0 n (W / 100) ∧
    (∀ t ∈ sqr n, RoadErr E (W' z) (cellAt 0 t) Q) ∧
    ∀ y ∈ Gp, ∀ y' ∈ Gp, Rate.T E (W' z) y y' ≤ K * (dist y y' + Q) with hGood
  set Bd : Set (Fin N → Ω) := toMeasurable Pz {z | ¬ Good z} with hBd
  have Bdm : MeasurableSet Bd := measurableSet_toMeasurable _ _
  have hcard : ((sqr n).card : ℝ) ≤ 9 * (n : ℝ) ^ 2 := by
    rw [card_sqr]
    push_cast
    have := pow_le_pow_left₀ (by positivity) (show (2 * n + 1 : ℝ) ≤ 3 * n by linarith) 2
    exact this.trans_eq (by ring)
  have hGpc : (Gp.card : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by
    have h6 : Gp.card ≤ (sqr n).card + 2 := by
      rw [hGp]
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      exact Nat.add_le_add_right Finset.card_image_le 1
    have h7 : (Gp.card : ℝ) ≤ (sqr n).card + 2 := by exact_mod_cast h6
    have h8 := pow_le_pow_left₀ (by norm_num) hn10 2
    linarith
  have PB : Pz Bd ≤ ENNReal.ofReal (Cb * (n : ℝ) ^ 4 * exp (-cm * a ^ α)) := by
    set e0 : ℝ := exp (-cm * a ^ α) with he0
    have expo : ∀ t : ℝ, cm * a ^ α ≤ t → exp (-t) ≤ e0 := fun t ht => by
      rw [he0, neg_mul]
      exact exp_le_exp.2 (neg_le_neg ht)
    have haα : 0 ≤ a ^ α := rpow_nonneg ha0.le _
    have b1 : Pz {z | ¬ AllOcc (W' z) 0 n (W / 100)}
        ≤ ENNReal.ofReal (9 * (n : ℝ) ^ 2 * (1681 * e0)) := by
      refine (measure_not_allOcc hQP 0 n (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h6 : exp (-(W / 100) ^ 2) ≤ e0 := by
        refine expo _ ?_
        have e : (W / 100) ^ 2 = 1 / 10000 * (a * Q) := by rw [div_pow, hW2]; ring
        rw [e]
        refine mul_le_mul (hcm ▸ min_le_left _ _) ?_ haα (by norm_num)
        exact haQ.trans (le_mul_of_one_le_left hQ0.le (by linarith))
      have h7 := pow_le_pow_left₀ (by positivity) (show (2 * n + 1 : ℝ) ≤ 3 * n by linarith) 2
      have e : (3 * (n : ℝ)) ^ 2 = 9 * (n : ℝ) ^ 2 := by ring
      rw [e] at h7
      refine mul_le_mul h7 ?_ (by positivity) (by positivity)
      rw [show (41 : ℝ) ^ 2 = 1681 by norm_num]
      exact mul_le_mul_of_nonneg_left h6 (by norm_num)
    have b2 : ∀ t : ℤ × ℤ, Pz {z | ¬ RoadErr E (W' z) (cellAt 0 t) Q}
        ≤ ENNReal.ofReal (Be * exp (2 * ce) * e0) := by
      intro t
      obtain ⟨er, -, -, herc, hert⟩ := hroad (Fin N → Ω) Pz W' hQP E hE (cellAt 0 t)
      set k : ℕ := ⌊Q / Ke⌋₊ - 1 with hk
      have hfl : 1 ≤ ⌊Q / Ke⌋₊ := Nat.le_floor (by
        rw [Nat.cast_one, one_le_div hKe]; exact hKeQ)
      have hk1 : (k : ℝ) + 1 = ⌊Q / Ke⌋₊ := by
        have : k + 1 = ⌊Q / Ke⌋₊ := by omega
        exact_mod_cast this
      have hkQ : Ke * (k + 1) ≤ Q := by
        rw [hk1, mul_comm, ← le_div_iff₀ hKe]
        exact Nat.floor_le (div_nonneg hQ0.le hKe.le)
      have sub : ∀ᵐ z ∂Pz, ¬ RoadErr E (W' z) (cellAt 0 t) Q → Ke * (k + 1) < er z := by
        filter_upwards [herc] with z hz hbad
        refine hkQ.trans_lt ?_
        by_contra hcon
        rw [not_lt] at hcon
        refine hbad fun x hx y w hxy hw hwd => ?_
        obtain ⟨p, hp, hpl⟩ := hz x hx y w hxy hw hwd
        exact ⟨p, hp, hpl.trans hcon⟩
      have sub' : {z | ¬ RoadErr E (W' z) (cellAt 0 t) Q} ≤ᵐ[Pz] {z | Ke * (k + 1) < er z} := by
        filter_upwards [sub] with z hz
        exact hz
      refine (measure_mono_ae sub').trans ((hert k).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hBe.le
      have h6 := (Nat.lt_floor_add_one (Q / Ke)).le
      have h7 : Q / Ke - 2 ≤ k := by linarith
      have h8 := mul_le_mul_of_nonneg_left h7 hce.le
      have h9 : cm * a ^ α ≤ ce * (Q / Ke) := by
        have e : ce * (Q / Ke) = ce / Ke * Q := by ring
        rw [e]
        exact mul_le_mul (hcm ▸ (min_le_right _ _).trans (min_le_left _ _)) haQ haα
          (div_pos hce hKe).le
      have h10 := expo _ h9
      refine le_trans (exp_le_exp.2 (show -ce * (k : ℝ) ≤ 2 * ce + -(ce * (Q / Ke)) by
        rw [neg_mul]; linarith)) ?_
      rw [exp_add]
      exact mul_le_mul_of_nonneg_left h10 (exp_pos _).le
    have b3 : ∀ y y' : ℂ, Pz {z | ¬ Rate.T E (W' z) y y' ≤ K * (dist y y' + Q)}
        ≤ ENNReal.ofReal (Bk * e0) := by
      intro y y'
      refine (measure_mono fun z hz => ?_).trans
        ((hlin (Fin N → Ω) Pz W' hQP E hE y y' Q hQ1).trans (ENNReal.ofReal_le_ofReal ?_))
      · change K0 * (dist y y' + Q) < Rate.T E (W' z) y y'
        refine lt_of_le_of_lt ?_ (not_le.1 hz)
        exact mul_le_mul_of_nonneg_right hKK (add_nonneg dist_nonneg hQ0.le)
      · refine mul_le_mul_of_nonneg_left ?_ hBk.le
        rw [neg_mul]
        refine expo _ ?_
        exact mul_le_mul (hcm ▸ (min_le_right _ _).trans (min_le_right _ _)) haQ haα hck.le
    have sub : {z | ¬ Good z} ⊆ {z | ¬ AllOcc (W' z) 0 n (W / 100)}
        ∪ (⋃ t ∈ sqr n, {z | ¬ RoadErr E (W' z) (cellAt 0 t) Q})
        ∪ (⋃ p ∈ Gp ×ˢ Gp, {z | ¬ Rate.T E (W' z) p.1 p.2 ≤ K * (dist p.1 p.2 + Q)}) := by
      intro z hz
      by_contra hcon
      simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
      obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
      refine hz ⟨not_not.1 c1, fun t ht => not_not.1 (c2 t ht), fun y hy y' hy' => ?_⟩
      exact not_not.1 (c3 (y, y') (Finset.mem_product.2 ⟨hy, hy'⟩))
    have he00 : 0 ≤ e0 := (exp_pos _).le
    have s2 : Pz (⋃ t ∈ sqr n, {z | ¬ RoadErr E (W' z) (cellAt 0 t) Q})
        ≤ ENNReal.ofReal (9 * (n : ℝ) ^ 2 * (Be * exp (2 * ce) * e0)) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun t _ => b2 t).trans ?_
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
    have s3 : Pz (⋃ p ∈ Gp ×ˢ Gp, {z | ¬ Rate.T E (W' z) p.1 p.2 ≤ K * (dist p.1 p.2 + Q)})
        ≤ ENNReal.ofReal (100 * (n : ℝ) ^ 4 * (Bk * e0)) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => b3 p.1 p.2).trans ?_
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [Finset.card_product, Nat.cast_mul]
      refine (mul_le_mul hGpc hGpc (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hBd, measure_toMeasurable]
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add ((measure_union_le _ _).trans (add_le_add b1 s2)) s3).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h6 := mul_le_mul_of_nonneg_right h24 (show 0 ≤ 9 * 1681 * e0 by positivity)
    have h7 := mul_le_mul_of_nonneg_right h24
      (show 0 ≤ 9 * (Be * exp (2 * ce)) * e0 by positivity)
    have e : Cb * (n : ℝ) ^ 4 * e0 = (n : ℝ) ^ 4 * (9 * 1681 * e0)
        + (n : ℝ) ^ 4 * (9 * (Be * exp (2 * ce)) * e0) + 100 * (n : ℝ) ^ 4 * (Bk * e0) := by
      rw [hCb]; ring
    linarith
  have PBr : Pz.real Bd * ℓ ^ 4 ≤ 1 := by
    have h6 : Pz.real Bd ≤ Cb * (n : ℝ) ^ 4 * exp (-cm * a ^ α) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) PB
    have h7 : exp (-cm * a ^ α) ≤ exp (-c' * s ^ α) := by
      refine exp_le_exp.2 ?_
      rw [neg_mul, neg_mul]
      refine neg_le_neg ?_
      have h8 := rpow_le_rpow (div_nonneg hsp.le (by positivity)) halo hα.le
      rw [div_rpow hsp.le (by positivity)] at h8
      have e : c' * s ^ α = cm * (s ^ α / (2 * B1) ^ α) := by rw [hc']; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h8 hcm0.le
    have h9 : ℓ ≤ B * s := hLB
    have h10 : (n : ℝ) ^ 4 * ℓ ^ 4 ≤ (3 * K + 22) ^ 4 * B ^ 8 * s ^ 8 := by
      have h11 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnhi 4
      have h12 := pow_le_pow_left₀ hℓ0.le h9 8
      refine (mul_le_mul_of_nonneg_right h11 (pow_nonneg hℓ0.le 4)).trans ?_
      have e1 : ((3 * K + 22) * ℓ) ^ 4 * ℓ ^ 4 = (3 * K + 22) ^ 4 * ℓ ^ 8 := by ring
      have e2 : (3 * K + 22) ^ 4 * B ^ 8 * s ^ 8 = (3 * K + 22) ^ 4 * (B * s) ^ 8 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h12 (by positivity)
    refine (mul_le_mul_of_nonneg_right h6 (pow_nonneg hℓ0.le 4)).trans (le_trans ?_ h4)
    have e1 : Cb * (n : ℝ) ^ 4 * exp (-cm * a ^ α) * ℓ ^ 4
        = Cb * ((n : ℝ) ^ 4 * ℓ ^ 4) * exp (-cm * a ^ α) := by ring
    have e2 : Db * (s ^ 8 * exp (-c' * s ^ α))
        = Cb * ((3 * K + 22) ^ 4 * B ^ 8 * s ^ 8) * exp (-c' * s ^ α) := by rw [hDb]; ring
    rw [e1, e2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h10 hCb0.le) h7 (exp_pos _).le (by positivity)
  -- the fourth moment
  set δ : ℝ := (ℓ ^ 4)⁻¹ with hδ
  have hδ0 : 0 < δ := inv_pos.2 (pow_pos hℓ0 _)
  have f4 : Integrable (fun z => f z ^ 4) Pz ∧ δ * ∫ z, f z ^ 4 ∂Pz ≤ mT := by
    set T : (Fin N → Ω) → ℝ := fun z => Rate.T E (W' z) 0 (ℓ : ℂ) with hT
    have d0ℓ : dist (0 : ℂ) (ℓ : ℂ) = ℓ := by
      rw [dist_zero_left, Complex.norm_real, norm_of_nonneg hℓ0.le]
    have hb : ExpBound Pz T (Ct * (ℓ + 1)) := by
      refine htail (Fin N → Ω) Pz T ℓ (Rate.measurable_T hQP hE 0 (ℓ : ℂ))
        (fun _ => Rate.T_nonneg _ _) hℓ0.le fun t ht => ?_
      have := hlin (Fin N → Ω) Pz W' hQP E hE 0 (ℓ : ℂ) t ht
      rwa [d0ℓ] at this
    set A0 : ℝ := Ct * (ℓ + 1) with hA0
    have hA00 : 0 < A0 := hb.pos
    have pt : ∀ z, f z ^ 4 ≤ 24 * A0 ^ 4 * exp (|T z| / A0) := by
      intro z
      have h6 : f z ≤ |T z| := by
        rw [abs_of_nonneg (show 0 ≤ T z from Rate.T_nonneg _ _)]
        exact div_le_self (show 0 ≤ T z from Rate.T_nonneg _ _) hμ
      have h7 := pow_div_factorial_le_exp (|T z| / A0) (div_nonneg (abs_nonneg _) hA00.le) 4
      rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (pow_pos hA00 _)] at h7
      refine (pow_le_pow_left₀ (f0 z) h6 4).trans (h7.trans_eq ?_)
      norm_num [Nat.factorial]
      ring
    have bi := hb.integrable.const_mul (24 * A0 ^ 4)
    have ii : Integrable (fun z => f z ^ 4) Pz :=
      bi.mono' (fm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [norm_of_nonneg (pow_nonneg (f0 z) _)]
        exact pt z)
    refine ⟨ii, ?_⟩
    have h6 : ∫ z, f z ^ 4 ∂Pz ≤ 24 * A0 ^ 4 * 2 := by
      refine (integral_mono ii bi pt).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb.le_two (by positivity)
    have h7 : A0 ^ 4 ≤ 16 * Ct ^ 4 * ℓ ^ 4 := by
      have h8 : A0 ≤ 2 * Ct * ℓ := by
        have := mul_le_mul_of_nonneg_left (show ℓ + 1 ≤ 2 * ℓ by linarith) hCt.le
        linarith
      refine (pow_le_pow_left₀ hA00.le h8 4).trans_eq (by ring)
    rw [hδ, inv_mul_le_iff₀ (pow_pos hℓ0 _), hmT]
    have e : ℓ ^ 4 * (768 * Ct ^ 4) = 48 * (16 * Ct ^ 4 * ℓ ^ 4) := by ring
    linarith
  -- the majorant
  set H : ℕ → (Fin N → Ω) → ℝ := fun i z =>
    Q ^ 2 * (5 * Cz ^ 2 * lM i z ^ 2 + 320 * Cz ^ 2 * lJ z ^ 2 + 80 + 80 * K ^ 2 * Λ6 z)
      + δ * f z ^ 4 + Bd.indicator (fun _ => 1 / (4 * δ)) z with hH
  have Hq0 : ∀ i z, 0 ≤ Q ^ 2 * (5 * Cz ^ 2 * lM i z ^ 2 + 320 * Cz ^ 2 * lJ z ^ 2 + 80
      + 80 * K ^ 2 * Λ6 z) := by
    intro i z
    have := Λ60 z
    positivity
  have Hi0 : ∀ z, 0 ≤ Bd.indicator (fun _ => 1 / (4 * δ)) z := fun z =>
    indicator_nonneg (fun _ _ => by positivity) z
  have H0 : ∀ i z, 0 ≤ H i z := fun i z =>
    add_nonneg (add_nonneg (Hq0 i z) (mul_nonneg hδ0.le (pow_nonneg (f0 z) _))) (Hi0 z)
  have Hall : ∀ i, Integrable (H i) Pz ∧ ∫ z, H i z ∂Pz ≤ A' * Q ^ 2 * log (3 * N) ^ 2 := by
    intro i
    obtain ⟨li, lbnd⟩ := lMall i
    have i1 : Integrable (fun z => 5 * Cz ^ 2 * lM i z ^ 2) Pz := li.const_mul _
    have i2 : Integrable (fun z => 320 * Cz ^ 2 * lJ z ^ 2) Pz := lJi.const_mul _
    have i3 : Integrable (fun z => 80 * K ^ 2 * Λ6 z) Pz := Λ6i.const_mul _
    have i12 : Integrable (fun z => 5 * Cz ^ 2 * lM i z ^ 2 + 320 * Cz ^ 2 * lJ z ^ 2) Pz :=
      i1.add i2
    have i123 : Integrable (fun z => 5 * Cz ^ 2 * lM i z ^ 2 + 320 * Cz ^ 2 * lJ z ^ 2 + 80) Pz :=
      i12.add (integrable_const _)
    have iq : Integrable (fun z => Q ^ 2 * (5 * Cz ^ 2 * lM i z ^ 2 + 320 * Cz ^ 2 * lJ z ^ 2
        + 80 + 80 * K ^ 2 * Λ6 z)) Pz := (i123.add i3).const_mul _
    have i4 : Integrable (fun z => δ * f z ^ 4) Pz := f4.1.const_mul _
    have i5 : Integrable (Bd.indicator fun _ => 1 / (4 * δ)) Pz :=
      (integrable_const _).indicator Bdm
    have iq4 : Integrable (fun z => Q ^ 2 * (5 * Cz ^ 2 * lM i z ^ 2 + 320 * Cz ^ 2 * lJ z ^ 2
        + 80 + 80 * K ^ 2 * Λ6 z) + δ * f z ^ 4) Pz := iq.add i4
    refine ⟨iq4.add i5, ?_⟩
    simp only [hH]
    rw [integral_add iq4 i5, integral_add iq i4, integral_const_mul, integral_const_mul,
      integral_add i123 i3, integral_add i12 (integrable_const _), integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator_const _ Bdm]
    simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul]
    have hl2' : (1 : ℝ) ≤ log (3 * N) ^ 2 := one_le_pow₀ hlN
    set l2 : ℝ := log (3 * N) ^ 2 with hl2
    have b1 : Pz.real Bd * (1 / (4 * δ)) ≤ 1 / 4 := by
      have e : Pz.real Bd * (1 / (4 * δ)) = Pz.real Bd * ℓ ^ 4 / 4 := by
        rw [hδ]
        field_simp
      rw [e]
      linarith
    have q1 : 5 * Cz ^ 2 * ∫ z, lM i z ^ 2 ∂Pz ≤ 5 * Cz ^ 2 * mM * l2 :=
      (mul_le_mul_of_nonneg_left lbnd (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hl2')
    have q2 : 320 * Cz ^ 2 * ∫ z, lJ z ^ 2 ∂Pz ≤ 320 * Cz ^ 2 * (4 + 2 * cΛ) * l2 := by
      rw [mul_assoc (320 * Cz ^ 2)]
      exact mul_le_mul_of_nonneg_left lJb (by positivity)
    have q3 : 80 * K ^ 2 * ∫ z, Λ6 z ∂Pz ≤ 80 * K ^ 2 * cΛ * l2 :=
      (mul_le_mul_of_nonneg_left Λ6b (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hl2')
    have q4 : (80 : ℝ) ≤ 80 * l2 := le_mul_of_one_le_right (by norm_num) hl2'
    have hQ2 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ hQ1
    have rest : δ * ∫ z, f z ^ 4 ∂Pz + Pz.real Bd * (1 / (4 * δ)) ≤ (mT + 1) * (Q ^ 2 * l2) := by
      have h6 : (1 : ℝ) ≤ Q ^ 2 * l2 := one_le_mul_of_one_le_of_one_le hQ2 hl2'
      have h7 := le_mul_of_one_le_right (show 0 ≤ mT + 1 by positivity) h6
      linarith [f4.2]
    have main := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add q1 q2) q4) q3)
      (sq_nonneg Q)
    have e : A' * Q ^ 2 * l2 = Q ^ 2 * (5 * Cz ^ 2 * mM * l2 + 320 * Cz ^ 2 * (4 + 2 * cΛ) * l2
        + 80 * l2 + 80 * K ^ 2 * cΛ * l2) + (mT + 1) * (Q ^ 2 * l2) := by
      rw [hA']; ring
    rw [e, add_assoc]
    exact add_le_add main rest
  -- the facts which hold almost surely
  have good : ∀ᵐ z ∂Pz,
      (∀ y ∈ Gp, (nearest (W' z) y).Nonempty ∧ (nearest (W' z) y).Subsingleton) ∧
      (∀ y ∈ Gp, ∀ y' ∈ Gp, ∃ m, Connects E (W' z) (nearest (W' z) y) (nearest (W' z) y') m ∧
        pathLength m = Rate.T E (W' z) y y') ∧
      (∀ i < N, ∀ j d : ℤ, |(d : ℝ)| * W ≤ 12 * μ * a → ∀ y y' : ℂ,
        dist y (ctr i j) ≤ 2 * W → dist y' (ctr' i (j + d)) ≤ 2 * W →
        (nearest (W' z) y).Subsingleton → (nearest (W' z) y').Subsingleton →
          |cst E μ (W' z) y y' - dist y y'| ≤ Z i j d z) ∧
      (∀ i < N, GM i z < ⊤) ∧ Gf z < ⊤ ∧ Gb z < ⊤ := by
    have n1 : ∀ᵐ z ∂Pz, ∀ y ∈ Gp, (nearest (W' z) y).Nonempty ∧ (nearest (W' z) y).Subsingleton := by
      refine (eventually_all_finset Gp).2 fun y _ => ?_
      filter_upwards [hQP.ae_nearest, Rate.ae_nearest_unique hQP y] with z h6 h7
      exact ⟨(h6 y).1, h7⟩
    have n2 : ∀ᵐ z ∂Pz, ∀ y ∈ Gp, ∀ y' ∈ Gp, ∃ m, Connects E (W' z) (nearest (W' z) y)
        (nearest (W' z) y') m ∧ pathLength m = Rate.T E (W' z) y y' := by
      filter_upwards [hQP.ae_exists_shortest hE, hQP.ae_nearest] with z h6 hn y _ y' _
      have := h6 ∅ finite_empty (nearest (W' z) y) (nearest (W' z) y') (hn y).2
        (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hn y).1 (hn y').1
      rwa [union_empty] at this
    have n3 : ∀ᵐ z ∂Pz, ∀ i < N, ∀ j d : ℤ, |(d : ℝ)| * W ≤ 12 * μ * a → ∀ y y' : ℂ,
        dist y (ctr i j) ≤ 2 * W → dist y' (ctr' i (j + d)) ≤ 2 * W →
        (nearest (W' z) y).Subsingleton → (nearest (W' z) y').Subsingleton →
          |cst E μ (W' z) y y' - dist y y'| ≤ Z i j d z := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : i < N
      swap
      · exact ae_of_all _ fun _ h => absurd h hi
      have : ∀ᵐ z ∂Pz, ∀ j d : ℤ, |(d : ℝ)| * W ≤ 12 * μ * a → ∀ y y' : ℂ,
          dist y (ctr i j) ≤ 2 * W → dist y' (ctr' i (j + d)) ≤ 2 * W →
          (nearest (W' z) y).Subsingleton → (nearest (W' z) y').Subsingleton →
            |cst E μ (W' z) y y' - dist y y'| ≤ Z i j d z := by
        refine ae_all_iff.2 fun j => ae_all_iff.2 fun d => ?_
        by_cases hd : |(d : ℝ)| * W ≤ 12 * μ * a
        · exact (hZb i j d hi hd).mono fun _ h _ => h
        · exact ae_of_all _ fun _ h => absurd h hd
      exact this.mono fun _ h _ => h
    have n4 : ∀ᵐ z ∂Pz, ∀ i < N, GM i z < ⊤ := by
      refine ae_all_iff.2 fun i => ?_
      have := ae_lt_top' (GMae i) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (GMi i))
      exact this.mono fun _ h _ => h
    filter_upwards [n1, n2, n3, n4, gft, gbt] with z h6 h7 h8 h9 h10 h11
    exact ⟨h6, h7, h8, h9, h10, h11⟩
  -- the increase from one strip
  have step : ∀ i : Fin N, ∀ᵐ z ∂Pz, ∀ᵐ b ∂P,
      max (f (update z i b) - f z) 0 ^ 2 ≤ H i z + H i (update z i b) := by
    intro i
    filter_upwards [good, ae_update i good, hGf, hGb] with z gz gz' hpf hpb
    filter_upwards [gz'] with b gb
    set z' : Fin N → Ω := update z i b with hz'
    have hbad : z ∈ Bd ∨ z' ∈ Bd → max (f z' - f z) 0 ^ 2 ≤ H i z + H i z' := by
      intro hB'
      have h6 : max (f z' - f z) 0 ≤ f z' := max_le (by linarith [f0 z]) (f0 z')
      have h7 := pow_le_pow_left₀ (le_max_right _ _) h6 2
      have h8 : f z' ^ 2 ≤ δ * f z' ^ 4 + 1 / (4 * δ) := by
        have e : δ * f z' ^ 4 + 1 / (4 * δ) - f z' ^ 2
            = (2 * δ * f z' ^ 2 - 1) ^ 2 / (4 * δ) := by
          field_simp
          ring
        have : 0 ≤ (2 * δ * f z' ^ 2 - 1) ^ 2 / (4 * δ) := div_nonneg (sq_nonneg _) (by positivity)
        linarith
      have h9 : 1 / (4 * δ) ≤ Bd.indicator (fun _ => 1 / (4 * δ)) z
          + Bd.indicator (fun _ => 1 / (4 * δ)) z' := by
        rcases hB' with h | h
        · rw [indicator_of_mem h]
          linarith [Hi0 z']
        · rw [indicator_of_mem h (fun _ => 1 / (4 * δ))]
          linarith [Hi0 z]
      have h10 := mul_nonneg hδ0.le (pow_nonneg (f0 z) 4)
      have h11 := Hq0 i z
      have h12 := Hq0 i z'
      simp only [hH]
      linarith
    by_cases hB' : z ∈ Bd ∨ z' ∈ Bd
    · exact hbad hB'
    rw [not_or] at hB'
    have G1 : Good z := by
      by_contra h
      exact hB'.1 (subset_toMeasurable _ _ h)
    have G2 : Good z' := by
      by_contra h
      exact hB'.2 (subset_toMeasurable _ _ h)
    obtain ⟨hocc, hroadz, hlinz⟩ := G1
    obtain ⟨hocc', hroadz', hlinz'⟩ := G2
    obtain ⟨gn, gex, gZ, gGM, gGf, gGb⟩ := gz
    obtain ⟨gn', gex', gZ', gGM', -, -⟩ := gb
    obtain ⟨l, hl, hlen⟩ := gex 0 G0 ℓ Gℓ
    obtain ⟨jf, jf0, -, hjf, hcf⟩ := hpf l hl hlen
    obtain ⟨jb, jb0, -, hjb, hcb⟩ := hpb l.reverse (connects_symm hE hl)
      (by rw [Rate.pathLength_reverse, hlen, Rate.T_comm hE])
    have hσ0 : 0 < W / 100 := by linarith
    have hole : ∀ y : ℂ, dist y 0 + 2 ≤ n → ∀ u ∈ nearest (W' z) y, dist y u < 3 / 2 * (W / 100) := by
      intro y hy u hu
      obtain ⟨t, ht, hyt⟩ := exists_cell (n := n) (w := y) (x := 0) hy
      obtain ⟨v, hv, hvy⟩ := (hocc t ht).fill hσ0 (w := y) (by linarith)
      rw [dist_comm] at hvy
      exact (hu.2 v hv).trans_lt hvy
    have hx0 : dist (0 : ℂ) 0 + 2 ≤ n := by rw [dist_self]; linarith
    have d0ℓ : dist (0 : ℂ) (ℓ : ℂ) = ℓ := by
      rw [dist_zero_left, Complex.norm_real, norm_of_nonneg hℓ0.le]
    have hxℓ : dist (ℓ : ℂ) 0 + 2 ≤ n := by
      rw [dist_comm, d0ℓ]
      have h6 := mul_le_mul_of_nonneg_right (show 2 ≤ 3 * K + 10 by linarith) hℓ0.le
      linarith
    have h0a : ∀ u ∈ nearest (W' z) 0, dist 0 u ≤ a / 4 := fun u hu =>
      (hole 0 hx0 u hu).le.trans (by linarith)
    have hℓa : ∀ u ∈ nearest (W' z) (ℓ : ℂ), dist (ℓ : ℂ) u ≤ a / 4 := fun u hu =>
      (hole _ hxℓ u hu).le.trans (by linarith)
    have hbox : ∀ w ∈ l, dist w 0 + 2 ≤ n := by
      intro w hw
      obtain ⟨u0, hu0, hhead⟩ := hl.head
      have h6 := dist_le_pathLength_of_mem l u0 w hhead hw
      have h7 := hole 0 hx0 u0 hu0
      have h8 := hlinz 0 G0 ℓ Gℓ
      rw [d0ℓ] at h8
      have h9 := dist_triangle w u0 0
      rw [dist_comm w u0, dist_comm u0 0] at h9
      have h10 := mul_le_mul_of_nonneg_left (show ℓ + Q ≤ 2 * ℓ by linarith)
        (show 0 ≤ K by linarith)
      have h11 := mul_le_mul_of_nonneg_right (show 2 * K + 2 ≤ 3 * K + 10 by linarith) hℓ0.le
      linarith
    have hi := i.2
    have hag : ∀ w : ℂ, (1 ≤ (i : ℕ) - 1 → w.re < ((i : ℕ) : ℝ) * a → (w ∈ W' z ↔ w ∈ W' z')) ∧
        ((i : ℕ) + 3 ≤ N → (((i : ℕ) : ℝ) + 1) * a < w.re → (w ∈ W' z ↔ w ∈ W' z')) := by
      intro w
      constructor
      · intro h6 h7
        refine agree z i b w fun h => ?_
        rcases h.1 with h8 | h8
        · omega
        · linarith
      · intro h6 h7
        refine agree z i b w fun h => ?_
        rcases h.2 with h8 | h8
        · omega
        · linarith
    obtain ⟨y, y', hy, hy', hyd, hyd', hinc⟩ := two_ends (V := W' z) (V' := W' z') (L := ℓ)
      (i := (i : ℕ)) (n := n) (N := N) (jf := jf) (jb := jb) hE hW3 hWa hQ0.le hN4 hi hNa hocc
      hocc' hroadz hroadz' hag hl hlen hbox hxℓ (gn' 0 G0).1 (gn' _ Gℓ).1
      (fun y hy => (gn' y ((memGp y).2 hy)).2)
      (fun y y' hy hy' => gex' y ((memGp y).2 hy) y' ((memGp y').2 hy'))
      (hcf h0a hℓa) (hcb hℓa (by
        intro u hu
        exact h0a u hu)) jf0 jb0
    have yG := (memGp y).2 hy
    have yG' := (memGp y').2 hy'
    -- the heights
    have tele : ∀ (g : ℕ → ℤ), g 0 = 0 → ∀ c ≤ N,
        |(g c : ℝ)| ≤ ∑ t ∈ Finset.range N, |((g (t + 1) - g t : ℤ) : ℝ)| := by
      intro g g0 c hc
      have e : (g c : ℝ) = ∑ t ∈ Finset.range c, ((g (t + 1) - g t : ℤ) : ℝ) := by
        have h6 := Finset.sum_range_sub g c
        rw [g0, sub_zero] at h6
        exact_mod_cast h6.symm
      rw [e]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hc) fun _ _ _ => abs_nonneg _)
    set Sf : ℝ := ∑ t ∈ Finset.range N, |((jf (t + 1) - jf t : ℤ) : ℝ)| with hSf
    set Sb : ℝ := ∑ t ∈ Finset.range N, |((jb (t + 1) - jb t : ℤ) : ℝ)| with hSb
    have Sf0 : 0 ≤ Sf := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have Sb0 : 0 ≤ Sb := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have SfB : κ * Sf ≤ lf z + τ * lu z ∧ κ * Sb ≤ lb z + τ * lu z := by
      have hY : τ * (θ2 * Y z / Q) ≤ τ * lu z := by
        refine mul_le_mul_of_nonneg_left ?_ hτ0.le
        have h6 : log (gu z) = θ2 * Y z / Q := log_exp _
        rw [← h6]
        exact log_le_log (exp_pos _) (le_add_of_nonneg_left (exp_pos _).le)
      have hθ : θ1 * (f z - ℓ) / Q ≤ τ * lu z := by
        refine le_trans ?_ hY
        have e : τ * (θ2 * Y z / Q) = θ1 * Y z / Q := by
          rw [hτ]
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ1.le)
          hQ0.le
      have key : ∀ (G : ℝ≥0∞) (S : ℝ), G < ⊤ →
          ENNReal.ofReal (exp (θ1 * ((N : ℝ) * a - f z) / Q + κ * S)) ≤ G →
          κ * S ≤ log (exp 1 + G.toReal) + τ * lu z := by
        intro G S hG h
        have h6 := ENNReal.toReal_mono hG.ne h
        rw [ENNReal.toReal_ofReal (exp_pos _).le] at h6
        have h7 := log_le_log (exp_pos _)
          (h6.trans (le_add_of_nonneg_left (exp_pos (1 : ℝ)).le))
        rw [log_exp, hNa] at h7
        have e : θ1 * (ℓ - f z) / Q = -(θ1 * (f z - ℓ) / Q) := by ring
        linarith
      refine ⟨key _ _ gGf hjf, key _ _ gGb ?_⟩
      have e : cst E μ (W' z) (ℓ : ℂ) 0 = f z := cst_comm hE μ _ _
      rw [e] at hjb
      exact hjb
    have SΛ : 1 + Sf + Sb ≤ Λ z := by
      have h6 : Sf ≤ lf z / κ + τ / κ * lu z := by
        have e : lf z / κ + τ / κ * lu z = (lf z + τ * lu z) / κ := by ring
        rw [e, le_div_iff₀ hκ, mul_comm]
        exact SfB.1
      have h7 : Sb ≤ lb z / κ + τ / κ * lu z := by
        have e : lb z / κ + τ / κ * lu z = (lb z + τ * lu z) / κ := by ring
        rw [e, le_div_iff₀ hκ, mul_comm]
        exact SfB.2
      have e : 2 * τ / κ * lu z = τ / κ * lu z + τ / κ * lu z := by ring
      simp only [hΛ]
      linarith
    set j : ℤ := jf ((i : ℕ) - 1) with hj
    set k : ℤ := -jb (N - 2 - (i : ℕ)) with hk
    set d : ℤ := k - j with hd
    have ejd : j + d = k := by rw [hd]; ring
    have jΛ : |(j : ℝ)| ≤ Λ z := (tele jf jf0 _ (by omega)).trans (by linarith)
    have dΛ : |(d : ℝ)| ≤ 2 * Λ z := by
      have h6 : |(k : ℝ)| ≤ Sb := by
        rw [hk, Int.cast_neg, abs_neg]
        exact tele jb jb0 _ (by omega)
      have h7 : |(j : ℝ)| ≤ Sf := tele jf jf0 _ (by omega)
      rw [hd, Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith)
    have hyc : dist y (ctr i j) ≤ 2 * W := hyd
    have hyc' : dist y' (ctr' i k) ≤ 2 * W := by
      have e : ctr' i k = ⟨((N - (N - 2 - (i : ℕ)) : ℕ) : ℝ) * a,
          -(jb (N - 2 - (i : ℕ)) : ℝ) * W⟩ := by
        simp only [hctr', hk, Int.cast_neg]
      rw [e]
      exact hyd'
    have hΛ1 := Λ1 z
    have diff : cst E μ (W' z') y y' - cst E μ (W' z) y y'
        ≤ Q * (Cz * lM i z + Cz * lM i z' + 8 * Cz * lJ z) + 4 * K * Λ z ^ 3 * W ^ 3 / a ^ 2 := by
      have lM0 : ∀ w, 0 ≤ lM i w := fun w =>
        log_nonneg (le_add_of_le_of_nonneg he1 ENNReal.toReal_nonneg)
      have p1 : 0 ≤ Q * (Cz * lM i z + Cz * lM i z' + 8 * Cz * lJ z) := by
        have := lM0 z
        have := lM0 z'
        have := lJ0 z
        positivity
      have p2 : 0 ≤ 4 * K * Λ z ^ 3 * W ^ 3 / a ^ 2 := by
        have : 0 ≤ K := by linarith
        have : 0 ≤ Λ z := by linarith
        positivity
      rcases le_or_gt (|(d : ℝ)| * W) (12 * μ * a) with near | far
      · have bnd : ∀ w : Fin N → Ω, GM i w < ⊤ →
            |Z i j d w| ≤ Cz * Q * (lM i w + 4 * lJ z) := by
          intro w hw
          have h6 : ENNReal.ofReal (exp (|Z i j d w| / (Cz * Q)) * (wgt j * wgt d)) ≤ GM i w :=
            ENNReal.le_tsum (f := fun p : ℤ × ℤ => ENNReal.ofReal
              (exp (|Z i p.1 p.2 w| / (Cz * Q)) * (wgt p.1 * wgt p.2))) (j, d)
          have h7 := ENNReal.toReal_mono hw.ne h6
          rw [ENNReal.toReal_ofReal (mul_nonneg (exp_pos _).le
            (mul_pos (wgt_pos _) (wgt_pos _)).le)] at h7
          have h8 := le_of_exp_mul_wgt ENNReal.toReal_nonneg h7
          have l1 : log (1 + |(j : ℝ)|) ≤ lJ z :=
            log_le_log (by positivity) (by linarith)
          have l2 : log (1 + |(d : ℝ)|) ≤ lJ z :=
            log_le_log (by positivity) (by linarith)
          have h9 : |Z i j d w| / (Cz * Q) ≤ lM i w + 4 * lJ z := by
            refine h8.trans ?_
            simp only [hlM]
            linarith
          rw [div_le_iff₀ (mul_pos hCz0 hQ0), mul_comm] at h9
          exact h9
        have h6 := gZ i hi j d near y y' hyc (ejd ▸ hyc') (gn y yG).2 (gn y' yG').2
        have h7 := gZ' i hi j d near y y' hyc (ejd ▸ hyc') (gn' y yG).2 (gn' y' yG').2
        have h8 := (abs_le.1 (h6.trans (le_abs_self _))).1
        have h9 := (abs_le.1 (h7.trans (le_abs_self _))).2
        have h10 := bnd z (gGM i hi)
        have h11 := bnd z' (gGM' i hi)
        have e : Cz * Q * (lM i z + 4 * lJ z) + Cz * Q * (lM i z' + 4 * lJ z)
            = Q * (Cz * lM i z + Cz * lM i z' + 8 * Cz * lJ z) := by ring
        linarith
      · have h6 : cst E μ (W' z') y y' ≤ K * (dist y y' + Q) :=
          (div_le_self (Rate.T_nonneg _ _) hμ).trans (hlinz' y yG y' yG')
        have hdW : 12 * a ≤ |(d : ℝ)| * W := by
          have := mul_le_mul_of_nonneg_right hμ ha0.le
          linarith
        have hcc : dist (ctr i j) (ctr' i k) ≤ 3 * a + |(d : ℝ)| * W := by
          rw [dist_comm, dist_eq_norm]
          refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (le_of_eq ?_))
          · simp only [hctr, hctr', Complex.sub_re]
            rw [← sub_mul, abs_mul, abs_of_pos ha0]
            refine mul_le_mul_of_nonneg_right ?_ ha0.le
            have h7 : (i : ℕ) - 1 ≤ N - (N - 2 - (i : ℕ)) := by omega
            have h8 : N - (N - 2 - (i : ℕ)) ≤ (i : ℕ) - 1 + 3 := by omega
            have h9 : (((i : ℕ) - 1 : ℕ) : ℝ) ≤ ((N - (N - 2 - (i : ℕ)) : ℕ) : ℝ) := by
              exact_mod_cast h7
            have h10 : ((N - (N - 2 - (i : ℕ)) : ℕ) : ℝ) ≤ (((i : ℕ) - 1 : ℕ) : ℝ) + 3 := by
              exact_mod_cast h8
            rw [abs_of_nonneg (by linarith)]
            linarith
          · simp only [hctr, hctr', Complex.sub_im]
            rw [← sub_mul, abs_mul, abs_of_nonneg hW0, hd, Int.cast_sub]
        have hyy : dist y y' ≤ 4 * W + 3 * a + |(d : ℝ)| * W := by
          have h7 := dist_triangle4 y (ctr i j) (ctr' i k) y'
          rw [dist_comm (ctr' i k) y'] at h7
          linarith
        have h8 : K * (dist y y' + Q) ≤ 4 * K * Λ z * W := by
          have h9 : dist y y' + Q ≤ 2 * (|(d : ℝ)| * W) := by linarith
          have h10 := mul_le_mul_of_nonneg_right dΛ hW0
          have h11 := mul_le_mul_of_nonneg_left (h9.trans (show 2 * (|(d : ℝ)| * W)
            ≤ 4 * Λ z * W by linarith)) (show 0 ≤ K by linarith)
          exact h11.trans_eq (by ring)
        have h12 : a ≤ Λ z * W := by
          have h10 := mul_le_mul_of_nonneg_right dΛ hW0
          linarith
        have h13 : 4 * K * Λ z * W ≤ 4 * K * Λ z ^ 3 * W ^ 3 / a ^ 2 := by
          rw [le_div_iff₀ (pow_pos ha0 _)]
          have h14 := pow_le_pow_left₀ ha0.le h12 2
          have h15 : 0 ≤ 4 * K * Λ z * W := by
            have : 0 ≤ K := by linarith
            have : 0 ≤ Λ z := by linarith
            positivity
          exact (mul_le_mul_of_nonneg_left h14 h15).trans_eq (by ring)
        have h16 := cst_nonneg (E := E) (V := W' z) hμ0.le y y'
        linarith
    have inc : f z' - f z ≤ cst E μ (W' z') y y' - cst E μ (W' z) y y' + 4 * Q := by
      have h6 := div_le_div_of_nonneg_right hinc hμ0.le
      rw [add_div, add_div, sub_div] at h6
      have h7 := div_le_self (show 0 ≤ 4 * Q by linarith) hμ
      simp only [hf, cst]
      linarith
    set t1 : ℝ := Q * (Cz * lM i z) with ht1
    set t2 : ℝ := Q * (Cz * lM i z') with ht2
    set t3 : ℝ := Q * (8 * Cz * lJ z) with ht3
    set t4 : ℝ := 4 * K * Λ z ^ 3 * W ^ 3 / a ^ 2 with ht4
    have pos : 0 ≤ t1 + t2 + t3 + 4 * Q + t4 := by
      have l1 : 0 ≤ lM i z := log_nonneg (le_add_of_le_of_nonneg he1 ENNReal.toReal_nonneg)
      have l2 : 0 ≤ lM i z' := log_nonneg (le_add_of_le_of_nonneg he1 ENNReal.toReal_nonneg)
      have l3 := lJ0 z
      have : 0 ≤ K := by linarith
      have : 0 ≤ Λ z := by linarith
      positivity
    have h6 : max (f z' - f z) 0 ≤ t1 + t2 + t3 + 4 * Q + t4 := by
      refine max_le ?_ pos
      have e : Q * (Cz * lM i z + Cz * lM i z' + 8 * Cz * lJ z) = t1 + t2 + t3 := by
        rw [ht1, ht2, ht3]; ring
      linarith
    have h7 := pow_le_pow_left₀ (le_max_right _ _) h6 2
    have h8 : (t1 + t2 + t3 + 4 * Q + t4) ^ 2
        ≤ 5 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + (4 * Q) ^ 2 + t4 ^ 2) := by
      have h9 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 5)))
        (f := ![t1, t2, t3, 4 * Q, t4])
      simpa [Fin.sum_univ_five] using h9
    have h10 : t4 ^ 2 ≤ Q ^ 2 * (16 * K ^ 2 * Λ6 z) := by
      have e : t4 ^ 2 = 16 * K ^ 2 * Λ z ^ 6 * (Q ^ 3 / a) := by
        have e1 : W ^ 6 = (a * Q) ^ 3 := by rw [← hW2]; ring
        have e2 : t4 ^ 2 = 16 * K ^ 2 * Λ z ^ 6 * (W ^ 6 / a ^ 4) := by rw [ht4]; ring
        rw [e2, e1]
        field_simp
      have h11 : Q ^ 3 / a ≤ Q ^ 2 / (N : ℝ) ^ 6 := by
        rw [div_le_div_iff₀ ha0 hN6]
        have := mul_le_mul_of_nonneg_left hQN (sq_nonneg Q)
        exact le_trans (le_of_eq (by ring)) this
      have : 0 ≤ Λ z := by linarith
      rw [e]
      refine (mul_le_mul_of_nonneg_left h11 (by positivity)).trans_eq ?_
      simp only [hΛ6]
      ring
    have h12 := Hi0 z
    have h13 := Hi0 z'
    have h14 := mul_nonneg hδ0.le (pow_nonneg (f0 z) 4)
    have h15 := mul_nonneg hδ0.le (pow_nonneg (f0 z') 4)
    have h16 : 0 ≤ Q ^ 2 * (320 * Cz ^ 2 * lJ z' ^ 2 + 80 + 80 * K ^ 2 * Λ6 z') := by
      have := Λ60 z'
      positivity
    refine h7.trans (h8.trans ?_)
    have e : 5 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + (4 * Q) ^ 2)
          + 5 * (Q ^ 2 * (16 * K ^ 2 * Λ6 z))
        = Q ^ 2 * (5 * Cz ^ 2 * lM i z ^ 2 + 320 * Cz ^ 2 * lJ z ^ 2 + 80 + 80 * K ^ 2 * Λ6 z)
          + Q ^ 2 * (5 * Cz ^ 2 * lM i z' ^ 2) := by
      rw [ht1, ht2, ht3]; ring
    have e' : Q ^ 2 * (5 * Cz ^ 2 * lM i z' ^ 2 + 320 * Cz ^ 2 * lJ z' ^ 2 + 80
          + 80 * K ^ 2 * Λ6 z')
        = Q ^ 2 * (5 * Cz ^ 2 * lM i z' ^ 2)
          + Q ^ 2 * (320 * Cz ^ 2 * lJ z' ^ 2 + 80 + 80 * K ^ 2 * Λ6 z') := by ring
    simp only [hH]
    linarith
  -- integration
  set V : ℝ := A' * Q ^ 2 * log (3 * N) ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have piece : ∀ i : Fin N, ∫⁻ z, ∫⁻ b, ENNReal.ofReal (max (f (update z i b) - f z) 0 ^ 2) ∂P ∂Pz
      ≤ ENNReal.ofReal (2 * V) := by
    intro i
    obtain ⟨Hi, Hb⟩ := Hall i
    set h : (Fin N → Ω) → ℝ≥0∞ := fun z => ENNReal.ofReal (H i z) with hh
    have hm : AEMeasurable h Pz := Hi.aemeasurable.ennreal_ofReal
    set g := hm.mk h with hg
    have gm : Measurable g := hm.measurable_mk
    have eg : ∀ᵐ z ∂Pz, h z = g z := hm.ae_eq_mk
    have key : ∀ᵐ z ∂Pz, ∫⁻ b, ENNReal.ofReal (max (f (update z i b) - f z) 0 ^ 2) ∂P
        ≤ g z + ∫⁻ b, g (update z i b) ∂P := by
      filter_upwards [step i, eg, ae_update i eg] with z h1 h2 h3
      have mz : Measurable fun b => g (update z i b) := gm.comp (measurable_update z)
      have h4 : ∫⁻ b, ENNReal.ofReal (max (f (update z i b) - f z) 0 ^ 2) ∂P
          ≤ ∫⁻ b, (g z + g (update z i b)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [h1, h3] with b h5 h6
        rw [← h2, ← h6]
        simp only [hh]
        rw [← ENNReal.ofReal_add (H0 _ _) (H0 _ _)]
        exact ENNReal.ofReal_le_ofReal h5
      rwa [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at h4
    refine (lintegral_mono_ae key).trans ?_
    rw [lintegral_add_left gm]
    have swap : ∫⁻ z, ∫⁻ b, g (update z i b) ∂P ∂Pz = ∫⁻ z, g z ∂Pz := by
      have h1 : ∫⁻ z, ∫⁻ b, g (update z i b) ∂P ∂Pz = ∫⁻ z, ∫⁻ _b, g z ∂P ∂Pz :=
        lintegral_update_swap (P := P) i (G := fun y _ => g y) (gm.comp measurable_fst)
      simpa only [lintegral_const, measure_univ, mul_one] using h1
    have intg : ∫⁻ z, g z ∂Pz ≤ ENNReal.ofReal V := by
      rw [← lintegral_congr_ae eg]
      simp only [hh]
      rw [← ofReal_integral_eq_lintegral_ofReal Hi (ae_of_all _ (H0 _))]
      exact ENNReal.ofReal_le_ofReal Hb
    rw [swap, two_mul, ENNReal.ofReal_add hV0 hV0]
    exact add_le_add intg intg
  -- the variance
  set T : Ω → ℝ := fun w => Rate.T E (ω w) 0 (ℓ : ℂ) with hT
  obtain ⟨Cm, -, hmom⟩ := Rate.moments_T.{u}
  have T2 : MemLp T 2 P := (hmom Ω P ω hω E hE 0 (ℓ : ℂ)).1
  have es := variance_le_strips hω hE hUm hUd hUc 0 (ℓ : ℂ) T2
  have each : ∀ i : Fin N, ∫⁻ z, ∫⁻ b, ENNReal.ofReal
      ((Rate.T E (strips ω U (update z i b)) 0 (ℓ : ℂ) - Rate.T E (strips ω U z) 0 (ℓ : ℂ)) ^ 2) ∂P ∂Pz
      ≤ ENNReal.ofReal (μ ^ 2 * (4 * V)) := by
    intro i
    have e : ∀ z b, ENNReal.ofReal ((Rate.T E (strips ω U (update z i b)) 0 (ℓ : ℂ)
          - Rate.T E (strips ω U z) 0 (ℓ : ℂ)) ^ 2)
        = ENNReal.ofReal (μ ^ 2) * ENNReal.ofReal ((f (update z i b) - f z) ^ 2) := by
      intro z b
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      simp only [hf, cst, ← hW']
      field_simp
    simp only [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul' le_rfl ?_
    rw [lintegral_sq_update i fm]
    refine (mul_le_mul' le_rfl (piece i)).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  have tot : evariance T P ≤ ENNReal.ofReal (N * (μ ^ 2 * (4 * V))) := by
    refine es.trans ((Finset.sum_le_sum fun i _ => each i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have varT : variance T P ≤ N * (μ ^ 2 * (4 * V)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) tot
  have vartau : ∫ w, (tau E μ ω L w - ∫ b, tau E μ ω L b ∂P) ^ 2 ∂P ≤ N * (4 * V) := by
    have e0 : (tau E μ ω L) = fun w => μ⁻¹ * T w := by
      funext w
      rw [inv_mul_eq_div]
      rfl
    have hm : AEMeasurable (tau E μ ω L) P := (measurable_tau hω hE μ _).aemeasurable
    rw [← variance_eq_integral hm, e0, variance_const_mul]
    refine (mul_le_mul_of_nonneg_left varT (sq_nonneg _)).trans_eq ?_
    field_simp
  refine vartau.trans ?_
  have hlog : log (3 * N) ≤ cl * log (2 * ℓ / s) := by
    have h2l : 2 ≤ 2 * ℓ / s := by
      rw [mul_div_assoc]; linarith
    have hl : log 2 ≤ log (2 * ℓ / s) := log_le_log two_pos h2l
    have h6 : log (3 * N) ≤ log (3 * B1) + log (2 * ℓ / s) := by
      rw [← log_mul (by positivity) (by positivity)]
      refine log_le_log (by positivity) ?_
      have e : 3 * B1 * (2 * ℓ / s) = 3 * (2 * B1 * (ℓ / s)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hNhi (by norm_num)
    have h7 : log (3 * B1) ≤ log (3 * B1) / log 2 * log (2 * ℓ / s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hl (log_nonneg (by linarith))
    rw [hcl, add_mul, one_mul]
    linarith
  have hl0 : 0 ≤ log (3 * N) := zero_le_one.trans hlN
  have h6 := pow_le_pow_left₀ hl0 hlog 2
  have h7 := pow_le_pow_left₀ hQ0.le hQR 2
  have h8 : V ≤ A' * R ^ 2 * (cl * log (2 * ℓ / s)) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left h7 hA'0.le) h6 (sq_nonneg _) (by positivity)
  refine (mul_le_mul hNhi (mul_le_mul_of_nonneg_left h8 (by norm_num : (0 : ℝ) ≤ 4))
    (by positivity) (by positivity)).trans_eq ?_
  ring

end Ch2
end ProximityRoutesKPZ
