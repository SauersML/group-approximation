/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.GoodProb
public import ProximityRoutesKPZ.Winding

/-!
# Rings and fences (Lemma 4.1 of chapter 1)

If all squares which meet a ring are good, then no edge of the network is long there, the network
outside does not see what is inside, and a closed walk of the network goes around the inside.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear ProximityRoutesKPZ.Good
open scoped Real

namespace ProximityRoutesKPZ
namespace Fence

/-- The radius of the scale with small side `s`. -/
def rad (s : ℝ) : ℝ := 400 * s ^ 10

/-- The centre of a square of side `s ^ 10` of the grid through `p`. -/
noncomputable def ctr (s : ℝ) (p : ℂ) (i : ℤ × ℤ) : ℂ :=
  p + ⟨s ^ 10 * (i.1 + 1 / 2), s ^ 10 * (i.2 + 1 / 2)⟩

/-- The ring around `p` with radii between `l` and `u` times the scale. -/
def ring (s : ℝ) (p : ℂ) (l u : ℝ) : Set ℂ := {w | l * rad s ≤ dist w p ∧ dist w p ≤ u * rad s}

/-- All squares which meet the ring are good. -/
def AllGood (V : Set ℂ) (s : ℝ) (p : ℂ) : Prop :=
  ∀ i : ℤ × ℤ, ∀ w ∈ ring s p (11 / 10) (39 / 10), w ∈ sq (ctr s p i) (s ^ 10 / 2) →
    IsGood V s (ctr s p i)

variable {V : Set ℂ} {s : ℝ} {p : ℂ}

lemma exists_square (hs : 0 < s) (p w : ℂ) : ∃ i, w ∈ sq (ctr s p i) (s ^ 10 / 2) := by
  have s10 : 0 < s ^ 10 := by positivity
  have key : ∀ x : ℝ, |x - s ^ 10 * (⌊x / s ^ 10⌋ + 1 / 2)| ≤ s ^ 10 / 2 := by
    intro x
    have h1 := Int.floor_le (x / s ^ 10)
    have h2 := Int.lt_floor_add_one (x / s ^ 10)
    rw [le_div_iff₀ s10] at h1
    rw [div_lt_iff₀ s10] at h2
    rw [abs_le]
    constructor <;> linarith
  refine ⟨(⌊(w - p).re / s ^ 10⌋, ⌊(w - p).im / s ^ 10⌋), ?_, ?_⟩
  · have := key (w - p).re
    simp only [ctr, Complex.add_re, Complex.sub_re] at this ⊢
    rwa [sub_add_eq_sub_sub]
  · have := key (w - p).im
    simp only [ctr, Complex.add_im, Complex.sub_im] at this ⊢
    rwa [sub_add_eq_sub_sub]

/-- Discs of radius `3 s / 2` around points of a good square hold points. -/
lemma fill_of_good {z w : ℂ} (hs : 0 < s) (hg : IsGood V s z)
    (hw : w ∈ sq z (9 / 2 * s ^ 10)) : ∃ v ∈ V, dist v w < 3 / 2 * s := by
  obtain ⟨v, hv, e⟩ := hg.occ w hw
  refine ⟨v, hv, ?_⟩
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst e)
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd e)
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs, Complex.sub_re, Complex.sub_re,
    sub_sub_sub_cancel_right] at h1
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs, Complex.sub_im, Complex.sub_im,
    sub_sub_sub_cancel_right] at h2
  have hsq : dist v w ^ 2 ≤ s ^ 2 + s ^ 2 := by
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]
    have a := sq_le_sq' (abs_le.1 h1.le).1 (abs_le.1 h1.le).2
    have b := sq_le_sq' (abs_le.1 h2.le).1 (abs_le.1 h2.le).2
    nlinarith
  nlinarith [dist_nonneg (x := v) (y := w)]

lemma fill (hs : 0 < s) (hg : AllGood V s p) {w : ℂ} (hw : w ∈ ring s p (11 / 10) (39 / 10)) :
    ∃ v ∈ V, dist v w < 3 / 2 * s := by
  obtain ⟨i, hi⟩ := exists_square hs p w
  refine fill_of_good hs (hg i w hw hi) (sq_mono ?_ hi)
  have : 0 ≤ s ^ 10 := by positivity
  linarith

/-- The scale is much larger than the small side. -/
lemma small (hs : 4 ≤ s) : 10000 * s ≤ rad s := by
  have h9 : (25 : ℝ) ≤ s ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs 9)
  have := mul_le_mul_of_nonneg_right h9 (show (0 : ℝ) ≤ s by linarith)
  rw [← pow_succ] at this
  unfold rad
  norm_num at this
  linarith

/-! ### Short edges -/

variable {E : Set ℂ → ℂ → ℂ → Prop}

/-- Near a point of an edge far from both ends there is a disc without points. -/
lemma empty_near (hE : IsNetworkRule E) {x y u : ℂ} {t : ℝ} (h : E V x y)
    (hu : u ∈ segment ℝ x y) (ht : 0 ≤ t) (hx : t ≤ dist u x) (hy : t ≤ dist u y) :
    ∃ c : ℂ, dist c u ≤ t / 2 ∧ Disjoint (ball c (t / 2)) V := by
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · refine ⟨u, by rw [dist_self]; linarith, ?_⟩
    exact (empty_disc_template hS h hu hx hy).mono_left (ball_subset_ball (by linarith))
  · exact empty_disc_delaunay h hu ht hx hy

/-- A point of an edge in the middle of the ring is near one of its ends. -/
lemma near_end (hE : IsNetworkRule E) (hs : 4 ≤ s) (hg : AllGood V s p) {x y u : ℂ}
    (h : E V x y) (hu : u ∈ segment ℝ x y) (hr : u ∈ ring s p (111 / 100) (38 / 10)) :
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
  refine Set.disjoint_left.1 hdisj (mem_ball.2 ?_) hv
  linarith

/-- **Lemma 4.1 (1).** The edges which meet the ring are short. -/
lemma short_edge (hE : IsNetworkRule E) (hs : 4 ≤ s) (hg : AllGood V s p) {x y z : ℂ}
    (h : E V x y) (hz : z ∈ segment ℝ x y) (hr : z ∈ ring s p (115 / 100) (37 / 10)) :
    dist x y ≤ 13 * s := by
  by_contra hlong
  rw [not_le] at hlong
  have hsm := small hs
  have hr1 := hr.1
  have hr2 := hr.2
  have key : ∀ a b : ℂ, E V x y → segment ℝ a b = segment ℝ x y → dist a b = dist x y →
      dist z a < 3 * s → False := by
    intro a b h' hseg hd hza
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
    rcases near_end hE hs hg h' useg ur with e | e
    · have : dist u x < 3 * s := e
      have hxa : x = a ∨ x = b := by
        have hx : x ∈ segment ℝ a b := hseg ▸ left_mem_segment ℝ x y
        have hy : y ∈ segment ℝ a b := hseg ▸ right_mem_segment ℝ x y
        have h1 := dist_add_dist_of_mem_segment hx
        have h2 := dist_add_dist_of_mem_segment hy
        have h3 := dist_triangle4 x a b y
        have h4 := dist_triangle4 x b a y
        rcases eq_or_ne x a with rfl | hxa
        · exact Or.inl rfl
        rcases eq_or_ne x b with rfl | hxb
        · exact Or.inr rfl
        exfalso
        have p1 := dist_pos.2 hxa
        have p2 := dist_pos.2 hxb
        rw [dist_comm a x] at h1
        rw [dist_comm a y] at h2
        have := dist_triangle x a y
        have := dist_triangle x b y
        rw [dist_comm a y] at *
        rw [dist_comm b y] at *
        linarith
      rcases hxa with rfl | rfl
      · linarith
      · linarith
    · have : dist u y < 3 * s := e
      have hya : y = a ∨ y = b := by
        have hx : x ∈ segment ℝ a b := hseg ▸ left_mem_segment ℝ x y
        have hy : y ∈ segment ℝ a b := hseg ▸ right_mem_segment ℝ x y
        have h1 := dist_add_dist_of_mem_segment hx
        have h2 := dist_add_dist_of_mem_segment hy
        rcases eq_or_ne y a with rfl | hya
        · exact Or.inl rfl
        rcases eq_or_ne y b with rfl | hyb
        · exact Or.inr rfl
        exfalso
        have p1 := dist_pos.2 hya
        have p2 := dist_pos.2 hyb
        rw [dist_comm a x] at h1
        rw [dist_comm a y] at h2
        have := dist_triangle y a x
        have := dist_triangle y b x
        rw [dist_comm y x] at *
        rw [dist_comm y a] at *
        rw [dist_comm a x] at *
        rw [dist_comm b x] at *
        linarith
      rcases hya with rfl | rfl
      · linarith
      · linarith
  rcases near_end hE hs hg h hz ⟨by linarith, by linarith⟩ with e | e
  · exact key x y h rfl rfl e
  · exact key y x h (segment_symm ℝ y x) (dist_comm y x) e

/-! ### The inside is not seen outside -/

/-- An open convex region on the diameter `x y` which reaches far into the inner disc holds a disc
around a point of the ring. -/
lemma disc_in_region {S : Set ℂ} (hS : IsTemplate S) {x y p' : ℂ} (hxy : x ≠ y) {r : ℝ}
    (hr : 0 < r) (hx : 12 / 10 * r ≤ dist x p) (hp' : p' ∈ region S x y) (hpr : dist p' p < r) :
    ∃ c : ℂ, 11 / 10 * r ≤ dist c p ∧ dist c p ≤ 12 / 10 * r ∧ ball c (r / 100) ⊆ region S x y := by
  set d := dist x y with hd
  have hd0 : 0 < d := dist_pos.2 hxy
  have lune := region_subset_lune hS hxy hp'
  have hp'x : dist p' x < d := mem_ball.1 lune.1
  have hp'y : dist p' y < d := mem_ball.1 lune.2
  have big : r / 5 < d := by
    have := dist_triangle x p' p
    rw [dist_comm x p'] at this
    linarith
  -- the point of the segment from `x` to `p'` on the circle of radius `23 r / 20`
  have hcont : Continuous fun θ : ℝ => dist (AffineMap.lineMap x p' θ) p :=
    AffineMap.lineMap_continuous.dist continuous_const
  obtain ⟨θ, hθ, hu⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show 23 / 20 * r ∈ Icc (dist (AffineMap.lineMap x p' (1 : ℝ)) p)
        (dist (AffineMap.lineMap x p' (0 : ℝ)) p) by
      simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
      exact ⟨by linarith, by linarith⟩)
  set u := AffineMap.lineMap x p' θ with hudef
  set n := (x + y) / 2 with hn
  have useg : u ∈ segment ℝ x p' := by
    rw [segment_eq_image_lineMap]
    exact ⟨θ, hθ, rfl⟩
  have nx : dist x n = d / 2 := by
    rw [hn, dist_eq_norm, show x - (x + y) / 2 = (x - y) / 2 by ring, norm_div, hd, dist_eq_norm]
    norm_num
  have np : dist p' n < d := by
    have e : p' - n = ((p' - x) + (p' - y)) / 2 := by
      rw [hn]
      ring
    rw [dist_eq_norm, e, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_lt_iff₀ two_pos]
    refine (norm_add_le _ _).trans_lt ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  have un : dist u n < d :=
    mem_ball.1 ((convex_ball n d).segment_subset (mem_ball.2 (by rw [nx]; linarith))
      (mem_ball.2 np) useg)
  have disc : ball n (d / 2) ⊆ region S x y := by
    intro w hw
    have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    have h2 : (y - x) / 2 ≠ 0 := div_ne_zero hyx two_ne_zero
    refine ⟨(w - (x + y) / 2) / ((y - x) / 2), hS.disc_subset ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h2), ← dist_eq_norm,
        norm_div, norm_sub_rev, ← dist_eq_norm]
      simpa [hn, hd] using mem_ball.1 hw
    · dsimp only
      rw [mul_div_cancel₀ _ h2]
      ring
  have conv : Convex ℝ (region S x y) := by
    have e : region S x y
        = (fun w => (x + y) / 2 + w) '' (LinearMap.mulLeft ℝ ((y - x) / 2) '' S) := by
      rw [image_image]
      rfl
    rw [e]
    exact (hS.convex.linear_image _).translate _
  have open_ : IsOpen (region S x y) := by
    have hyx : (y - x) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hxy.symm) two_ne_zero
    have e : region S x y = (fun w => (w - (x + y) / 2) / ((y - x) / 2)) ⁻¹' S := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa [mul_div_cancel_left₀ _ hyx] using hz
      · intro hz
        refine ⟨_, hz, ?_⟩
        dsimp only
        rw [mul_div_cancel₀ _ hyx]
        ring
    rw [e]
    exact hS.isOpen.preimage ((continuous_id.sub continuous_const).div_const _)
  have xcl : x ∈ closure (region S x y) := by
    refine closure_mono disc ?_
    rw [closure_ball n (by positivity : d / 2 ≠ 0), mem_closedBall]
    exact nx.le
  have ucl : u ∈ closure (region S x y) :=
    conv.closure.segment_subset xcl (subset_closure hp') useg
  have up : dist u p = 23 / 20 * r := hu
  by_cases hfar : r / 50 ≤ dist u n
  · set lam : ℝ := r / 50 / dist u n with hlam
    have un0 : 0 < dist u n := lt_of_lt_of_le (by positivity) hfar
    have l0 : 0 < lam := by positivity
    have l1 : lam ≤ 1 := by
      rw [hlam, div_le_one un0]
      exact hfar
    have lun : lam * dist u n = r / 50 := by rw [hlam, div_mul_cancel₀ _ un0.ne']
    set c := AffineMap.lineMap u n lam with hc
    have cu : dist c u = r / 50 := by
      rw [hc, dist_lineMap_left, Real.norm_of_nonneg l0.le, lun]
    have t1 := dist_triangle c u p
    have t2 := dist_triangle u c p
    rw [dist_comm u c] at t2
    refine ⟨c, by linarith, by linarith, fun w hw => ?_⟩
    -- `w` is a convex combination of `u` and a point of the disc
    set q := n + (w - c) / (lam : ℂ) with hq
    have qd : q ∈ interior (region S x y) := by
      rw [open_.interior_eq]
      refine disc (mem_ball.2 ?_)
      rw [hq, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
        Real.norm_of_nonneg l0.le, div_lt_iff₀ l0, ← dist_eq_norm]
      refine (mem_ball.1 hw).trans_le ?_
      have : r / 50 / 2 = r / 100 := by ring
      rw [← this, ← lun]
      have := mul_le_mul_of_nonneg_left un.le l0.le
      linarith [mul_comm (d / 2) lam]
    have mem := conv.combo_closure_interior_mem_interior ucl qd (a := 1 - lam) (b := lam)
      (by linarith) l0 (by ring)
    rw [open_.interior_eq] at mem
    have e : (1 - lam) • u + lam • q = w := by
      have l0' : (lam : ℂ) ≠ 0 := by exact_mod_cast l0.ne'
      have ce : c = (1 - lam) • u + lam • n := by rw [hc, AffineMap.lineMap_apply_module]
      rw [hq, smul_add, ← add_assoc, ← ce, Complex.real_smul, mul_div_cancel₀ _ l0']
      ring
    rwa [e] at mem
  · rw [not_le] at hfar
    have t1 := dist_triangle n u p
    have t2 := dist_triangle u n p
    rw [dist_comm n u] at t1
    exact ⟨n, by linarith, by linarith, (ball_subset_ball (by linarith)).trans disc⟩

/-- A disc with a point on its boundary far from the centre of the ring, which reaches into the
inner disc, holds a disc around a point of the ring. -/
lemma disc_in_disc {x o p' : ℂ} {ρ r : ℝ} (hr : 0 < r) (hx : 12 / 10 * r ≤ dist x p)
    (hxo : dist x o = ρ) (hp' : p' ∈ ball o ρ) (hpr : dist p' p < r) :
    ∃ c : ℂ, 11 / 10 * r ≤ dist c p ∧ dist c p ≤ 12 / 10 * r ∧ ball c (r / 100) ⊆ ball o ρ := by
  have big : r / 10 < ρ := by
    have h1 := dist_triangle4 x o p' p
    rw [hxo, dist_comm o p'] at h1
    have := mem_ball.1 hp'
    linarith
  have hcont : Continuous fun θ : ℝ => dist (AffineMap.lineMap x p' θ) p :=
    AffineMap.lineMap_continuous.dist continuous_const
  obtain ⟨θ, hθ, hu⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show 23 / 20 * r ∈ Icc (dist (AffineMap.lineMap x p' (1 : ℝ)) p)
        (dist (AffineMap.lineMap x p' (0 : ℝ)) p) by
      simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
      exact ⟨by linarith, by linarith⟩)
  set u := AffineMap.lineMap x p' θ with hudef
  have uo : dist u o ≤ ρ := by
    have useg : u ∈ segment ℝ x p' := by
      rw [segment_eq_image_lineMap]
      exact ⟨θ, hθ, rfl⟩
    exact mem_closedBall.1 ((convex_closedBall o ρ).segment_subset (mem_closedBall.2 hxo.le)
      (ball_subset_closedBall hp') useg)
  have up : dist u p = 23 / 20 * r := hu
  by_cases hfar : r / 100 ≤ dist u o
  · have uo0 : 0 < dist u o := lt_of_lt_of_le (by positivity) hfar
    set lam : ℝ := r / 100 / dist u o with hlam
    have l0 : 0 ≤ lam := by positivity
    have l1 : lam ≤ 1 := by
      rw [hlam, div_le_one uo0]
      exact hfar
    have lun : lam * dist u o = r / 100 := by rw [hlam, div_mul_cancel₀ _ uo0.ne']
    set c := AffineMap.lineMap u o lam with hc
    have cu : dist c u = r / 100 := by rw [hc, dist_lineMap_left, Real.norm_of_nonneg l0, lun]
    have co : dist c o = dist u o - r / 100 := by
      rw [hc, dist_lineMap_right, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, lun]
    have t1 := dist_triangle c u p
    have t2 := dist_triangle u c p
    rw [dist_comm u c] at t2
    exact ⟨c, by linarith, by linarith, ball_subset_ball' (by linarith)⟩
  · rw [not_le] at hfar
    have t1 := dist_triangle o u p
    have t2 := dist_triangle u o p
    rw [dist_comm o u] at t1
    refine ⟨o, by linarith, by linarith, ball_subset_ball (by linarith)⟩

/-- The discs of radius `a / 100` around points of the ring hold points. -/
lemma fill_disc (hs : 4 ≤ s) (hg : AllGood V s p) {c : ℂ} (h1 : 11 / 10 * rad s ≤ dist c p)
    (h2 : dist c p ≤ 12 / 10 * rad s) :
    ∃ v ∈ V, v ∈ ball c (rad s / 100) ∧ rad s ≤ dist v p := by
  have hsm := small hs
  have hr : 0 ≤ rad s := by linarith
  obtain ⟨v, hv, hvc⟩ := fill (by linarith) hg (w := c) ⟨h1, by linarith⟩
  refine ⟨v, hv, mem_ball.2 (by linarith), ?_⟩
  have := dist_triangle c v p
  rw [dist_comm c v] at this
  linarith

/-- **Lemma 4.1 (2).** Changing the points in the inner disc does not change the edges between
points outside the disc of radius `12 / 10`. -/
lemma adj_of_agree (hE : IsNetworkRule E) (hs : 4 ≤ s) (hg : AllGood V s p) {V' : Set ℂ}
    (hV : ∀ v, rad s ≤ dist v p → (v ∈ V ↔ v ∈ V')) {x y : ℂ}
    (hx : 12 / 10 * rad s ≤ dist x p) (h : E V x y) : E V' x y := by
  have hsm := small hs
  have hr : 0 < rad s := by linarith
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · refine ⟨h.1, Set.disjoint_left.2 fun v hv hv' => ?_⟩
    by_cases hin : rad s ≤ dist v p
    · exact Set.disjoint_left.1 h.2 hv ((hV v hin).2 hv')
    obtain ⟨c, c1, c2, hc⟩ := disc_in_region hS h.1 hr hx hv (not_le.1 hin)
    obtain ⟨w, hw, hwc, -⟩ := fill_disc hs hg c1 c2
    exact Set.disjoint_left.1 h.2 (hc hwc) hw
  · obtain ⟨hne, o, ρ, hox, hoy, hd⟩ := h
    refine ⟨hne, o, ρ, hox, hoy, Set.disjoint_left.2 fun v hv hv' => ?_⟩
    by_cases hin : rad s ≤ dist v p
    · exact Set.disjoint_left.1 hd hv ((hV v hin).2 hv')
    obtain ⟨c, c1, c2, hc⟩ := disc_in_disc hr hx hox hv (not_le.1 hin)
    obtain ⟨w, hw, hwc, -⟩ := fill_disc hs hg c1 c2
    exact Set.disjoint_left.1 hd (hc hwc) hw

/-- All squares stay good when the points in the inner disc change. -/
lemma allGood_of_agree (hs : 4 ≤ s) (hg : AllGood V s p) {V' : Set ℂ}
    (hV : ∀ v, rad s ≤ dist v p → (v ∈ V ↔ v ∈ V')) : AllGood V' s p := by
  intro i w hw hwi
  have hsm := small hs
  have e : V ∩ sq (ctr s p i) (5 * s ^ 10) = V' ∩ sq (ctr s p i) (5 * s ^ 10) := by
    have key : ∀ v ∈ sq (ctr s p i) (5 * s ^ 10), (v ∈ V ↔ v ∈ V') := by
      intro v hv
      refine hV v ?_
      have s10 : 0 ≤ s ^ 10 := by positivity
      have a := norm_le_of_sq hv
      have b := norm_le_of_sq hwi
      have c := dist_triangle4 w (ctr s p i) v p
      rw [dist_comm (ctr s p i) v] at c
      have d := hw.1
      unfold rad at d ⊢
      linarith
    ext v
    exact ⟨fun h => ⟨(key v h.2).1 h.1, h.2⟩, fun h => ⟨(key v h.2).2 h.1, h.2⟩⟩
  rw [isGood_iff_inter hs, ← e, ← isGood_iff_inter hs]
  exact hg i w hw hwi

end Fence
end ProximityRoutesKPZ
