import GroupApproximation.SmoothCAT.CircleReal
import GroupApproximation.SmoothCAT.CircleClass

/-!
# Near a point, and the equation along an isometric circle

* `IsGram.arccos_triangle`: the triangle inequality in a spherical simplex.
* `star_of`: if all points near `z` have the vertices of `z` in their simplex, then all points at small
  distance from `z` lie in a common simplex with `z`, and the distance is the one in this simplex. (These
  two hold for all complexes of spherical simplices.)
* `IsGoodPair.star`: this is so near each point of a good link, and the coordinates are continuous.
* `IsGoodPair.equation`: let `c` be an isometric circle and `P x` the product of `x` with a vertex `a` of
  the simplex of `c t`. Then `P (c (t + s)) + P (c (t - s)) = 2 cos s P (c t)` for small `s`. The reason:
  moving `c t` a little towards `a` or away from it does not shorten the way from `c (t - s)` to
  `c (t + s)`.
-/

open Set Filter
open scoped Topology

namespace SmoothCAT

/-! ### The form -/

section Gram

variable {U : Type*} [Fintype U] {L : Cx U} {G : Matrix U U ℝ}

theorem gramForm_swap (hG : ∀ a b, G a b = G b a) (x y : U → ℝ) :
    gramForm G x y = gramForm G y x := by
  unfold gramForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hG b a]
  ring

theorem gramForm_lin_left (t : ℝ) (x y z : U → ℝ) :
    gramForm G (fun a => x a + t * y a) z = gramForm G x z + t * gramForm G y z := by
  simp only [gramForm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gramForm_lin_right (t : ℝ) (x y z : U → ℝ) :
    gramForm G z (fun a => x a + t * y a) = gramForm G z x + t * gramForm G z y := by
  simp only [gramForm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gramForm_mul_left (t : ℝ) (x z : U → ℝ) :
    gramForm G (fun a => t * x a) z = t * gramForm G x z := by
  simp only [gramForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gramForm_mul_right (t : ℝ) (x z : U → ℝ) :
    gramForm G z (fun a => t * x a) = t * gramForm G z x := by
  simp only [gramForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem IsGram.self_nonneg (h : IsGram L G) {s : Finset U} (hs : s ∈ L.faces) {c : U → ℝ}
    (hc : ∀ a, c a ≠ 0 → a ∈ s) : 0 ≤ gramForm G c c := by
  by_cases e : c = 0
  · rw [e]
    simp [gramForm]
  · exact (h.pos s hs c hc e).le

/-- The form at `x + t z - (⟨x,y⟩ + t ⟨z,y⟩) y`, for unit vectors `x, y, z` in one simplex. -/
theorem IsGram.quad (h : IsGram L G) {s : Finset U} (hs : s ∈ L.faces) {x y z : U → ℝ}
    (hx : ∀ a, x a ≠ 0 → a ∈ s) (hy : ∀ a, y a ≠ 0 → a ∈ s) (hz : ∀ a, z a ≠ 0 → a ∈ s)
    (x1 : gramForm G x x = 1) (y1 : gramForm G y y = 1) (z1 : gramForm G z z = 1) (t : ℝ) :
    0 ≤ (1 - gramForm G z y ^ 2) * (t * t) +
      2 * (gramForm G x z - gramForm G x y * gramForm G z y) * t + (1 - gramForm G x y ^ 2) := by
  obtain ⟨m, hm⟩ : ∃ m, m = -(gramForm G x y + t * gramForm G z y) := ⟨_, rfl⟩
  have k := h.self_nonneg hs (c := fun a => x a + t * z a + m * y a) fun a ha => by
    by_contra n
    have e1 : x a = 0 := by_contra fun q => n (hx a q)
    have e2 : y a = 0 := by_contra fun q => n (hy a q)
    have e3 : z a = 0 := by_contra fun q => n (hz a q)
    refine ha (?_ : x a + t * z a + m * y a = 0)
    rw [e1, e2, e3]
    ring
  have e : gramForm G (fun a => x a + t * z a + m * y a) (fun a => x a + t * z a + m * y a) =
      1 + t * t + m * m + 2 * t * gramForm G x z + 2 * m * gramForm G x y +
        2 * t * m * gramForm G z y := by
    rw [gramForm_lin_left m (fun a => x a + t * z a) y, gramForm_lin_left t x z,
      gramForm_lin_right m (fun a => x a + t * z a) y x, gramForm_lin_right t x z x,
      gramForm_lin_right m (fun a => x a + t * z a) y z, gramForm_lin_right t x z z,
      gramForm_lin_right m (fun a => x a + t * z a) y y, gramForm_lin_right t x z y,
      gramForm_swap h.symm z x, gramForm_swap h.symm y x, gramForm_swap h.symm y z, x1, y1, z1]
    ring
  rw [e, hm] at k
  linarith

theorem IsGram.sq_le_one (h : IsGram L G) {s : Finset U} (hs : s ∈ L.faces) {x y : U → ℝ}
    (hx : ∀ a, x a ≠ 0 → a ∈ s) (hy : ∀ a, y a ≠ 0 → a ∈ s) (x1 : gramForm G x x = 1)
    (y1 : gramForm G y y = 1) : gramForm G x y ^ 2 ≤ 1 := by
  have k := h.quad hs hx hy hy x1 y1 y1 0
  linarith

theorem IsGram.cos_arccos (h : IsGram L G) {s : Finset U} (hs : s ∈ L.faces) {x y : U → ℝ}
    (hx : ∀ a, x a ≠ 0 → a ∈ s) (hy : ∀ a, y a ≠ 0 → a ∈ s) (x1 : gramForm G x x = 1)
    (y1 : gramForm G y y = 1) : Real.cos (Real.arccos (gramForm G x y)) = gramForm G x y := by
  obtain ⟨k1, k2⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (h.sq_le_one hs hx hy x1 y1))
  exact Real.cos_arccos k1 k2

/-- **The triangle inequality in a spherical simplex.** -/
theorem IsGram.arccos_triangle (h : IsGram L G) {s : Finset U} (hs : s ∈ L.faces) {x y z : U → ℝ}
    (hx : ∀ a, x a ≠ 0 → a ∈ s) (hy : ∀ a, y a ≠ 0 → a ∈ s) (hz : ∀ a, z a ≠ 0 → a ∈ s)
    (x1 : gramForm G x x = 1) (y1 : gramForm G y y = 1) (z1 : gramForm G z z = 1) :
    Real.arccos (gramForm G x z) ≤ Real.arccos (gramForm G x y) + Real.arccos (gramForm G y z) := by
  have d := discrim_le_zero (h.quad hs hx hy hz x1 y1 z1)
  have c1 := h.cos_arccos hs hx hy x1 y1
  have c2 := h.cos_arccos hs hy hz y1 z1
  have p1 := h.sq_le_one hs hx hy x1 y1
  rw [gramForm_swap h.symm z y] at d
  unfold discrim at d
  have q : (gramForm G x z - gramForm G x y * gramForm G y z) ^ 2 ≤
      (1 - gramForm G x y ^ 2) * (1 - gramForm G y z ^ 2) := by linarith
  have q' := (abs_le.1 (Real.abs_le_sqrt q)).1
  rw [Real.sqrt_mul (sub_nonneg.2 p1)] at q'
  rcases le_total (Real.arccos (gramForm G x y) + Real.arccos (gramForm G y z)) Real.pi with j | j
  · have e : Real.cos (Real.arccos (gramForm G x y) + Real.arccos (gramForm G y z)) ≤
        gramForm G x z := by
      rw [Real.cos_add, c1, c2, Real.sin_arccos, Real.sin_arccos]
      linarith
    refine (Real.arccos_le_arccos e).trans_eq (Real.arccos_cos ?_ j)
    exact add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
  · exact (Real.arccos_le_pi _).trans j

/-! ### Points -/

theorem Sph.nonneg (x : Sph L G) (a : U) : 0 ≤ x.1 a := by
  obtain ⟨h, -⟩ := x.2.1
  exact h a

theorem Sph.gram_self (x : Sph L G) : gramForm G x.1 x.1 = 1 := x.2.2

theorem Sph.exists_face (x : Sph L G) : ∃ s ∈ L.faces, ∀ a, x.1 a ≠ 0 → a ∈ s := by
  obtain ⟨-, h | h⟩ := x.2.1
  · exfalso
    have k := x.gram_self
    rw [h] at k
    simp [gramForm] at k
  · exact h

theorem Sph.exists_ne_zero (x : Sph L G) : ∃ a, x.1 a ≠ 0 := by
  by_contra h
  have k := x.gram_self
  have e : x.1 = 0 := funext fun a => by_contra fun n => h ⟨a, n⟩
  rw [e] at k
  simp [gramForm] at k

theorem chain_star (h : IsGram L G) {r : ℝ} {x w : Sph L G} {b : ℝ}
    (hc : Chain Sph.cell Sph.len x w b)
    (H : ∀ y : Sph L G, Sph.cell y w → Real.arccos (gramForm G y.1 w.1) < r →
      ∀ a, w.1 a ≠ 0 → y.1 a ≠ 0) (hb : b < r) :
    Sph.cell x w ∧ Real.arccos (gramForm G x.1 w.1) ≤ b := by
  induction hc with
  | nil x =>
    obtain ⟨s, hs, k⟩ := x.exists_face
    refine ⟨⟨s, hs, k, k⟩, ?_⟩
    rw [x.gram_self, Real.arccos_one]
  | @cons x y w _ hxy _ ih =>
    have len0 : 0 ≤ Sph.len x y := Real.arccos_nonneg _
    obtain ⟨c1, c2⟩ := ih H (by linarith)
    have k := H y c1 (by linarith)
    obtain ⟨s, hs, s1, s2⟩ := hxy
    have s3 : ∀ a, w.1 a ≠ 0 → a ∈ s := fun a ha => s2 a (k a ha)
    exact ⟨⟨s, hs, s1, s3⟩, (h.arccos_triangle hs s1 s2 s3 x.gram_self y.gram_self w.gram_self).trans
      (add_le_add (le_refl (Sph.len x y)) c2)⟩

/-- Suppose that every point in a common simplex with `z` at distance less than `r` (in this simplex) has
the vertices of `z` in its own simplex. Then all points at distance less than `r` from `z` lie in a common
simplex with `z`, and the distance is the one in this simplex. -/
theorem star_of (h : IsGram L G) [d : MetricSpace (Sph L G)] (hd : IsLinkMetric L G d) {r : ℝ}
    (hr : r ≤ Real.pi) {z : Sph L G}
    (H : ∀ y : Sph L G, Sph.cell y z → Real.arccos (gramForm G y.1 z.1) < r →
      ∀ a, z.1 a ≠ 0 → y.1 a ≠ 0) {x : Sph L G} (hx : dist x z < r) :
    Sph.cell x z ∧ dist x z = Real.arccos (gramForm G x.1 z.1) := by
  obtain ⟨_, hb, hc⟩ := IsCutChainMetric.chain hd x z (hx.trans_le hr) r hx
  have c1 := (chain_star h hc H hb).1
  refine ⟨c1, le_antisymm (IsCutChainMetric.le hd x z c1) ?_⟩
  by_contra n
  obtain ⟨_, hb', hc'⟩ := IsCutChainMetric.chain hd x z (hx.trans_le hr)
    (min r (Real.arccos (gramForm G x.1 z.1))) (lt_min hx (not_le.1 n))
  exact absurd (chain_star h hc' H (hb'.trans_le (min_le_left _ _))).2
    (not_le.2 (hb'.trans_le (min_le_right _ _)))

end Gram

/-! ### Circles -/

/-- `c` is an isometric circle of length `l`. -/
structure IsCircle {X : Type*} [MetricSpace X] (c : ℝ → X) (l : ℝ) : Prop where
  per : ∀ s, c (s + l) = c s
  iso : ∀ s t, |s - t| ≤ l / 2 → dist (c s) (c t) = |s - t|

theorem IsCircle.reverse {X : Type*} [MetricSpace X] {c : ℝ → X} {l : ℝ} (h : IsCircle c l) :
    IsCircle (fun t => c (-t)) l where
  per s := by
    have k := h.per (-(s + l))
    refine (?_ : c (-(s + l)) = c (-s))
    rw [← k]
    congr 1
    ring
  iso s t hst := by
    have e : |-s - -t| = |s - t| := by
      rw [← abs_neg]
      congr 1
      ring
    refine (?_ : dist (c (-s)) (c (-t)) = |s - t|)
    rw [h.iso (-s) (-t) (by rw [e]; exact hst), e]

/-- An isometric circle is injective on each half-open interval of length `l`. -/
theorem IsCircle.injective {X : Type*} [MetricSpace X] {c : ℝ → X} {l : ℝ} (h : IsCircle c l) {s t : ℝ}
    (h1 : s < t) (h2 : t < s + l) : c s ≠ c t := by
  intro e
  rcases le_total (t - s) (l / 2) with k | k
  · have a : |s - t| = t - s := by
      rw [abs_sub_comm]
      exact abs_of_pos (sub_pos.2 h1)
    have j := h.iso s t (by rw [a]; exact k)
    rw [e, dist_self, a] at j
    linarith
  · have a : |t - (s + l)| = s + l - t := by
      rw [abs_sub_comm]
      exact abs_of_pos (sub_pos.2 h2)
    have j := h.iso t (s + l) (by rw [a]; linarith)
    rw [h.per, e, dist_self, a] at j
    linarith

theorem tendsto_add_right (t : ℝ) : Tendsto (fun s : ℝ => t + s) (𝓝[>] 0) (𝓝 t) := by
  have h : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 (t + 0)) :=
    (continuous_const.add continuous_id).tendsto 0
  rw [add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_sub_right (t : ℝ) : Tendsto (fun s : ℝ => t - s) (𝓝[>] 0) (𝓝 t) := by
  have h : Tendsto (fun s : ℝ => t - s) (𝓝 0) (𝓝 (t - 0)) :=
    (continuous_const.sub continuous_id).tendsto 0
  rw [sub_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem eventually_Ioo {e : ℝ} (he : 0 < e) : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 e := Ioo_zero_mem he

theorem continuous_shift {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) : Continuous fun s => f (t + s) :=
  hf.comp (continuous_const.add continuous_id)

section Good

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {L : Cx (V ⊕ W)}
  {Γ : SimpleGraph V} {G : Matrix (V ⊕ W) (V ⊕ W) ℝ}

/-- In one simplex the coordinates are Lipschitz functions. -/
theorem IsGoodPair.abs_sub_le (h : IsGoodPair Γ L G) {x y : Sph L G} (hc : Sph.cell x y) (a : V ⊕ W) :
    |x.1 a - y.1 a| ≤ 2 * Real.arccos (gramForm G x.1 y.1) := by
  obtain ⟨s, hs, s1, s2⟩ := hc
  have supp : ∀ b, x.1 b + (-1) * y.1 b ≠ 0 → b ∈ s := by
    intro b hb
    by_contra n
    have e1 : x.1 b = 0 := by_contra fun q => n (s1 b q)
    have e2 : y.1 b = 0 := by_contra fun q => n (s2 b q)
    refine hb ?_
    rw [e1, e2]
    ring
  have k : 3 / 4 * (x.1 a + (-1) * y.1 a) ^ 2 ≤
      gramForm G (fun b => x.1 b + (-1) * y.1 b) (fun b => x.1 b + (-1) * y.1 b) :=
    h.ge hs (c := fun b => x.1 b + (-1) * y.1 b) supp a
  rw [gramForm_lin_left, gramForm_lin_right, gramForm_lin_right, gramForm_swap h.symm y.1 x.1,
    x.gram_self, y.gram_self] at k
  have e := h.isGram.cos_arccos hs s1 s2 x.gram_self y.gram_self
  have b := Real.one_sub_sq_div_two_le_cos (x := Real.arccos (gramForm G x.1 y.1))
  rw [e] at b
  have p := sq_nonneg (Real.arccos (gramForm G x.1 y.1))
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (Real.arccos_nonneg _))
  have q : (x.1 a - y.1 a) ^ 2 = (x.1 a + (-1) * y.1 a) ^ 2 := by ring
  rw [q, mul_pow]
  linarith

/-- Near each point `z` of a good link. -/
theorem IsGoodPair.star (h : IsGoodPair Γ L G) [d : MetricSpace (Sph L G)] (hd : IsLinkMetric L G d)
    (z : Sph L G) : ∃ r > 0, ∀ x : Sph L G, dist x z < r → Sph.cell x z ∧
      dist x z = Real.arccos (gramForm G x.1 z.1) ∧ (∀ a, z.1 a ≠ 0 → x.1 a ≠ 0) ∧
        ∀ a, |x.1 a - z.1 a| ≤ 2 * dist x z := by
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a, z.1 a ≠ 0 → 2 * r < z.1 a := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : z.1 a = 0
    · exact Eventually.of_forall fun _ k => absurd ha k
    · have pos : 0 < z.1 a := lt_of_le_of_ne (z.nonneg a) (Ne.symm ha)
      filter_upwards [Ioo_zero_mem (half_pos pos)] with r hr _
      linarith [hr.2]
  obtain ⟨r, h1, h2⟩ := (ev.and (eventually_Ioo Real.pi_pos)).exists
  have H : ∀ y : Sph L G, Sph.cell y z → Real.arccos (gramForm G y.1 z.1) < r →
      ∀ a, z.1 a ≠ 0 → y.1 a ≠ 0 := by
    intro y hy k a ha e
    have j := h.abs_sub_le hy a
    rw [e, zero_sub, abs_neg, abs_of_nonneg (z.nonneg a)] at j
    linarith [h1 a ha]
  refine ⟨r, h2.1, fun x hx => ?_⟩
  obtain ⟨c1, c2⟩ := star_of h.isGram hd h2.2.le H hx
  exact ⟨c1, c2, H x c1 (by rw [← c2]; exact hx), fun a => by rw [c2]; exact h.abs_sub_le c1 a⟩

/-- The product with a vertex in `W` of the simplex is the coordinate. -/
theorem IsGoodPair.gramForm_single_right (h : IsGoodPair Γ L G) (x : Sph L G) {u : W}
    (hu : x.1 (Sum.inr u) ≠ 0) : gramForm G x.1 (Pi.single (Sum.inr u) 1) = x.1 (Sum.inr u) := by
  obtain ⟨s, hs, k⟩ := x.exists_face
  obtain ⟨e, he⟩ : ∃ e : V ⊕ W → ℝ, e = Pi.single (Sum.inr u) 1 := ⟨_, rfl⟩
  have e0 : e (Sum.inr u) = 1 := by rw [he, Pi.single_eq_same]
  have e1 : ∀ b, b ≠ Sum.inr u → e b = 0 := fun b hb => by rw [he, Pi.single_eq_of_ne hb]
  have supp : ∀ b, e b ≠ 0 → b ∈ s := by
    intro b hb
    by_cases q : b = Sum.inr u
    · rw [q]
      exact k _ hu
    · exact absurd (e1 b q) hb
  have z0 : leftForm G x.1 e = 0 := by
    unfold leftForm
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun w _ => by
      rw [e1 (Sum.inl w) Sum.inl_ne_inr, mul_zero]
  have z1 : ∀ v, v ≠ u → x.1 (Sum.inr v) * e (Sum.inr v) = 0 := fun v hv => by
    rw [e1 (Sum.inr v) fun q => hv (Sum.inr.inj q), mul_zero]
  rw [← he, h.gramForm_eq hs k supp, z0, zero_add, Fintype.sum_eq_single u z1, e0, mul_one]

variable [d : MetricSpace (Sph L G)] {c : ℝ → Sph L G} {l : ℝ}

theorem IsGoodPair.near (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) (t : ℝ) : ∀ᶠ s in 𝓝 t, Sph.cell (c s) (c t) ∧
      Real.arccos (gramForm G (c s).1 (c t).1) = |s - t| ∧
        (∀ a, (c t).1 a ≠ 0 → (c s).1 a ≠ 0) ∧ ∀ a, |(c s).1 a - (c t).1 a| ≤ 2 * |s - t| := by
  obtain ⟨_, r0, k⟩ := h.star hd (c t)
  filter_upwards [Metric.ball_mem_nhds t (lt_min r0 (half_pos hl))] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have e := hc.iso s t (hs.le.trans (min_le_right _ _))
  obtain ⟨k1, k2, k3, k4⟩ := k (c s) (by rw [e]; exact hs.trans_le (min_le_left _ _))
  exact ⟨k1, by rw [← k2, e], k3, fun a => by rw [← e]; exact k4 a⟩

theorem IsGoodPair.continuous_coord (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) (a : V ⊕ W) : Continuous fun t => (c t).1 a := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun s : ℝ => 2 * |s - t|) ?_ ?_
  · filter_upwards [h.near hd hl hc t] with s hs
    rw [Real.dist_eq]
    exact hs.2.2.2 a
  · have k : Continuous fun s : ℝ => 2 * |s - t| := by fun_prop
    have j : Tendsto (fun s : ℝ => 2 * |s - t|) (𝓝 t) (𝓝 (2 * |t - t|)) := k.tendsto t
    rwa [sub_self, abs_zero, mul_zero] at j

/-- **The equation along the circle.** -/
theorem IsGoodPair.equation (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) {t : ℝ} {a : V ⊕ W} (ha : (c t).1 a ≠ 0) :
    CosEq (fun s => gramForm G (c s).1 (Pi.single a 1)) t := by
  have n := h.near hd hl hc t
  unfold CosEq
  filter_upwards [(tendsto_add_right t).eventually n, (tendsto_sub_right t).eventually n,
    Ioo_zero_mem (lt_min Real.pi_pos (div_pos hl (by norm_num : (0 : ℝ) < 4)))] with s h1 h2 h3
  refine (?_ : gramForm G (c (t + s)).1 (Pi.single a 1) + gramForm G (c (t - s)).1 (Pi.single a 1) =
    2 * Real.cos s * gramForm G (c t).1 (Pi.single a 1))
  obtain ⟨s0, s1⟩ := h3
  have s2 : s < Real.pi := s1.trans_le (min_le_left _ _)
  have s3 : s < l / 4 := s1.trans_le (min_le_right _ _)
  obtain ⟨y1, y2, -⟩ := h1
  obtain ⟨x1, x2, -⟩ := h2
  have ay : |t + s - t| = s := by
    rw [add_sub_cancel_left]
    exact abs_of_pos s0
  have ax : |t - s - t| = s := by
    rw [sub_sub_cancel_left, abs_neg]
    exact abs_of_pos s0
  have dxy : dist (c (t - s)) (c (t + s)) = 2 * s := by
    have e : |t - s - (t + s)| = 2 * s := by
      have e' : t - s - (t + s) = -(2 * s) := by ring
      rw [e', abs_neg]
      exact abs_of_pos (mul_pos two_pos s0)
    rw [hc.iso _ _ (by rw [e]; linarith), e]
  obtain ⟨fy, hfy, fy1, fy2⟩ := y1
  obtain ⟨fx, hfx, fx1, fx2⟩ := x1
  have cy : gramForm G (c (t + s)).1 (c t).1 = Real.cos s := by
    rw [← h.isGram.cos_arccos hfy fy1 fy2 (Sph.gram_self _) (Sph.gram_self _), y2, ay]
  have cx : gramForm G (c (t - s)).1 (c t).1 = Real.cos s := by
    rw [← h.isGram.cos_arccos hfx fx1 fx2 (Sph.gram_self _) (Sph.gram_self _), x2, ax]
  obtain ⟨z, hz⟩ : ∃ z, z = c t := ⟨_, rfl⟩
  rw [← hz] at ha fy2 fx2 cy cx ⊢
  obtain ⟨e, he⟩ : ∃ e : V ⊕ W → ℝ, e = Pi.single a 1 := ⟨_, rfl⟩
  have ea : e a = 1 := by rw [he, Pi.single_eq_same]
  have eb : ∀ b, b ≠ a → e b = 0 := fun b hb => by rw [he, Pi.single_eq_of_ne hb]
  rw [← he]
  have za : 0 < z.1 a := lt_of_le_of_ne (z.nonneg a) (Ne.symm ha)
  refine add_eq_of_min (D := gramForm G e e) s0 s2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) za] with k hk
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hk
  have k1 : 0 < z.1 a + k := by linarith [(abs_lt.1 hk).1]
  obtain ⟨w, hw⟩ : ∃ w : V ⊕ W → ℝ, w = fun b => z.1 b + k * e b := ⟨_, rfl⟩
  have wv : ∀ b, w b = z.1 b + k * e b := fun b => congrFun hw b
  have wa : w a = z.1 a + k := by rw [wv, ea, mul_one]
  have wb : ∀ b, b ≠ a → w b = z.1 b := fun b hb => by rw [wv, eb b hb, mul_zero, add_zero]
  have wsupp : ∀ b, w b ≠ 0 → z.1 b ≠ 0 := by
    intro b hb
    by_cases q : b = a
    · rw [q]
      exact ha
    · rwa [wb b q] at hb
  have wpos : ∀ b, 0 ≤ w b := by
    intro b
    by_cases q : b = a
    · rw [q, wa]
      exact k1.le
    · rw [wb b q]
      exact z.nonneg b
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + k * (2 * gramForm G z.1 e) + k ^ 2 * gramForm G e e := ⟨_, rfl⟩
  have wN : gramForm G w w = N := by
    rw [hw, gramForm_lin_left, gramForm_lin_right, gramForm_lin_right, gramForm_swap h.symm e z.1,
      z.gram_self, hN]
    ring
  have Npos : 0 < N := by
    rw [← wN]
    refine h.isGram.pos fx hfx w (fun b hb => fx2 b (wsupp b hb)) fun q => ?_
    rw [q] at wa
    exact k1.ne wa
  have rpos : 0 < √N := Real.sqrt_pos.2 Npos
  obtain ⟨z', hz'⟩ : ∃ z' : Sph L G, z'.1 = fun b => (√N)⁻¹ * w b := by
    refine ⟨⟨fun b => (√N)⁻¹ * w b, ⟨fun b => mul_nonneg (inv_nonneg.2 rpos.le) (wpos b),
      Or.inr ⟨fx, hfx, fun b hb => fx2 b (wsupp b (right_ne_zero_of_mul hb))⟩⟩, ?_⟩, rfl⟩
    rw [gramForm_mul_left, gramForm_mul_right, wN]
    have q := Real.mul_self_sqrt Npos.le
    calc (√N)⁻¹ * ((√N)⁻¹ * N) = (√N)⁻¹ * ((√N)⁻¹ * (√N * √N)) := by rw [q]
      _ = 1 := by rw [inv_mul_cancel_left₀ rpos.ne', inv_mul_cancel₀ rpos.ne']
  have zsupp : ∀ b, z'.1 b ≠ 0 → z.1 b ≠ 0 := fun b hb => by
    rw [hz'] at hb
    exact wsupp b (right_ne_zero_of_mul hb)
  have val : ∀ x : V ⊕ W → ℝ, gramForm G x z.1 = Real.cos s →
      gramForm G x z'.1 = (Real.cos s + k * gramForm G x e) / √N := by
    intro x hx
    rw [hz', gramForm_mul_right, hw, gramForm_lin_right, hx, div_eq_inv_mul]
  have d1 : dist (c (t - s)) z' ≤ Real.arccos ((Real.cos s + k * gramForm G (c (t - s)).1 e) / √N) := by
    rw [← val _ cx]
    exact IsCutChainMetric.le hd _ _ ⟨fx, hfx, fx1, fun b hb => fx2 b (zsupp b hb)⟩
  have d2 : dist (c (t + s)) z' ≤ Real.arccos ((Real.cos s + k * gramForm G (c (t + s)).1 e) / √N) := by
    rw [← val _ cy]
    exact IsCutChainMetric.le hd _ _ ⟨fy, hfy, fy1, fun b hb => fy2 b (zsupp b hb)⟩
  rw [← hN]
  have tri := dist_triangle_right (c (t - s)) (c (t + s)) z'
  rw [dxy] at tri
  linarith

/-- The coordinate at a vertex in `W` satisfies the equation where it is positive. -/
theorem IsGoodPair.cosEq_right (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) {t : ℝ} {u : W} (hu : 0 < (c t).1 (Sum.inr u)) :
    CosEq (fun s => (c s).1 (Sum.inr u)) t := by
  have n := h.near hd hl hc t
  have k := h.equation hd hl hc hu.ne'
  unfold CosEq at k ⊢
  filter_upwards [k, (tendsto_add_right t).eventually n, (tendsto_sub_right t).eventually n]
    with s h0 h1 h2
  have h0' : gramForm G (c (t + s)).1 (Pi.single (Sum.inr u) 1) +
      gramForm G (c (t - s)).1 (Pi.single (Sum.inr u) 1) =
        2 * Real.cos s * gramForm G (c t).1 (Pi.single (Sum.inr u) 1) := h0
  rw [h.gramForm_single_right _ hu.ne', h.gramForm_single_right _ (h1.2.2.1 _ hu.ne'),
    h.gramForm_single_right _ (h2.2.2.1 _ hu.ne')] at h0'
  exact h0'

end Good

end SmoothCAT
