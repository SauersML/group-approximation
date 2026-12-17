import Mathlib

/-!
# Local geodesics in locally Hadamard spaces

`Loc Y r` says that points of `Y` at distance less than `r` are joined by segments and satisfy the
inequality of Stewart. We prove, for such a space:

* `Loc.busemann`: the distance of two short segments is a convex function;
* `Loc.four`: the inequality of Reshetnyak for four points;
* `Loc.conv`: the distance of two local geodesics that stay close to each other is convex;
* `Loc.near`: if `Y` is complete, the ends of a local geodesic can be moved by `r / 32`, and the
  local geodesic follows. (Alexander and Bishop; Bridson and Haefliger, Lemma II.4.3. Here the
  induction is by halves, with the contraction principle for the point in the middle.)

These are the local steps in the theorem of Cartan and Hadamard.
-/

open Set Filter Topology

namespace SmoothCAT

variable {Y : Type*} [MetricSpace Y]

/-! ### Short segments -/

/-- `m` divides a segment from `x` to `y` in the ratio `t : 1 - t`. -/
def At (t : ℝ) (x y m : Y) : Prop :=
  dist x m = t * dist x y ∧ dist m y = (1 - t) * dist x y

theorem At.symm {t : ℝ} {x y m : Y} (h : At t x y m) : At (1 - t) y x m := by
  constructor
  · rw [dist_comm y m, dist_comm y x]
    exact h.2
  · rw [dist_comm m x, dist_comm y x, sub_sub_cancel]
    exact h.1

/-- Points at distance less than `r` are joined by segments, and the inequality of Stewart holds. -/
structure Loc (Y : Type*) [MetricSpace Y] (r : ℝ) : Prop where
  pos : 0 < r
  seg : ∀ x y : Y, dist x y < r → ∀ t ∈ Icc (0 : ℝ) 1, ∃ m, At t x y m
  stewart : ∀ (x y m z : Y) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → dist x y < r → dist z x < r →
    dist z y < r → At t x y m →
    dist z m ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

namespace Loc

variable {r : ℝ}

theorem one_sub_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩

theorem uniq (h : Loc Y r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x y m m' : Y} (hd : dist x y < r)
    (h1 : At t x y m) (h2 : At t x y m') : m = m' := by
  have a1 : dist m' x = t * dist x y := by
    rw [dist_comm]
    exact h2.1
  have a2 : dist m' y = (1 - t) * dist x y := h2.2
  have l1 : dist m' x < r := by
    rw [a1]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hd
  have l2 : dist m' y < r := by
    rw [a2]
    exact (mul_le_of_le_one_left dist_nonneg (one_sub_mem ht).2).trans_lt hd
  have k := h.stewart x y m m' t ht hd l1 l2 h1
  rw [a1, a2] at k
  have k2 : dist m' m ^ 2 ≤ 0 := k.trans_eq (by ring)
  have k3 : dist m' m = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm k2 (sq_nonneg _))
  exact (dist_eq_zero.1 k3).symm

/-- Two segments from one point contract linearly towards it. -/
theorem contract (h : Loc Y r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b y z m m' : Y}
    (hby : dist b y < r) (hbz : dist b z < r) (hyz : dist y z < r) (h1 : At t b y m)
    (h2 : At t b z m') : dist m m' ≤ t * dist y z := by
  have hzb : dist z b < r := by rwa [dist_comm]
  have hzy : dist z y < r := by rwa [dist_comm]
  have k1 := h.stewart b y m z t ht hby hzb hzy h1
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have lz : dist z m < r := by
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (dist z b) (dist z y) := ⟨_, rfl⟩
    have q1 : dist z b ≤ Q := by
      rw [hQ]
      exact le_max_left _ _
    have q2 : dist z y ≤ Q := by
      rw [hQ]
      exact le_max_right _ _
    have q0 : 0 ≤ Q := dist_nonneg.trans q1
    have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg q1 2) ht'
    have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg q2 2) ht.1
    have s3 := mul_nonneg (mul_nonneg ht.1 ht') (sq_nonneg (dist b y))
    have s4 : dist z m ^ 2 ≤ Q ^ 2 := by linarith
    have s5 := (sq_le_sq₀ dist_nonneg q0).1 s4
    refine s5.trans_lt ?_
    rw [hQ]
    exact max_lt hzb hzy
  have lb : dist m b < r := by
    rw [dist_comm, h1.1]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hby
  have lm : dist m z < r := by rwa [dist_comm]
  have k2 := h.stewart b z m' m t ht hbz lb lm h2
  rw [dist_comm z m, dist_comm z b, dist_comm z y] at k1
  rw [dist_comm m b, h1.1] at k2
  have k3 : dist m m' ^ 2 ≤ (t * dist y z) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left k1 ht.1]
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).1 k3

/-- The distance of two short segments is convex. -/
theorem busemann (h : Loc Y r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x y x' y' m m' : Y}
    (h1 : At t x y m) (h2 : At t x' y' m') (a1 : dist x y < r) (a2 : dist x y' < r)
    (a3 : dist x' y' < r) (a4 : dist x x' < r) (a5 : dist y y' < r) :
    dist m m' ≤ (1 - t) * dist x x' + t * dist y y' := by
  obtain ⟨n, hn⟩ := h.seg x y' a2 t ht
  have k1 := h.contract ht a1 a2 a5 h1 hn
  have k2 := h.contract (one_sub_mem ht) (b := y') (y := x) (z := x') (by rwa [dist_comm])
    (by rwa [dist_comm]) a4 hn.symm h2.symm
  linarith [dist_triangle m n m']

/-- The inequality of Reshetnyak for four points: the squares of the diagonals `p s` and `q w`. -/
theorem four (h : Loc Y r) {p q s w : Y} (h1 : dist p q < r) (h2 : dist p s < r)
    (h3 : dist p w < r) (h4 : dist q s < r) (h5 : dist w s < r) :
    dist p s ^ 2 + dist q w ^ 2 ≤
      dist p q ^ 2 + dist w s ^ 2 + 2 * dist p w * dist q s := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist p w) with hu | hu
  · have e : p = w := dist_eq_zero.1 hu.symm
    rw [← e, dist_self, dist_comm q p]
    linarith
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist q s) with hv | hv
  · have e : q = s := dist_eq_zero.1 hv.symm
    rw [← e, dist_self, dist_comm w q]
    linarith
  obtain ⟨u, eu⟩ : ∃ u, u = dist p w := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = dist q s := ⟨_, rfl⟩
  rw [← eu] at hu
  rw [← ev] at hv
  have uv : 0 < u + v := add_pos hu hv
  obtain ⟨t, et⟩ : ∃ t, t = u / (u + v) := ⟨_, rfl⟩
  have e1 : t * (u + v) = u := by rw [et, div_mul_cancel₀ _ uv.ne']
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    rw [et]
    exact ⟨div_nonneg hu.le uv.le, (div_le_one uv).2 (by linarith)⟩
  obtain ⟨x, hx⟩ := h.seg p s h2 t ht
  have k1 := h.stewart p s x q t ht h2 (by rwa [dist_comm]) h4 hx
  have k2 := h.stewart p s x w t ht h2 (by rwa [dist_comm]) h5 hx
  have k3 : dist q w ≤ dist q x + dist w x := dist_triangle_right q w x
  rw [dist_comm q p, ← ev] at k1
  rw [dist_comm w p, ← eu] at k2
  rw [← eu, ← ev]
  obtain ⟨X, eX⟩ : ∃ X, X = dist q x := ⟨_, rfl⟩
  obtain ⟨W, eW⟩ : ∃ W, W = dist w x := ⟨_, rfl⟩
  obtain ⟨a, ea⟩ : ∃ a, a = dist p q := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = dist p s := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c, c = dist w s := ⟨_, rfl⟩
  rw [← eX, ← ea, ← eb] at k1
  rw [← eW, ← eb, ← ec] at k2
  rw [← eX, ← eW] at k3
  rw [← ea, ← eb, ← ec]
  have K1 : (u + v) * X ^ 2 ≤ v * a ^ 2 + u * v ^ 2 - u * (1 - t) * b ^ 2 := by
    refine (mul_le_mul_of_nonneg_left k1 uv.le).trans_eq ?_
    linear_combination (v ^ 2 - a ^ 2 - (1 - t) * b ^ 2) * e1
  have K2 : (u + v) * W ^ 2 ≤ v * u ^ 2 + u * c ^ 2 - u * (1 - t) * b ^ 2 := by
    refine (mul_le_mul_of_nonneg_left k2 uv.le).trans_eq ?_
    linear_combination (c ^ 2 - u ^ 2 - (1 - t) * b ^ 2) * e1
  have K1' := mul_le_mul_of_nonneg_left K1 hu.le
  have K2' := mul_le_mul_of_nonneg_left K2 hv.le
  have K3 : u * v * dist q w ^ 2 ≤ u * v * (X + W) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg k3 2) (mul_pos hu hv).le
  have K4 : u * v * (X + W) ^ 2 ≤ u * ((u + v) * X ^ 2) + v * ((u + v) * W ^ 2) := by
    nlinarith [sq_nonneg (u * X - v * W)]
  have E : u * (u * (1 - t) * b ^ 2) + v * (u * (1 - t) * b ^ 2) = u * v * b ^ 2 := by
    linear_combination (-u * b ^ 2) * e1
  have K5 : u * v * (b ^ 2 + dist q w ^ 2) ≤ u * v * (a ^ 2 + c ^ 2 + 2 * u * v) := by
    linarith
  exact le_of_mul_le_mul_left K5 (mul_pos hu hv)

end Loc

/-! ### Two elementary tools -/

/-- A continuous function on `[0,1]` that is at most the mean of its values at two points at the same
distance to the left and to the right takes its maximum at an end. -/
theorem midpoint_max_principle {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1)) (h0 : φ 0 ≤ 0) (h1 : φ 1 ≤ 0)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ η > 0, η ≤ t ∧ η ≤ 1 - t ∧ φ t ≤ (φ (t - η) + φ (t + η)) / 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ 0 := by
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hc
  have hmax' : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ φ a := isMaxOn_iff.1 hmax
  suffices H : φ a ≤ 0 from fun t ht => (hmax' t ht).trans H
  by_contra hpos
  rw [not_le] at hpos
  have cl : IsCompact (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {φ a}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨b, ⟨hb, hb'⟩, hmin⟩ := cl.exists_isLeast ⟨a, ha, rfl⟩
  have hb'' : φ b = φ a := hb'
  have b0 : 0 < b := by
    refine lt_of_le_of_ne hb.1 fun e => ?_
    rw [← e] at hb''
    linarith
  have b1 : b < 1 := by
    refine lt_of_le_of_ne hb.2 fun e => ?_
    rw [e] at hb''
    linarith
  obtain ⟨η, hη, e1, e2, e3⟩ := h b ⟨b0, b1⟩
  have m1 : b - η ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m2 : b + η ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have k1 := hmax' _ m1
  have k2 := hmax' _ m2
  have k3 : φ (b - η) = φ a := le_antisymm k1 (by linarith)
  have k4 : b ≤ b - η := hmin ⟨m1, k3⟩
  linarith

theorem exists_small {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) : ∃ η > 0, ∀ ε ≤ η, L * ε ≤ c := by
  have k : 0 < L + 1 := by linarith
  refine ⟨c / (L + 1), div_pos hc k, fun ε hε => ?_⟩
  refine (mul_le_mul_of_nonneg_left hε hL).trans ?_
  rw [mul_div_assoc', div_le_iff₀ k]
  linarith

theorem exists_le_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ η > 0, η ≤ a ∧ η ≤ b :=
  ⟨min a b, lt_min ha hb, min_le_left _ _, min_le_right _ _⟩

theorem exists_le_four {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ η > 0, η ≤ a ∧ η ≤ b ∧ η ≤ c ∧ η ≤ d := by
  obtain ⟨p, hp, p1, p2⟩ := exists_le_two ha hb
  obtain ⟨q, hq, q1, q2⟩ := exists_le_two hc hd
  obtain ⟨η, h0, h1, h2⟩ := exists_le_two hp hq
  exact ⟨η, h0, h1.trans p1, h1.trans p2, h2.trans q1, h2.trans q2⟩

/-! ### Local geodesics -/

/-- `f` is a local geodesic on `[0,1]` with the constant speed `L`. -/
def LG (f : ℝ → Y) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ δ > 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → t - s ≤ δ → dist (f s) (f t) = L * (t - s)

namespace LG

variable {f g : ℝ → Y} {L L' : ℝ}

theorem of_forall (hL : 0 ≤ L)
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → dist (f s) (f t) = L * (t - s)) : LG f L :=
  ⟨hL, 1, one_pos, fun s t a b c _ => h s t a b c⟩

theorem const (y : Y) : LG (fun _ => y) 0 :=
  of_forall le_rfl fun s t _ _ _ => by rw [dist_self, zero_mul]

theorem continuousOn (h : LG f L) : ContinuousOn f (Icc 0 1) := by
  obtain ⟨hL, δ, hδ, H⟩ := h
  have H' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| ≤ δ →
      dist (f t) (f s) = L * |t - s| := by
    intro s hs t ht k
    rcases le_total s t with l | l
    · rw [abs_of_nonneg (sub_nonneg.2 l)] at k ⊢
      rw [dist_comm]
      exact H s t hs.1 l ht.2 k
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 l)] at k ⊢
      exact H t s ht.1 l hs.2 k
  refine Metric.continuousOn_iff.2 fun s hs ε hε => ?_
  have k : 0 < L + 1 := by linarith
  refine ⟨min δ (ε / (L + 1)), lt_min hδ (div_pos hε k), fun t ht hts => ?_⟩
  rw [Real.dist_eq] at hts
  rw [H' s hs t ht (hts.le.trans (min_le_left _ _))]
  have k2 := hts.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ k] at k2
  linarith [abs_nonneg (t - s)]

theorem reparam (h : LG f L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    LG (fun u => f (a + u * (b - a))) (L * (b - a)) := by
  obtain ⟨hL, δ, hδ, H⟩ := h
  have k : 0 ≤ b - a := sub_nonneg.2 hab
  refine ⟨mul_nonneg hL k, δ, hδ, fun s t h0 hst h1 hd => ?_⟩
  have k1 := mul_le_mul_of_nonneg_right hst k
  have k2 := mul_le_of_le_one_left k h1
  have k3 := mul_le_of_le_one_right (sub_nonneg.2 hst) (by linarith : b - a ≤ 1)
  have e := H (a + s * (b - a)) (a + t * (b - a)) (add_nonneg ha (mul_nonneg h0 k)) (by linarith)
    (by linarith) (by linarith)
  refine e.trans ?_
  ring

/-- The way back. -/
theorem rev (h : LG f L) : LG (fun u => f (1 - u)) L := by
  obtain ⟨hL, δ, hδ, H⟩ := h
  refine ⟨hL, δ, hδ, fun s t h0 hst h1 hd => ?_⟩
  have e := H (1 - t) (1 - s) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [dist_comm]
  refine e.trans ?_
  ring

theorem dist_le (h : LG f L) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) :
    dist (f s) (f t) ≤ L * (t - s) := by
  obtain ⟨hL, δ, hδ, H⟩ := h
  have d0 : 0 ≤ t - s := sub_nonneg.2 hst
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / δ)
  have n0 : (0 : ℝ) < n := (div_nonneg d0 hδ.le).trans_lt hn
  rw [div_lt_iff₀ hδ] at hn
  obtain ⟨w, hw⟩ : ∃ w, w = (t - s) / n := ⟨_, rfl⟩
  have wn : w * n = t - s := by rw [hw, div_mul_cancel₀ _ n0.ne']
  have w0 : 0 ≤ w := by
    rw [hw]
    exact div_nonneg d0 n0.le
  have wδ : w ≤ δ := by
    rw [hw, div_le_iff₀ n0]
    linarith
  have k : dist (f (s + ((0 : ℕ) : ℝ) * w)) (f (s + (n : ℝ) * w)) ≤
      ∑ i ∈ Finset.range n, dist (f (s + (i : ℝ) * w)) (f (s + ((i + 1 : ℕ) : ℝ) * w)) :=
    dist_le_range_sum_dist (fun i : ℕ => f (s + (i : ℝ) * w)) n
  have e : ∀ i ∈ Finset.range n,
      dist (f (s + (i : ℝ) * w)) (f (s + ((i + 1 : ℕ) : ℝ) * w)) = L * w := by
    intro i hi
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Finset.mem_range.1 hi)
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have i1 := mul_le_mul_of_nonneg_right hi' w0
    have i2 : ((i + 1 : ℕ) : ℝ) * w = (i : ℝ) * w + w := by
      push_cast
      ring
    have e := H (s + (i : ℝ) * w) (s + ((i + 1 : ℕ) : ℝ) * w)
      (add_nonneg h0 (mul_nonneg i0 w0)) (by linarith) (by linarith) (by linarith)
    refine e.trans ?_
    rw [i2]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_zero,
    zero_mul, add_zero, show s + (n : ℝ) * w = t by linarith] at k
  refine k.trans_eq ?_
  rw [← wn]
  ring

/-- A point of a local geodesic is the midpoint of the points shortly before and after it. -/
theorem mid {δ t η : ℝ} (H : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → t - s ≤ δ →
    dist (f s) (f t) = L * (t - s)) (h0 : 0 < η) (h1 : η ≤ t) (h2 : η ≤ 1 - t) (h3 : 2 * η ≤ δ) :
    dist (f (t - η)) (f (t + η)) = L * (2 * η) ∧
      At (1 / 2) (f (t - η)) (f (t + η)) (f t) := by
  have e1 := H (t - η) (t + η) (by linarith) (by linarith) (by linarith) (by linarith)
  have e2 := H (t - η) t (by linarith) (by linarith) (by linarith) (by linarith)
  have e3 := H t (t + η) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨e1.trans (by ring), ?_, ?_⟩
  · rw [e1, e2]
    ring
  · rw [e1, e3]
    ring

/-- Two local geodesics with the same points have the same speed. -/
theorem speed_unique (hf : LG f L) (hg : LG g L') (h : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t) :
    L = L' := by
  obtain ⟨-, δ, hδ, H⟩ := hf
  obtain ⟨-, δ', hδ', H'⟩ := hg
  obtain ⟨η, h0, h1, h2, h3, -⟩ := exists_le_four hδ hδ' one_pos one_pos
  have e1 := H 0 η le_rfl h0.le h3 (by linarith)
  have e2 := H' 0 η le_rfl h0.le h3 (by linarith)
  rw [h 0 ⟨le_rfl, zero_le_one⟩, h η ⟨h0.le, h3⟩, e2, sub_zero] at e1
  exact (mul_right_cancel₀ h0.ne' e1).symm

end LG

namespace Loc

variable {r : ℝ} {f g : ℝ → Y} {L L' : ℝ}

/-- The distance of two local geodesics that stay close to each other is convex. -/
theorem conv (h : Loc Y r) (hf : LG f L) (hg : LG g L')
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, dist (f t) (g t) < r / 2) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      dist (f t) (g t) ≤ (1 - t) * dist (f 0) (g 0) + t * dist (f 1) (g 1) := by
  have cf := hf.continuousOn
  have cg := hg.continuousOn
  obtain ⟨hL, δ, hδ, H⟩ := hf
  obtain ⟨hL', δ', hδ', H'⟩ := hg
  have hr := h.pos
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t =>
    dist (f t) (g t) - ((1 - t) * dist (f 0) (g 0) + t * dist (f 1) (g 1)) := ⟨_, rfl⟩
  have eφ : ∀ t, φ t =
      dist (f t) (g t) - ((1 - t) * dist (f 0) (g 0) + t * dist (f 1) (g 1)) := fun t => by
    rw [hφ]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ 0 := by
    refine midpoint_max_principle ?_ ?_ ?_ ?_
    · have c1 : Continuous fun t : ℝ => (1 - t) * dist (f 0) (g 0) + t * dist (f 1) (g 1) := by
        fun_prop
      have c0 : ContinuousOn (fun t => dist (f t) (g t)) (Icc 0 1) :=
        continuous_dist.comp_continuousOn (cf.prodMk cg)
      rw [hφ]
      exact c0.sub c1.continuousOn
    · rw [eφ]
      exact le_of_eq (by ring)
    · rw [eφ]
      exact le_of_eq (by ring)
    intro t ht
    obtain ⟨d, hd, d1, d2⟩ := exists_le_two hδ hδ'
    obtain ⟨e, he, He⟩ := exists_small (add_nonneg hL hL') (by linarith : 0 < r / 4)
    obtain ⟨η, h0, h1, h2, h3, h4⟩ :=
      exists_le_four ht.1 (sub_pos.2 ht.2) (half_pos hd) (half_pos he)
    refine ⟨η, h0, h1, h2, ?_⟩
    have s := He (2 * η) (by linarith)
    have s1 := mul_nonneg hL (by linarith : 0 ≤ 2 * η)
    have s2 := mul_nonneg hL' (by linarith : 0 ≤ 2 * η)
    have s3 : (L + L') * (2 * η) = L * (2 * η) + L' * (2 * η) := by ring
    obtain ⟨m1, m2⟩ := LG.mid H h0 h1 h2 (by linarith)
    obtain ⟨m1', m2'⟩ := LG.mid H' h0 h1 h2 (by linarith)
    have c1 := hc (t - η) ⟨by linarith, by linarith⟩
    have c2 := hc (t + η) ⟨by linarith, by linarith⟩
    have b := h.busemann ⟨by norm_num, by norm_num⟩ m2 m2' (by linarith)
      (by linarith [dist_triangle (f (t - η)) (f (t + η)) (g (t + η))]) (by linarith)
      (by linarith) (by linarith)
    rw [eφ, eφ, eφ]
    linarith
  intro t ht
  have k := key t ht
  rw [eφ] at k
  linarith

/-- Two local geodesics with the same ends that stay close to each other are equal. -/
theorem eq_of_close (h : Loc Y r) (hf : LG f L) (hg : LG g L')
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, dist (f t) (g t) < r / 2) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = g t := by
  intro t ht
  have k := h.conv hf hg hc t ht
  rw [h0, h1, dist_self, dist_self, mul_zero, mul_zero, add_zero] at k
  exact dist_le_zero.1 k

/-- Points at distance less than `r` are joined by a geodesic. -/
theorem short (h : Loc Y r) {x y : Y} (hd : dist x y < r) : ∃ g : ℝ → Y, g 0 = x ∧ g 1 = y ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → dist (g s) (g t) = dist x y * (t - s) := by
  have ex : ∀ t : ℝ, ∃ m, t ∈ Icc (0 : ℝ) 1 → At t x y m := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨m, hm⟩ := h.seg x y hd t ht
      exact ⟨m, fun _ => hm⟩
    · exact ⟨x, fun k => absurd k ht⟩
  choose g hg using ex
  refine ⟨g, ?_, ?_, fun s t h0 hst h1 => ?_⟩
  · have k := (hg 0 ⟨le_rfl, zero_le_one⟩).1
    rw [zero_mul] at k
    exact (dist_eq_zero.1 k).symm
  · have k := (hg 1 ⟨zero_le_one, le_rfl⟩).2
    rw [sub_self, zero_mul] at k
    exact dist_eq_zero.1 k
  · rcases eq_or_lt_of_le (h0.trans hst) with e | e
    · have e' : s = t := le_antisymm hst (by linarith)
      rw [e', dist_self, sub_self, mul_zero]
    have t0 : t ≠ 0 := e.ne'
    have Ht := hg t ⟨e.le, h1⟩
    have Hs := hg s ⟨h0, hst.trans h1⟩
    have q : s / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h0 e.le, (div_le_one e).2 hst⟩
    have dt : dist x (g t) < r := by
      rw [Ht.1]
      exact (mul_le_of_le_one_left dist_nonneg h1).trans_lt hd
    obtain ⟨n, n1, n2⟩ := h.seg x (g t) dt _ q
    have st : s / t * t = s := div_mul_cancel₀ _ t0
    rw [Ht.1] at n1 n2
    have c1 : dist x n = s * dist x y := by
      rw [n1]
      linear_combination dist x y * st
    have c2 : dist n (g t) = (t - s) * dist x y := by
      rw [n2]
      linear_combination -dist x y * st
    have c3 : dist n y = (1 - s) * dist x y :=
      le_antisymm (by linarith [dist_triangle n (g t) y, Ht.2]) (by linarith [dist_triangle x n y])
    rw [h.uniq ⟨h0, hst.trans h1⟩ hd Hs ⟨c1, c3⟩, c2]
    ring

/-- A local geodesic is a geodesic on every piece of length at most `r / 8`. -/
theorem unif (h : Loc Y r) (hf : LG f L) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1)
    (hL : L * (t - s) ≤ r / 8) : dist (f s) (f t) = L * (t - s) := by
  have hr := h.pos
  have k := hf.dist_le h0 hst h1
  obtain ⟨g, g0, g1, Hg⟩ := h.short (k.trans_lt (by linarith))
  have F := hf.reparam h0 hst h1
  obtain ⟨F', eF⟩ : ∃ F' : ℝ → Y, F' = fun u => f (s + u * (t - s)) := ⟨_, rfl⟩
  rw [← eF] at F
  have F0 : F' 0 = f s := by
    rw [eF]
    simp
  have F1 : F' 1 = f t := by
    rw [eF]
    simp
  have G : LG g (dist (f s) (f t)) := LG.of_forall dist_nonneg Hg
  have cl : ∀ u ∈ Icc (0 : ℝ) 1, dist (F' u) (g u) < r / 2 := by
    intro u hu
    have a1 := F.dist_le le_rfl hu.1 hu.2
    have a2 := G.dist_le le_rfl hu.1 hu.2
    rw [F0, sub_zero] at a1
    rw [g0, sub_zero] at a2
    have b1 := mul_le_of_le_one_right F.1 hu.2
    have b2 := mul_le_of_le_one_right G.1 hu.2
    linarith [dist_triangle_left (F' u) (g u) (f s)]
  exact G.speed_unique F fun u hu =>
    (h.eq_of_close F G cl (F0.trans g0.symm) (F1.trans g1.symm) u hu).symm

/-- A crude bound for the speed of a local geodesic close to another one. -/
theorem speed (h : Loc Y r) (hf : LG f L) (hg : LG g L')
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, dist (f t) (g t) ≤ r / 32) : L' ≤ max (r / 8) (2 * L) := by
  have hr := h.pos
  by_contra hn
  rw [not_le, max_lt_iff] at hn
  obtain ⟨n1, n2⟩ := hn
  have L0 : 0 < L' := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = r / 8 / L' := ⟨_, rfl⟩
  have e : L' * w = r / 8 := by rw [hw, mul_div_cancel₀ _ L0.ne']
  have w0 : 0 < w := by
    rw [hw]
    exact div_pos (by linarith) L0
  have w1 : w ≤ 1 := by
    rw [hw]
    exact (div_le_one L0).2 n1.le
  have k1 := h.unif hg le_rfl w0.le w1 (by rw [sub_zero, e])
  have k2 := hf.dist_le le_rfl w0.le w1
  rw [sub_zero] at k1 k2
  have k3 := hc 0 ⟨le_rfl, zero_le_one⟩
  have k4 := hc w ⟨w0.le, w1⟩
  have k5 := mul_lt_mul_of_pos_right n2 w0
  rw [dist_comm] at k3
  linarith [dist_triangle4 (g 0) (f 0) (f w) (g w)]

/-- Two local geodesics that meet with a common segment around the end of the first one form a local
geodesic together. -/
theorem glue (h : Loc Y r) (hf : LG f L) (hg : LG g L) (e : f 1 = g 0) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1) (hL : L * δ ≤ r / 8) (hd : dist (f (1 - δ)) (g δ) = 2 * L * δ) :
    LG (fun t => if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)) (2 * L) := by
  have L0 := hf.1
  refine ⟨by linarith, δ / 2, half_pos h0, fun s t s0 hst t1 k => ?_⟩
  try beta_reduce
  by_cases ht : t ≤ 1 / 2
  · rw [if_pos (hst.trans ht), if_pos ht]
    have k2 := mul_le_mul_of_nonneg_left (by linarith : 2 * t - 2 * s ≤ δ) L0
    rw [h.unif hf (by linarith) (by linarith) (by linarith) (by linarith)]
    ring
  · rw [not_le] at ht
    rw [if_neg (not_le.2 ht)]
    by_cases hs : s ≤ 1 / 2
    · rw [if_pos hs]
      have a1 := hf.dist_le (by linarith : 0 ≤ 2 * s) (by linarith) le_rfl
      have a2 := hg.dist_le le_rfl (by linarith : 0 ≤ 2 * t - 1) (by linarith)
      have a3 := hf.dist_le (by linarith : 0 ≤ 1 - δ) (by linarith : 1 - δ ≤ 2 * s) (by linarith)
      have a4 := hg.dist_le (by linarith : 0 ≤ 2 * t - 1) (by linarith : 2 * t - 1 ≤ δ) h1
      rw [e] at a1
      refine le_antisymm ?_ ?_
      · linarith [dist_triangle (f (2 * s)) (g 0) (g (2 * t - 1))]
      · linarith [dist_triangle4 (f (1 - δ)) (f (2 * s)) (g (2 * t - 1)) (g δ)]
    · rw [if_neg hs]
      rw [not_le] at hs
      have k2 := mul_le_mul_of_nonneg_left (by linarith : 2 * t - 1 - (2 * s - 1) ≤ δ) L0
      rw [h.unif hg (by linarith) (by linarith) (by linarith) (by linarith)]
      ring

/-- **The ends of a local geodesic can be moved.** -/
theorem near [CompleteSpace Y] (h : Loc Y r) (n : ℕ) : ∀ (f : ℝ → Y) (L : ℝ), LG f L →
    L ≤ 2 ^ n * (r / 8) → ∀ p q : Y, dist (f 0) p ≤ r / 32 → dist (f 1) q ≤ r / 32 →
      ∃ (g : ℝ → Y) (L' : ℝ), LG g L' ∧ g 0 = p ∧ g 1 = q ∧
        ∀ t ∈ Icc (0 : ℝ) 1, dist (f t) (g t) ≤ r / 32 := by
  have hr := h.pos
  induction n with
  | zero =>
    intro f L hf hL p q hp hq
    rw [pow_zero, one_mul] at hL
    have a := hf.dist_le le_rfl zero_le_one le_rfl
    rw [sub_zero, mul_one] at a
    have b : dist p q ≤ 3 * r / 16 := by
      have := dist_triangle4 p (f 0) (f 1) q
      rw [dist_comm p (f 0)] at this
      linarith
    obtain ⟨g, g0, g1, Hg⟩ := h.short (x := p) (y := q) (by linarith)
    have G : LG g (dist p q) := LG.of_forall dist_nonneg Hg
    refine ⟨g, _, G, g0, g1, fun t ht => ?_⟩
    have cl : ∀ t ∈ Icc (0 : ℝ) 1, dist (f t) (g t) < r / 2 := by
      intro t ht
      have a1 := hf.dist_le le_rfl ht.1 ht.2
      have a2 := G.dist_le le_rfl ht.1 ht.2
      rw [sub_zero] at a1 a2
      rw [g0] at a2
      have b1 := mul_le_of_le_one_right hf.1 ht.2
      have b2 := mul_le_of_le_one_right G.1 ht.2
      have c := dist_triangle4 (f t) (f 0) p (g t)
      rw [dist_comm (f t) (f 0)] at c
      linarith
    have k := h.conv hf G cl t ht
    rw [g0, g1] at k
    have k1 := mul_le_mul_of_nonneg_left hp (sub_nonneg.2 ht.2)
    have k2 := mul_le_mul_of_nonneg_left hq ht.1
    linarith
  | succ n ih =>
    intro f L hf hL p q hp hq
    have L0 := hf.1
    -- the two halves
    obtain ⟨f₁, e₁⟩ : ∃ f₁ : ℝ → Y, f₁ = fun u => f (0 + u * (1 / 2 - 0)) := ⟨_, rfl⟩
    obtain ⟨f₂, e₂⟩ : ∃ f₂ : ℝ → Y, f₂ = fun u => f (1 / 2 + u * (1 - 1 / 2)) := ⟨_, rfl⟩
    have F₁ : LG f₁ (L / 2) := by
      have k := hf.reparam (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [← e₁, show L * (1 / 2 - 0) = L / 2 by ring] at k
      exact k
    have F₂ : LG f₂ (L / 2) := by
      have k := hf.reparam (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl
      rw [← e₂, show L * (1 - 1 / 2) = L / 2 by ring] at k
      exact k
    have v₁ : ∀ u, f₁ u = f (u / 2) := fun u => by
      rw [e₁]
      exact congrArg f (by ring)
    have v₂ : ∀ u, f₂ u = f ((1 + u) / 2) := fun u => by
      rw [e₂]
      exact congrArg f (by ring)
    have hL2 : L / 2 ≤ 2 ^ n * (r / 8) := by
      rw [pow_succ] at hL
      linarith
    have IH₁ : ∀ m : Y, ∃ (g : ℝ → Y) (l : ℝ), dist (f (1 / 2)) m ≤ r / 32 →
        LG g l ∧ g 0 = p ∧ g 1 = m ∧ ∀ t ∈ Icc (0 : ℝ) 1, dist (f₁ t) (g t) ≤ r / 32 := by
      intro m
      by_cases hm : dist (f (1 / 2)) m ≤ r / 32
      · obtain ⟨g, l, a⟩ := ih f₁ (L / 2) F₁ hL2 p m (by rw [v₁, zero_div]; exact hp)
          (by rw [v₁]; exact hm)
        exact ⟨g, l, fun _ => a⟩
      · exact ⟨fun _ => p, 0, fun k => absurd k hm⟩
    have IH₂ : ∀ m : Y, ∃ (g : ℝ → Y) (l : ℝ), dist (f (1 / 2)) m ≤ r / 32 →
        LG g l ∧ g 0 = m ∧ g 1 = q ∧ ∀ t ∈ Icc (0 : ℝ) 1, dist (f₂ t) (g t) ≤ r / 32 := by
      intro m
      by_cases hm : dist (f (1 / 2)) m ≤ r / 32
      · obtain ⟨g, l, a⟩ := ih f₂ (L / 2) F₂ hL2 m q (by rw [v₂, add_zero]; exact hm)
          (by rw [v₂, show ((1 : ℝ) + 1) / 2 = 1 by norm_num]; exact hq)
        exact ⟨g, l, fun _ => a⟩
      · exact ⟨fun _ => p, 0, fun k => absurd k hm⟩
    choose G₁ l₁ H₁ using IH₁
    choose G₂ l₂ H₂ using IH₂
    -- a small number
    obtain ⟨M, hM⟩ : ∃ M, M = max (r / 8) L := ⟨_, rfl⟩
    have ML : L ≤ M := by
      rw [hM]
      exact le_max_right _ _
    have M0 : 0 ≤ M := L0.trans ML
    obtain ⟨η, hη, Hη⟩ := exists_small M0 (by linarith : 0 < r / 8)
    obtain ⟨δ, δ0, δ1, δ2⟩ := exists_le_two hη (by norm_num : (0 : ℝ) < 1 / 2)
    have Mδ : M * δ ≤ r / 8 := Hη δ δ1
    have Lδ : L * δ ≤ r / 8 := (mul_le_mul_of_nonneg_right ML δ0.le).trans Mδ
    have Lδ0 : 0 ≤ L * δ := mul_nonneg L0 δ0.le
    have i₁ : (1 - δ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have i₂ : δ ∈ Icc (0 : ℝ) 1 := ⟨δ0.le, by linarith⟩
    have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    -- the segment around the point in the middle
    have D : dist (f₁ (1 - δ)) (f₂ δ) = L * δ := by
      rw [v₁, v₂, h.unif hf (by linarith) (by linarith) (by linarith) (by linarith)]
      ring
    have A : At (1 / 2) (f₁ (1 - δ)) (f₂ δ) (f (1 / 2)) := by
      constructor
      · rw [D, v₁, h.unif hf (by linarith) (by linarith) (by linarith) (by linarith)]
        ring
      · rw [D, v₂, h.unif hf (by linarith) (by linarith) (by linarith) (by linarith)]
        ring
    have ex : ∀ m : Y, ∃ c : Y, dist (f (1 / 2)) m ≤ r / 32 →
        At (1 / 2) (G₁ m (1 - δ)) (G₂ m δ) c := by
      intro m
      by_cases hm : dist (f (1 / 2)) m ≤ r / 32
      · have k1 := (H₁ m hm).2.2.2 _ i₁
        have k2 := (H₂ m hm).2.2.2 _ i₂
        rw [dist_comm] at k1
        obtain ⟨c, hc⟩ := h.seg (G₁ m (1 - δ)) (G₂ m δ)
          (by linarith [dist_triangle4 (G₁ m (1 - δ)) (f₁ (1 - δ)) (f₂ δ) (G₂ m δ)]) _ half
        exact ⟨c, fun _ => hc⟩
      · exact ⟨p, fun k => absurd k hm⟩
    choose Φ HΦ using ex
    obtain ⟨K, hK⟩ : ∃ K : Set Y, K = {m | dist (f (1 / 2)) m ≤ r / 32} := ⟨_, rfl⟩
    have mK : ∀ m, m ∈ K ↔ dist (f (1 / 2)) m ≤ r / 32 := fun m => by
      subst hK
      exact Iff.rfl
    have maps : MapsTo Φ K K := by
      intro m hm
      rw [mK] at hm ⊢
      have k1 := (H₁ m hm).2.2.2 _ i₁
      have k2 := (H₂ m hm).2.2.2 _ i₂
      have k1' := k1
      rw [dist_comm] at k1'
      have b := h.busemann half A (HΦ m hm) (by linarith)
        (by linarith [dist_triangle (f₁ (1 - δ)) (f₂ δ) (G₂ m δ)])
        (by linarith [dist_triangle4 (G₁ m (1 - δ)) (f₁ (1 - δ)) (f₂ δ) (G₂ m δ)])
        (by linarith) (by linarith)
      linarith
    have contr : ∀ m ∈ K, ∀ m' ∈ K, dist (Φ m) (Φ m') ≤ (1 - δ) * dist m m' := by
      intro m hm m' hm'
      rw [mK] at hm hm'
      obtain ⟨a1, a2, a3, a4⟩ := H₁ m hm
      obtain ⟨b1, b2, b3, b4⟩ := H₁ m' hm'
      obtain ⟨c1, c2, c3, c4⟩ := H₂ m hm
      obtain ⟨d1, d2, d3, d4⟩ := H₂ m' hm'
      have k1 := h.conv a1 b1 (fun t ht => by
        linarith [dist_triangle_left (G₁ m t) (G₁ m' t) (f₁ t), a4 t ht, b4 t ht]) _ i₁
      have k2 := h.conv c1 d1 (fun t ht => by
        linarith [dist_triangle_left (G₂ m t) (G₂ m' t) (f₂ t), c4 t ht, d4 t ht]) _ i₂
      rw [a2, b2, a3, b3, dist_self] at k1
      rw [c2, d2, c3, d3, dist_self] at k2
      have mm : dist m m' ≤ r / 16 := by linarith [dist_triangle_left m m' (f (1 / 2))]
      have mm' := mul_le_of_le_one_left (dist_nonneg (x := m) (y := m')) i₁.2
      have u1 := a4 _ i₁
      have u2 := c4 _ i₂
      have u3 := b4 _ i₁
      have u4 := d4 _ i₂
      rw [dist_comm] at u1 u3
      have b := h.busemann half (HΦ m hm) (HΦ m' hm')
        (by linarith [dist_triangle4 (G₁ m (1 - δ)) (f₁ (1 - δ)) (f₂ δ) (G₂ m δ)])
        (by linarith [dist_triangle4 (G₁ m (1 - δ)) (f₁ (1 - δ)) (f₂ δ) (G₂ m' δ)])
        (by linarith [dist_triangle4 (G₁ m' (1 - δ)) (f₁ (1 - δ)) (f₂ δ) (G₂ m' δ)])
        (by linarith) (by linarith)
      linarith
    have cK : IsComplete K := by
      rw [hK]
      exact (isClosed_le (continuous_const.dist continuous_id) continuous_const).isComplete
    have cw : ContractingWith (NNReal.mk (1 - δ) i₁.1) (maps.restrict Φ K K) := by
      refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => contr x.1 x.2 y.1 y.2⟩
      rw [← NNReal.coe_lt_coe, NNReal.coe_mk, NNReal.coe_one]
      linarith
    have mid : f (1 / 2) ∈ K := (mK _).2 (by rw [dist_self]; linarith)
    obtain ⟨m, hm, fix, -⟩ := cw.exists_fixedPoint' cK maps mid (edist_ne_top _ _)
    have fix' : Φ m = m := fix
    rw [mK] at hm
    obtain ⟨a1, a2, a3, a4⟩ := H₁ m hm
    obtain ⟨c1, c2, c3, c4⟩ := H₂ m hm
    have B := HΦ m hm
    rw [fix'] at B
    have s₁ : l₁ m ≤ M := by
      have k := h.speed F₁ a1 a4
      rwa [mul_div_cancel₀ L two_ne_zero, ← hM] at k
    have s₂ : l₂ m ≤ M := by
      have k := h.speed F₂ c1 c4
      rwa [mul_div_cancel₀ L two_ne_zero, ← hM] at k
    have t₁ : l₁ m * δ ≤ r / 8 := (mul_le_mul_of_nonneg_right s₁ δ0.le).trans Mδ
    have t₂ : l₂ m * δ ≤ r / 8 := (mul_le_mul_of_nonneg_right s₂ δ0.le).trans Mδ
    have w₁ := h.unif a1 i₁.1 i₁.2 le_rfl (by rwa [sub_sub_cancel])
    have w₂ := h.unif c1 le_rfl i₂.1 i₂.2 (by rwa [sub_zero])
    rw [a3, sub_sub_cancel, B.1] at w₁
    rw [c2, sub_zero, B.2] at w₂
    have ll : l₁ m = l₂ m := mul_right_cancel₀ δ0.ne' (by linarith)
    rw [← ll] at c1
    refine ⟨_, _, h.glue a1 c1 (a3.trans c2.symm) δ0 i₂.2 t₁ (by linarith), ?_, ?_, fun t ht => ?_⟩
    · try beta_reduce
      rw [if_pos (by norm_num), mul_zero]
      exact a2
    · try beta_reduce
      rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
      exact c3
    · try beta_reduce
      by_cases k : t ≤ 1 / 2
      · rw [if_pos k]
        have k2 := a4 (2 * t) ⟨by linarith [ht.1], by linarith⟩
        rwa [v₁, mul_div_cancel_left₀ t two_ne_zero] at k2
      · rw [if_neg k]
        rw [not_le] at k
        have k2 := c4 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
        rwa [v₂, show (1 + (2 * t - 1)) / 2 = t by ring] at k2

/-- The same without a bound for the speed. -/
theorem exists_near [CompleteSpace Y] (h : Loc Y r) (hf : LG f L) {p q : Y}
    (hp : dist (f 0) p ≤ r / 32) (hq : dist (f 1) q ≤ r / 32) :
    ∃ (g : ℝ → Y) (L' : ℝ), LG g L' ∧ g 0 = p ∧ g 1 = q ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (f t) (g t) ≤ r / 32 := by
  have hr : 0 < r / 8 := by linarith [h.pos]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / (r / 8)) (one_lt_two : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hr] at hn
  exact h.near n f L hf hn.le p q hp hq

end Loc

end SmoothCAT
