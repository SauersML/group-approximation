import GroupApproximation.SmoothCAT.Statement

/-!
# From local to global in curvature 0, without angles

Let `Y` be a metric space in which small triangles satisfy the inequality of CAT(0). Let `P` be a
set of pairs of points, such that the two points of a pair are joined by a segment that depends
continuously on the pair (`SmallTriangles P`). Then distances between segments are convex, and the
inequality of CAT(0) holds for all triangles that are spanned by pairs in `P`.

* `max_principle`: a function with the right inequality near each point satisfies it globally.
* `SmallTriangles.convex`: if `z t` and `p t` run through two segments, then `d(z t, p t)` is a
  convex function of `t`. Proof: cut the segments `[z t, p t]` for three neighbouring times into
  many short pieces, and add up the inequalities for the small quadrilaterals.
* `SmallTriangles.mid_sq_le`: the inequality of CAT(0) for the midpoint `p` of `x` and `y` and a
  third point `w`. Proof: move `w`, `x` and `y` towards `p` by one small factor `t`. By convexity
  the distances become at most `t` times the old ones, and for the small triangle the inequality is
  known.

This replaces the comparison of angles and Alexandrov's patchwork (Bridson and Haefliger, II.4.9
and II.4.10). The first step is the argument of S. Alexander and R. Bishop, *The Hadamard-Cartan
theorem in locally convex metric spaces*, Enseign. Math. 36 (1990).
-/

open Set

namespace SmoothCAT

/-! ### A maximum principle -/

/-- `g ≤ 0` on an interval, if this is so at the ends, and if inside, `g t` is at most a
combination of two values of `g` on the two sides of `t`, with weights that are exact for the
positive function `w`. -/
theorem max_principle {a b : ℝ} {g w : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (w0 : ∀ t ∈ Icc a b, 0 < w t) (ga : g a ≤ 0) (gb : g b ≤ 0)
    (h : ∀ t ∈ Ioo a b, ∃ s ∈ Icc a b, ∃ u ∈ Icc a b, s < t ∧ ∃ p q : ℝ, 0 < p ∧ 0 ≤ q ∧
      p * w s + q * w u = w t ∧ g t ≤ p * g s + q * g u) : ∀ t ∈ Icc a b, g t ≤ 0 := by
  intro t₁ ht₁
  by_contra h₁
  have h₁ : 0 < g t₁ := not_le.1 h₁
  have hf : ContinuousOn (fun t => g t / w t) (Icc a b) := hg.div hw fun t ht => (w0 t ht).ne'
  obtain ⟨t₂, ht₂, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, ht₁⟩ hf
  obtain ⟨M, hM⟩ : ∃ M, M = g t₂ / w t₂ := ⟨_, rfl⟩
  have le' : ∀ t ∈ Icc a b, g t / w t ≤ M := fun t ht => by
    rw [hM]
    exact hmax ht
  have M0 : 0 < M := (div_pos h₁ (w0 t₁ ht₁)).trans_le (le' t₁ ht₁)
  have hK : IsCompact (Icc a b ∩ (fun t => g t / w t) ⁻¹' Ici M) :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨t₀, ⟨ht₀, hge⟩, hmin⟩ := hK.exists_isLeast ⟨t₂, ht₂, hM.le⟩
  have hge' : M * w t₀ ≤ g t₀ := (le_div_iff₀ (w0 t₀ ht₀)).1 hge
  have le : ∀ t ∈ Icc a b, g t ≤ M * w t := fun t ht => (div_le_iff₀ (w0 t ht)).1 (le' t ht)
  have lt : ∀ t ∈ Icc a b, t < t₀ → g t < M * w t := fun t ht hlt => by
    by_contra hn
    exact absurd (hmin ⟨ht, (le_div_iff₀ (w0 t ht)).2 (not_lt.1 hn)⟩) (not_le.2 hlt)
  have pos : 0 < g t₀ := (mul_pos M0 (w0 t₀ ht₀)).trans_le hge'
  have ne_a : t₀ ≠ a := by
    rintro rfl
    linarith
  have ne_b : t₀ ≠ b := by
    rintro rfl
    linarith
  obtain ⟨s, hs, u, hu, hst, p, q, p0, q0, e, k⟩ :=
    h t₀ ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ne_a), lt_of_le_of_ne ht₀.2 ne_b⟩
  have k1 := mul_lt_mul_of_pos_left (lt s hs hst) p0
  have k2 := mul_le_mul_of_nonneg_left (le u hu) q0
  have k3 : M * w t₀ = p * (M * w s) + q * (M * w u) := by
    rw [← e]
    ring
  linarith

/-! ### Segments -/

variable {Y : Type*} [MetricSpace Y]

/-- `m` divides the distance from `x` to `y` in the ratio `t : 1 - t`. -/
def Divides (t : ℝ) (x m y : Y) : Prop :=
  dist x m = t * dist x y ∧ dist m y = (1 - t) * dist x y

theorem Divides.between {t : ℝ} {x m y : Y} (h : Divides t x m y) : Between x m y := by
  unfold Between
  rw [h.1, h.2]
  ring

theorem Divides.symm {t : ℝ} {x m y : Y} (h : Divides t x m y) : Divides (1 - t) y m x := by
  constructor
  · rw [dist_comm y m, dist_comm y x, h.2]
  · rw [dist_comm m x, dist_comm y x, h.1]
    ring

theorem Divides.half_symm {x m y : Y} (h : Divides (1 / 2) x m y) : Divides (1 / 2) y m x := by
  have k := h.symm
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at k

theorem continuousOn_of_dist {γ : ℝ → Y} {S : Set ℝ} {A : ℝ}
    (h : ∀ s ∈ S, ∀ t ∈ S, dist (γ s) (γ t) = |s - t| * A) : ContinuousOn γ S := by
  have k : LipschitzOnWith (Real.toNNReal A) γ S := LipschitzOnWith.of_dist_le' fun s hs t ht =>
    ((h s hs t ht).trans (by rw [Real.dist_eq, mul_comm])).le
  exact k.continuousOn

theorem continuousOn_dist {f g : ℝ → Y} {S : Set ℝ} (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) : ContinuousOn (fun t => dist (f t) (g t)) S :=
  continuous_dist.comp_continuousOn (hf.prodMk hg)

/-- The inequality of CAT(0) for the midpoints of segments in `S` and for third points in `S`. -/
def MidOn (S : Set Y) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ c ∈ S, ∀ z ∈ S, Divides (1 / 2) x c y →
    dist z c ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4

theorem MidOn.mono {S T : Set Y} (h : MidOn T) (hST : S ⊆ T) : MidOn S :=
  fun x hx y hy c hc z hz => h x (hST hx) y (hST hy) c (hST hc) z (hST hz)

/-- The segment between the midpoints of two sides of a triangle is at most half as long as the
third side. -/
theorem MidOn.half {S : Set Y} (h : MidOn S) {b y z m m' : Y} (hb : b ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hm : m ∈ S) (hm' : m' ∈ S) (h1 : Divides (1 / 2) b m y) (h2 : Divides (1 / 2) b m' z) :
    dist m m' ≤ dist y z / 2 := by
  have k1 := h b hb y hy m hm z hz h1
  have k2 := h b hb z hz m' hm' m hm h2
  rw [dist_comm z m, dist_comm z b, dist_comm z y] at k1
  rw [dist_comm m b, h1.1] at k2
  have k3 : dist m m' ^ 2 ≤ (dist y z / 2) ^ 2 := by nlinarith
  exact (sq_le_sq₀ dist_nonneg (by positivity)).1 k3

/-- The segment between the midpoints of two opposite sides of a quadrilateral. -/
theorem MidOn.quad {S : Set Y} (h : MidOn S) {x y x' y' c c' n : Y} (hx : x ∈ S) (hy : y ∈ S)
    (hx' : x' ∈ S) (hy' : y' ∈ S) (hc : c ∈ S) (hc' : c' ∈ S) (hn : n ∈ S)
    (h1 : Divides (1 / 2) x c y) (h2 : Divides (1 / 2) x' c' y') (h3 : Divides (1 / 2) x n y') :
    dist c c' ≤ (dist x x' + dist y y') / 2 := by
  have k1 := h.half hx hy hy' hc hn h1 h3
  have k2 := h.half hy' hx hx' hn hc' h3.half_symm h2.half_symm
  linarith [dist_triangle c n c']

/-! ### Small triangles -/

/-- `P` is a set of pairs of points that are joined by a segment. The segment depends continuously
on the pair (so there is only one). Near every point all pairs belong to `P`, and small triangles
satisfy the inequality of CAT(0). -/
structure SmallTriangles (P : Y → Y → Prop) : Prop where
  seg : ∀ u v, P u v → ∀ t ∈ Icc (0 : ℝ) 1, ∃ m, Divides t u m v
  left : ∀ u v, P u v → ∀ m, Between u m v → P u m
  near : ∀ u v, P u v → ∀ ε > 0, ∃ δ > 0, ∀ u' v', P u' v' → dist u u' < δ → dist v v' < δ →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ m m', Divides t u m v → Divides t u' m' v' → dist m m' < ε
  small : ∀ y : Y, ∃ ρ > 0, (∀ u ∈ Metric.ball y ρ, ∀ v ∈ Metric.ball y ρ, P u v) ∧
    MidOn (Metric.ball y ρ)

namespace SmallTriangles

variable {P : Y → Y → Prop}

theorem unique (h : SmallTriangles P) {u v m m' : Y} (huv : P u v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : Divides t u m v) (h2 : Divides t u m' v) : m = m' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, k⟩ := h.near u v huv ε hε
  exact (k u v huv (by rwa [dist_self]) (by rwa [dist_self]) t ht m m' h1 h2).le

/-- The segment as a curve. -/
theorem exists_curve (h : SmallTriangles P) {u v : Y} (huv : P u v) :
    ∃ γ : ℝ → Y, γ 0 = u ∧ γ 1 = v ∧ (∀ t ∈ Icc (0 : ℝ) 1, Divides t u (γ t) v) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist u v := by
  haveI : Nonempty Y := ⟨u⟩
  choose! γ hγ using h.seg u v huv
  have h0 : γ 0 = u := by
    have k := (hγ 0 ⟨le_rfl, zero_le_one⟩).1
    rw [zero_mul] at k
    exact (dist_eq_zero.1 k).symm
  have h1 : γ 1 = v := by
    have k := (hγ 1 ⟨zero_le_one, le_rfl⟩).2
    rw [sub_self, zero_mul] at k
    exact dist_eq_zero.1 k
  have main : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      dist (γ s) (γ t) = (t - s) * dist u v := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le ht.1 with h' | h'
    · have : s = 0 := le_antisymm (by linarith) hs.1
      rw [← h', this, dist_self, sub_self, zero_mul]
    have ht' := hγ t ht
    obtain ⟨q, q1, q2⟩ := h.seg u (γ t) (h.left u v huv _ ht'.between) (s / t)
      ⟨div_nonneg hs.1 ht.1, (div_le_one h').2 hst⟩
    have e1 : dist u q = s * dist u v := by
      rw [q1, ht'.1]
      field_simp
    have e2 : dist q (γ t) = (t - s) * dist u v := by
      rw [q2, ht'.1]
      field_simp
    have k1 := dist_triangle q (γ t) v
    have k2 := dist_triangle u q v
    rw [e2, ht'.2] at k1
    rw [e1] at k2
    have e : q = γ s := h.unique huv hs ⟨e1, by linarith⟩ (hγ s hs)
    rw [← e, e2]
  refine ⟨γ, h0, h1, hγ, fun s hs t ht => ?_⟩
  rcases le_total s t with hst | hst
  · rw [main s hs t ht hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  · rw [dist_comm, main t ht s hs hst, abs_of_nonneg (sub_nonneg.2 hst)]

/-- The inequality of `convex` for one time `t₀` and two neighbouring times. -/
theorem convex_aux (h : SmallTriangles P) {z p : ℝ → Y} {A B : ℝ}
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (z s) (z t) = |s - t| * A)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (p s) (p t) = |s - t| * B)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, P (z t) (p t)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ α, 0 < α ∧ t₀ - α ∈ Icc (0 : ℝ) 1 ∧ t₀ + α ∈ Icc (0 : ℝ) 1 ∧
      dist (z t₀) (p t₀) ≤
        (dist (z (t₀ - α)) (p (t₀ - α)) + dist (z (t₀ + α)) (p (t₀ + α))) / 2 := by
  have ht : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2.le⟩
  obtain ⟨σ, σ0, σ1, σd, σi⟩ := h.exists_curve (hP t₀ ht)
  obtain ⟨D, hD⟩ : ∃ D, D = dist (z t₀) (p t₀) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by
    rw [hD]
    exact dist_nonneg
  -- one radius for all points of the segment
  choose ρ ρ0 ρP ρM using h.small
  obtain ⟨ε, ε0, hε⟩ := lebesgue_number_lemma_of_metric (s := σ '' Icc (0 : ℝ) 1)
    (c := fun y => Metric.ball y (ρ y))
    (isCompact_Icc.image_of_continuousOn (continuousOn_of_dist σi))
    (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (ρ0 x)⟩)
  obtain ⟨δ, δ0, hδ⟩ := h.near _ _ (hP t₀ ht) (ε / 8) (by positivity)
  -- the number of pieces
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * D / ε)
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have Npos : 0 < N := Nat.cast_pos.1 N0
  have hN' : 1 / (N : ℝ) * D < ε / 4 := by
    rw [div_lt_iff₀ ε0] at hN
    rw [one_div, inv_mul_lt_iff₀ N0]
    linarith
  -- the two neighbouring times
  obtain ⟨α, α0, α1, α2, α3, α4⟩ : ∃ α, 0 < α ∧ α < t₀ ∧ α < 1 - t₀ ∧ α * A < δ ∧ α * B < δ := by
    obtain ⟨M, hM⟩ : ∃ M, M = |A| + |B| + 1 := ⟨_, rfl⟩
    have M0 : 0 < M := by
      rw [hM]
      positivity
    have h1 := ht₀.1
    have h2 : 0 < 1 - t₀ := sub_pos.2 ht₀.2
    refine ⟨min (min (t₀ / 2) ((1 - t₀) / 2)) (δ / (2 * M)),
      lt_min (lt_min (by linarith) (by linarith)) (by positivity), ?_, ?_, ?_, ?_⟩
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    all_goals
      obtain ⟨β, hβ⟩ : ∃ β, β = min (min (t₀ / 2) ((1 - t₀) / 2)) (δ / (2 * M)) := ⟨_, rfl⟩
      have β0 : 0 < β := by
        rw [hβ]
        exact lt_min (lt_min (by linarith) (by linarith)) (by positivity)
      have β1 : β * (2 * M) ≤ δ := by
        rw [← le_div_iff₀ (by positivity), hβ]
        exact min_le_right _ _
      rw [← hβ]
      have e1 : β * A ≤ β * M := mul_le_mul_of_nonneg_left
        (by rw [hM]; linarith [le_abs_self A, abs_nonneg B]) β0.le
      have e2 : β * B ≤ β * M := mul_le_mul_of_nonneg_left
        (by rw [hM]; linarith [le_abs_self B, abs_nonneg A]) β0.le
      linarith
  have hs : t₀ - α ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : t₀ + α ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨α, α0, hs, hu, ?_⟩
  obtain ⟨a, a0, a1, ad, ai⟩ := h.exists_curve (hP _ hs)
  obtain ⟨b, b0, b1, bd, bi⟩ := h.exists_curve (hP _ hu)
  have abs1 : |t₀ - (t₀ - α)| = α := by
    rw [sub_sub_cancel, abs_of_pos α0]
  have abs2 : |t₀ - (t₀ + α)| = α := by
    have : t₀ - (t₀ + α) = -α := by ring
    rw [this, abs_neg, abs_of_pos α0]
  have abs3 : |t₀ - α - (t₀ + α)| = 2 * α := by
    have : t₀ - α - (t₀ + α) = -(2 * α) := by ring
    rw [this, abs_neg, abs_of_pos (by linarith)]
  have na : ∀ t ∈ Icc (0 : ℝ) 1, dist (σ t) (a t) < ε / 8 := fun t ht' =>
    hδ _ _ (hP _ hs) (by rwa [hz t₀ ht _ hs, abs1]) (by rwa [hp t₀ ht _ hs, abs1]) t ht' _ _
      (σd t ht') (ad t ht')
  have nb : ∀ t ∈ Icc (0 : ℝ) 1, dist (σ t) (b t) < ε / 8 := fun t ht' =>
    hδ _ _ (hP _ hu) (by rwa [hz t₀ ht _ hu, abs2]) (by rwa [hp t₀ ht _ hu, abs2]) t ht' _ _
      (σd t ht') (bd t ht')
  -- the times of the pieces
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, ∀ i, τ i = i / N := ⟨_, fun _ => rfl⟩
  have τ0 : τ 0 = 0 := by rw [hτ, Nat.cast_zero, zero_div]
  have τN : τ N = 1 := by rw [hτ, div_self N0.ne']
  have τI : ∀ i, i ≤ N → τ i ∈ Icc (0 : ℝ) 1 := fun i hi => by
    rw [hτ]
    exact ⟨by positivity, (div_le_one N0).2 (Nat.cast_le.2 hi)⟩
  have τs : ∀ i, |τ i - τ (i + 1)| = 1 / N := fun i => by
    have : τ i - τ (i + 1) = -(1 / N) := by
      rw [hτ, hτ]
      push_cast
      ring
    rw [this, abs_neg, abs_of_pos (by positivity)]
  -- all points that belong to one piece lie in one small ball
  have mem : ∀ i, i ≤ N → ∃ y, Metric.ball (σ (τ i)) ε ⊆ Metric.ball y (ρ y) := fun i hi =>
    hε _ ⟨τ i, τI i hi, rfl⟩
  have ab : ∀ i, i ≤ N → dist (a (τ i)) (b (τ i)) < ε / 4 := fun i hi => by
    linarith [dist_triangle_left (a (τ i)) (b (τ i)) (σ (τ i)), na _ (τI i hi), nb _ (τI i hi)]
  have ex : ∀ i, i ≤ N → ∃ c, Divides (1 / 2) (a (τ i)) c (b (τ i)) ∧ (i = 0 → c = z t₀) ∧
      (i = N → c = p t₀) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h' | h'
    · refine ⟨z t₀, ?_, fun _ => rfl, fun e => absurd (h'.symm.trans e) Npos.ne⟩
      rw [h', τ0, a0, b0]
      constructor
      · rw [dist_comm _ (z t₀), hz _ ht _ hs, hz _ hs _ hu, abs1, abs3]
        ring
      · rw [hz _ ht _ hu, hz _ hs _ hu, abs2, abs3]
        ring
    rcases Nat.lt_or_eq_of_le hi with h'' | h''
    · obtain ⟨y, hy⟩ := mem i hi
      obtain ⟨c, hc⟩ := h.seg _ _ (ρP y (a (τ i))
        (hy (by rw [Metric.mem_ball, dist_comm]; linarith [na _ (τI i hi)])) (b (τ i))
        (hy (by rw [Metric.mem_ball, dist_comm]; linarith [nb _ (τI i hi)]))) (1 / 2)
        ⟨by norm_num, by norm_num⟩
      exact ⟨c, hc, fun e => absurd e h'.ne', fun e => absurd e h''.ne⟩
    · refine ⟨p t₀, ?_, fun e => absurd e h'.ne', fun _ => rfl⟩
      rw [h'', τN, a1, b1]
      constructor
      · rw [dist_comm _ (p t₀), hp _ ht _ hs, hp _ hs _ hu, abs1, abs3]
        ring
      · rw [hp _ ht _ hu, hp _ hs _ hu, abs2, abs3]
        ring
  haveI : Nonempty Y := ⟨z t₀⟩
  choose! c c1 c2 c3 using ex
  have step : ∀ i, i < N → dist (c i) (c (i + 1)) ≤ 1 / N *
      ((dist (z (t₀ - α)) (p (t₀ - α)) + dist (z (t₀ + α)) (p (t₀ + α))) / 2) := by
    intro i hi
    have hi1 := hi.le
    have hi2 : i + 1 ≤ N := hi
    obtain ⟨y, hy⟩ := mem i hi1
    have d0 : dist (σ (τ i)) (σ (τ (i + 1))) < ε / 4 := by
      rwa [σi _ (τI i hi1) _ (τI _ hi2), τs, ← hD]
    have d1 := na _ (τI i hi1)
    have d2 := nb _ (τI i hi1)
    have d3 := na _ (τI _ hi2)
    have d4 := nb _ (τI _ hi2)
    have m1 : dist (a (τ i)) (σ (τ i)) < ε := by
      rw [dist_comm]
      linarith
    have m2 : dist (b (τ i)) (σ (τ i)) < ε := by
      rw [dist_comm]
      linarith
    have m3 : dist (σ (τ i)) (a (τ (i + 1))) < 3 * ε / 8 := by
      linarith [dist_triangle (σ (τ i)) (σ (τ (i + 1))) (a (τ (i + 1)))]
    have m4 : dist (σ (τ i)) (b (τ (i + 1))) < 3 * ε / 8 := by
      linarith [dist_triangle (σ (τ i)) (σ (τ (i + 1))) (b (τ (i + 1)))]
    have m5 : dist (σ (τ i)) (c i) < ε := by
      linarith [dist_triangle (σ (τ i)) (a (τ i)) (c i), (c1 i hi1).1, ab i hi1]
    have m6 : dist (σ (τ i)) (c (i + 1)) < ε := by
      linarith [dist_triangle (σ (τ i)) (a (τ (i + 1))) (c (i + 1)), (c1 _ hi2).1, ab _ hi2]
    have M1 := hy (Metric.mem_ball.2 m1)
    have M2 := hy (Metric.mem_ball.2 m2)
    have M3 := hy (Metric.mem_ball'.2 (m3.trans (by linarith)))
    have M4 := hy (Metric.mem_ball'.2 (m4.trans (by linarith)))
    have M5 := hy (Metric.mem_ball'.2 m5)
    have M6 := hy (Metric.mem_ball'.2 m6)
    obtain ⟨n, hn⟩ := h.seg _ _ (ρP y _ M1 _ M4) (1 / 2) ⟨by norm_num, by norm_num⟩
    have m7 : dist (σ (τ i)) n < ε := by
      linarith [dist_triangle (σ (τ i)) (a (τ i)) n, hn.1,
        dist_triangle_left (a (τ i)) (b (τ (i + 1))) (σ (τ i))]
    have k := (ρM y).quad M1 M2 M3 M4 M5 M6 (hy (Metric.mem_ball'.2 m7)) (c1 i hi1) (c1 _ hi2) hn
    rw [ai _ (τI i hi1) _ (τI _ hi2), bi _ (τI i hi1) _ (τI _ hi2), τs] at k
    refine k.trans (le_of_eq ?_)
    ring
  have sum := dist_le_range_sum_dist c N
  rw [c2 0 Npos.le rfl, c3 N le_rfl rfl] at sum
  refine sum.trans ((Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel N0.ne', one_mul]

/-- **Distances between two segments are convex.** -/
theorem convex (h : SmallTriangles P) {z p : ℝ → Y} {A B : ℝ}
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (z s) (z t) = |s - t| * A)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (p s) (p t) = |s - t| * B)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, P (z t) (p t)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (z t) (p t) ≤ (1 - t) * dist (z 0) (p 0) + t * dist (z 1) (p 1) := by
  have key := max_principle (a := 0) (b := 1)
    (g := fun t => dist (z t) (p t) - ((1 - t) * dist (z 0) (p 0) + t * dist (z 1) (p 1)))
    (w := fun _ => 1)
    ((continuousOn_dist (continuousOn_of_dist hz) (continuousOn_of_dist hp)).sub
      (Continuous.continuousOn (by fun_prop))) continuousOn_const (fun _ _ => one_pos)
    (by simp) (by simp) (fun t₀ ht₀ => by
      obtain ⟨α, α0, hs, hu, k⟩ := h.convex_aux hz hp hP ht₀
      refine ⟨t₀ - α, hs, t₀ + α, hu, by linarith, 1 / 2, 1 / 2, by norm_num, by norm_num,
        by norm_num, ?_⟩
      linarith) t ht
  linarith

/-- **The inequality of CAT(0) for large triangles.** Here `p` is the midpoint of `x` and `y`, and
`w` is the third point. The points of the segment from `p` to `w` and the points of the segments
from `p` to `x` and to `y` have to form pairs in `P`. -/
theorem mid_sq_le (h : SmallTriangles P) {x y p w : Y} (hp : Divides (1 / 2) x p y) (h1 : P p w)
    (h2 : P p x) (h3 : P p y) (h4 : ∀ m n, Between p m w → Between p n x → P m n)
    (h5 : ∀ m n, Between p m w → Between p n y → P m n) :
    dist w p ^ 2 ≤ dist w x ^ 2 / 2 + dist w y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  obtain ⟨γ, γ0, γ1, γd, γi⟩ := h.exists_curve h1
  obtain ⟨a, a0, a1, ad, ai⟩ := h.exists_curve h2
  obtain ⟨b, b0, b1, bd, bi⟩ := h.exists_curve h3
  obtain ⟨ρ, ρ0, -, ρM⟩ := h.small p
  -- one small factor
  obtain ⟨t, t0, t1, t2, t3, t4⟩ : ∃ t, 0 < t ∧ t ≤ 1 ∧ t * dist p w < ρ ∧ t * dist p x < ρ ∧
      t * dist p y < ρ := by
    obtain ⟨M, hM⟩ : ∃ M, M = dist p w + dist p x + dist p y + 1 := ⟨_, rfl⟩
    have n1 : 0 ≤ dist p w := dist_nonneg
    have n2 : 0 ≤ dist p x := dist_nonneg
    have n3 : 0 ≤ dist p y := dist_nonneg
    have M0 : 0 < M := by linarith
    obtain ⟨t, ht⟩ : ∃ t, t = min 1 (ρ / (2 * M)) := ⟨_, rfl⟩
    have t0 : 0 < t := by
      rw [ht]
      positivity
    have t1 : t * (2 * M) ≤ ρ := by
      rw [← le_div_iff₀ (by positivity), ht]
      exact min_le_right _ _
    refine ⟨t, t0, by rw [ht]; exact min_le_left _ _, ?_, ?_, ?_⟩
    · have e := mul_le_mul_of_nonneg_left (show dist p w ≤ M by linarith) t0.le
      linarith
    · have e := mul_le_mul_of_nonneg_left (show dist p x ≤ M by linarith) t0.le
      linarith
    · have e := mul_le_mul_of_nonneg_left (show dist p y ≤ M by linarith) t0.le
      linarith
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, t1⟩
  have k1 := h.convex γi ai (fun s hs => h4 _ _ (γd s hs).between (ad s hs).between) ht
  have k2 := h.convex γi bi (fun s hs => h5 _ _ (γd s hs).between (bd s hs).between) ht
  rw [γ0, a0, γ1, a1, dist_self, mul_zero, zero_add] at k1
  rw [γ0, b0, γ1, b1, dist_self, mul_zero, zero_add] at k2
  have e1 : dist p x = dist x y / 2 := by
    rw [dist_comm p x, hp.1]
    ring
  have e2 : dist p y = dist x y / 2 := by
    rw [hp.2]
    ring
  have ea := ad t ht
  have eb := bd t ht
  have e3 : dist (a t) p = t * dist x y / 2 := by
    rw [dist_comm (a t) p, ea.1, e1]
    ring
  have e4 : dist p (b t) = t * dist x y / 2 := by
    rw [eb.1, e2]
    ring
  have e5 : dist (a t) (b t) = t * dist x y := by
    have l1 := dist_triangle (a t) p (b t)
    have l2 := dist_triangle4 x (a t) (b t) y
    rw [dist_comm x (a t), ea.2, eb.2, e1, e2] at l2
    linarith
  have mid : Divides (1 / 2) (a t) p (b t) :=
    ⟨by rw [e3, e5]; ring, by rw [e4, e5]; ring⟩
  have k := ρM (a t) (Metric.mem_ball'.2 (by rwa [ea.1])) (b t) (Metric.mem_ball'.2 (by rwa [eb.1]))
    p (Metric.mem_ball_self ρ0) (γ t) (Metric.mem_ball'.2 (by rwa [(γd t ht).1])) mid
  rw [dist_comm (γ t) p, (γd t ht).1, e5] at k
  have s1 := pow_le_pow_left₀ dist_nonneg k1 2
  have s2 := pow_le_pow_left₀ dist_nonneg k2 2
  have s3 : t ^ 2 * dist w p ^ 2 ≤
      t ^ 2 * (dist w x ^ 2 / 2 + dist w y ^ 2 / 2 - dist x y ^ 2 / 4) := by
    rw [dist_comm w p]
    nlinarith
  exact le_of_mul_le_mul_left s3 (by positivity)

end SmallTriangles

end SmoothCAT
