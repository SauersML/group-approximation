import GroupApproximation.SmoothCAT.Hadamard

/-!
# Hadamard spaces with Euclidean tangent spaces

A CAT(0) space may branch, and then averaging arguments fail. What is needed is that the space
looks like a Euclidean space near each of its points, `HasEuclideanTangent b`. A Riemannian
manifold has this property at every point.

The main result, `IsHadamard.exists_tangent_vectors`: if `b` is the barycentre of finitely many
weighted points `y i`, then there are vectors `w i` in a Euclidean space with weighted sum `0`, with
`|w i| = d(y i, b)` and `|w i - w j| ≤ d(y i, y j)`. The proof takes a limit of rescaled points on the
segments from `b` to the `y i`. (Remark, not used and not proved here: for a Hadamard manifold these
are the vectors `exp_b⁻¹ (y i)`.)
-/

open scoped BigOperators
open Filter Topology

namespace SmoothCAT

variable {Y : Type*} [MetricSpace Y]

/-- `φ` is a chart of `Y` at `b` with values in the Euclidean space `V` that preserves distances up
to errors which are small compared with the distance from `b`. -/
structure IsInfinitesimalChart {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Y) (φ : Y → V) : Prop where
  map_base : φ b = 0
  almost_isometric : ∀ ε > 0, ∃ δ > 0, ∀ u v : Y, dist b u < δ → dist b v < δ →
    |‖φ u - φ v‖ - dist u v| ≤ ε * max (dist b u) (dist b v)
  onto : ∀ v : V, ∃ c : ℝ → Y, (∀ᶠ s in 𝓝[>] (0 : ℝ), dist b (c s) ≤ (‖v‖ + 1) * s) ∧
    Tendsto (fun s => s⁻¹ • φ (c s)) (𝓝[>] (0 : ℝ)) (𝓝 v)

/-- Near `b` the space `Y` looks like a Euclidean space of finite dimension. -/
def HasEuclideanTangent (b : Y) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (φ : Y → V), IsInfinitesimalChart b φ

/-- After rescaling by `1 / r n` with `r n → 0`, an infinitesimal chart is an isometry in the
limit, for points at distance at most `C * r n` from `b`. -/
theorem IsInfinitesimalChart.tendsto_error {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {b : Y} {φ : Y → V} (h : IsInfinitesimalChart b φ) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) {C : ℝ} {u v : ℕ → Y}
    (hu : ∀ᶠ n in atTop, dist b (u n) ≤ C * r n) (hv : ∀ᶠ n in atTop, dist b (v n) ≤ C * r n) :
    Tendsto (fun n => ‖(r n)⁻¹ • φ (u n) - (r n)⁻¹ • φ (v n)‖ - dist (u n) (v n) / r n)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨δ, hδ, H⟩ := h.almost_isometric (ε / (2 * (|C| + 1))) (by positivity)
  have small : ∀ᶠ n in atTop, r n < δ / (|C| + 1) := hr0.eventually_lt_const (by positivity)
  filter_upwards [hu, hv, small] with n h1 h2 h3
  have hrn := hr n
  have b1 : C * r n ≤ (|C| + 1) * r n :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hrn.le
  have b2 : (|C| + 1) * r n < δ := by
    rw [lt_div_iff₀ hC] at h3
    linarith
  have k := H (u n) (v n) (by linarith) (by linarith)
  have k2 : max (dist b (u n)) (dist b (v n)) ≤ (|C| + 1) * r n :=
    max_le (by linarith) (by linarith)
  have e : ‖(r n)⁻¹ • φ (u n) - (r n)⁻¹ • φ (v n)‖ - dist (u n) (v n) / r n =
      (r n)⁻¹ * (‖φ (u n) - φ (v n)‖ - dist (u n) (v n)) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrn)]
    ring
  show dist (‖(r n)⁻¹ • φ (u n) - (r n)⁻¹ • φ (v n)‖ - dist (u n) (v n) / r n) 0 < ε
  rw [Real.dist_eq, sub_zero, e, abs_mul, abs_of_pos (inv_pos.2 hrn)]
  have k3 : (r n)⁻¹ * |‖φ (u n) - φ (v n)‖ - dist (u n) (v n)| ≤
      (r n)⁻¹ * (ε / (2 * (|C| + 1)) * ((|C| + 1) * r n)) :=
    mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left k2 (by positivity)))
      (inv_pos.2 hrn).le
  have k4 : (r n)⁻¹ * (ε / (2 * (|C| + 1)) * ((|C| + 1) * r n)) = ε / 2 := by
    have h1 := hrn.ne'
    have h2 := hC.ne'
    field_simp
  linarith

/-- **Vectors at a barycentre.** If `b` is the barycentre of the points `y i` with weights
`m i ≥ 0`, there are vectors `w i` in a Euclidean space with `∑ m i • w i = 0`, `|w i| = d(y i, b)`
and `|w i - w j| ≤ d(y i, y j)`. -/
theorem IsHadamard.exists_tangent_vectors (h : IsHadamard Y) {b : Y} (hT : HasEuclideanTangent b)
    {ι : Type*} [Fintype ι] (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (y : ι → Y)
    (hb : ∀ x, IsHadamard.spread m y b ≤ IsHadamard.spread m y x) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (w : ι → V),
      (∀ i, ‖w i‖ = dist (y i) b) ∧ (∀ i j, ‖w i - w j‖ ≤ dist (y i) (y j)) ∧
        ∑ i, m i • w i = 0 := by
  obtain ⟨V, iV1, iV2, iV3, φ, hφ⟩ := hT
  refine ⟨V, iV1, iV2, iV3, ?_⟩
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  -- the scales `1 / (n + 1)` and the points of the segments from `b` to `y i` at these scales
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ → ℝ, r₀ = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have r₀pos : ∀ n, 0 < r₀ n := fun n => by rw [hr₀]; positivity
  have r₀le : ∀ n, r₀ n ≤ 1 := fun n => by
    rw [hr₀]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have r₀lim : Tendsto r₀ atTop (𝓝 0) := by
    rw [hr₀]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have seg : ∀ (n : ℕ) (i : ι), ∃ p, dist b p = r₀ n * dist b (y i) ∧
      dist p (y i) = (1 - r₀ n) * dist b (y i) :=
    fun n i => h.seg b (y i) (r₀ n) ⟨(r₀pos n).le, r₀le n⟩
  choose g hg1 hg2 using seg
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ∑ i, dist b (y i) := ⟨_, rfl⟩
  have hD : ∀ i, dist b (y i) ≤ D := fun i => by
    rw [hDdef]
    exact Finset.single_le_sum (f := fun i => dist b (y i)) (fun j _ => dist_nonneg)
      (Finset.mem_univ i)
  have hgD : ∀ n i, dist b (g n i) ≤ D * r₀ n := fun n i => by
    rw [hg1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD i) (r₀pos n).le
  -- the rescaled points have norm close to `dist b (y i)`
  have err0 : ∀ i, Tendsto (fun n => ‖(r₀ n)⁻¹ • φ (g n i)‖) atTop (𝓝 (dist b (y i))) := by
    intro i
    have e := hφ.tendsto_error r₀pos r₀lim (C := D) (u := fun n => g n i) (v := fun _ => b)
      (Eventually.of_forall fun n => hgD n i)
      (Eventually.of_forall fun n => by
        rw [dist_self]
        exact mul_nonneg (dist_nonneg.trans (hD i)) (r₀pos n).le)
    have e2 := e.add_const (dist b (y i))
    rw [zero_add] at e2
    refine e2.congr fun n => ?_
    have hn := (r₀pos n).ne'
    rw [hφ.map_base, smul_zero, sub_zero, dist_comm (g n i) b, hg1,
      mul_div_cancel_left₀ _ hn]
    ring
  -- so they stay in a ball, and a subsequence converges
  have bd : ∀ᶠ n in atTop, (fun i => (r₀ n)⁻¹ • φ (g n i)) ∈
      Metric.closedBall (0 : ι → V) (D + 1) := by
    have hD0 : 0 ≤ D := by
      rw [hDdef]
      exact Finset.sum_nonneg fun i _ => dist_nonneg
    have all : ∀ᶠ n in atTop, ∀ i, ‖(r₀ n)⁻¹ • φ (g n i)‖ < D + 1 :=
      eventually_all.2 fun i => (err0 i).eventually_lt_const (by linarith [hD i])
    filter_upwards [all] with n hn
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    exact fun i => (hn i).le
  obtain ⟨w, -, σ, hσ, hw⟩ :=
    tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall bd.frequently
  have hwi : ∀ i, Tendsto (fun n => (r₀ (σ n))⁻¹ • φ (g (σ n) i)) atTop (𝓝 (w i)) := fun i =>
    (tendsto_pi_nhds.1 hw) i
  obtain ⟨r, hrdef⟩ : ∃ r : ℕ → ℝ, r = fun n => r₀ (σ n) := ⟨_, rfl⟩
  have rpos : ∀ n, 0 < r n := fun n => by rw [hrdef]; exact r₀pos _
  have rlim : Tendsto r atTop (𝓝 0) := by
    rw [hrdef]
    exact r₀lim.comp hσ.tendsto_atTop
  have hwr : ∀ i, Tendsto (fun n => (r n)⁻¹ • φ (g (σ n) i)) atTop (𝓝 (w i)) := fun i => by
    rw [hrdef]
    exact hwi i
  have gb : ∀ n i, dist b (g (σ n) i) ≤ D * r n := fun n i => by
    rw [hrdef]
    exact hgD _ i
  -- the norms
  have norms : ∀ i, ‖w i‖ = dist b (y i) := fun i =>
    tendsto_nhds_unique (hwi i).norm ((err0 i).comp hσ.tendsto_atTop)
  refine ⟨w, fun i => by rw [norms i, dist_comm], fun i j => ?_, ?_⟩
  · -- the differences
    have e := hφ.tendsto_error rpos rlim (C := D) (u := fun n => g (σ n) i)
      (v := fun n => g (σ n) j) (Eventually.of_forall fun n => gb n i)
      (Eventually.of_forall fun n => gb n j)
    have e2 := e.add_const (dist (y i) (y j))
    rw [zero_add] at e2
    refine le_of_tendsto_of_tendsto' ((hwr i).sub (hwr j)).norm e2 fun n => ?_
    have k : dist (g (σ n) i) (g (σ n) j) ≤ r n * dist (y i) (y j) := by
      rw [hrdef]
      exact h.dist_seg_le ⟨(r₀pos _).le, r₀le _⟩ (hg1 _ i) (hg2 _ i) (hg1 _ j) (hg2 _ j)
    have k2 : dist (g (σ n) i) (g (σ n) j) / r n ≤ dist (y i) (y j) := by
      rw [div_le_iff₀ (rpos n)]
      linarith
    linarith
  · -- the weighted sum: move `b` a little in the direction `v`
    have key : ∀ v : V, 0 ≤ ∑ i, m i * (‖v‖ ^ 2 - 2 * inner ℝ (w i) v) := by
      intro v
      obtain ⟨c, hc1, hc2⟩ := hφ.onto v
      have rT : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨rlim, Eventually.of_forall rpos⟩
      have cb : ∀ᶠ n in atTop, dist b (c (r n)) ≤ (‖v‖ + 1) * r n := rT.eventually hc1
      have cv : Tendsto (fun n => (r n)⁻¹ • φ (c (r n))) atTop (𝓝 v) := hc2.comp rT
      obtain ⟨a, ha⟩ : ∃ a : ℕ → ι → ℝ,
          a = fun n i => dist (g (σ n) i) (c (r n)) / r n := ⟨_, rfl⟩
      have alim : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 ‖w i - v‖) := by
        intro i
        have e := hφ.tendsto_error rpos rlim (C := max D (‖v‖ + 1)) (u := fun n => g (σ n) i)
          (v := fun n => c (r n))
          (Eventually.of_forall fun n => (gb n i).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpos n).le))
          (cb.mono fun n hn => hn.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpos n).le))
        have e2 := ((hwr i).sub cv).norm.sub e
        rw [sub_zero] at e2
        refine e2.congr fun n => ?_
        simp only [ha]
        ring
      -- the inequality at scale `r n`
      have ineq : ∀ n, 0 ≤ ∑ i, m i * (2 * dist b (y i) * (a n i - dist b (y i)) +
          r n * (a n i - dist b (y i)) ^ 2) := by
        intro n
        have F := hb (c (r n))
        have each : ∀ i, m i * dist (y i) (c (r n)) ^ 2 ≤ m i * dist (y i) b ^ 2 +
            r n * (m i * (2 * dist b (y i) * (a n i - dist b (y i)) +
              r n * (a n i - dist b (y i)) ^ 2)) := by
          intro i
          have t1 : dist (y i) (c (r n)) ≤ dist b (y i) + r n * (a n i - dist b (y i)) := by
            have t := dist_triangle (y i) (g (σ n) i) (c (r n))
            have t2 : dist (y i) (g (σ n) i) = (1 - r n) * dist b (y i) := by
              rw [dist_comm, hg2, hrdef]
            have t3 : dist (g (σ n) i) (c (r n)) = r n * a n i := by
              have q : a n i * r n = dist (g (σ n) i) (c (r n)) := by
                simp only [ha]
                exact div_mul_cancel₀ _ (rpos n).ne'
              rw [mul_comm]
              exact q.symm
            rw [t2, t3] at t
            linarith
          have t4 : dist (y i) (c (r n)) ^ 2 ≤
              (dist b (y i) + r n * (a n i - dist b (y i))) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg t1 2
          have t5 := mul_le_mul_of_nonneg_left t4 (hm i)
          rw [dist_comm (y i) b]
          refine t5.trans (le_of_eq ?_)
          ring
        have S := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at S
        unfold IsHadamard.spread at F
        have P : 0 ≤ r n * ∑ i, m i * (2 * dist b (y i) * (a n i - dist b (y i)) +
            r n * (a n i - dist b (y i)) ^ 2) := by linarith
        exact (mul_nonneg_iff_of_pos_left (rpos n)).1 P
      have lim : Tendsto (fun n => ∑ i, m i * (2 * dist b (y i) * (a n i - dist b (y i)) +
          r n * (a n i - dist b (y i)) ^ 2)) atTop
          (𝓝 (∑ i, m i * (2 * dist b (y i) * (‖w i - v‖ - dist b (y i)) +
            0 * (‖w i - v‖ - dist b (y i)) ^ 2))) := by
        refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
        have a1 := (alim i).sub_const (dist b (y i))
        exact (a1.const_mul _).add (rlim.mul (a1.pow 2))
      refine (ge_of_tendsto' lim ineq).trans (Finset.sum_le_sum fun i _ => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (hm i)
      have n1 := norm_sub_sq_real (w i) v
      rw [norms i] at n1
      nlinarith [sq_nonneg (‖w i - v‖ - dist b (y i))]
    -- conclusion
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ i, m i := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : V, z = ∑ i, m i • w i := ⟨_, rfl⟩
    have hW0 : 0 ≤ W := by
      rw [hW]
      exact Finset.sum_nonneg fun i _ => hm i
    have key2 : ∀ v : V, 0 ≤ W * ‖v‖ ^ 2 - 2 * inner ℝ z v := by
      intro v
      have e : ∑ i, m i * (‖v‖ ^ 2 - 2 * inner ℝ (w i) v) = W * ‖v‖ ^ 2 - 2 * inner ℝ z v := by
        rw [hW, hz, sum_inner, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left]
        ring
      rw [← e]
      exact key v
    have k := key2 ((W + 1)⁻¹ • z)
    rw [norm_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at k
    have hz0 : ‖z‖ ^ 2 ≤ 0 := by
      have p1 : 0 < W + 1 := by linarith
      have k2 : W * ((W + 1)⁻¹ * ‖z‖) ^ 2 - 2 * ((W + 1)⁻¹ * ‖z‖ ^ 2) =
          (W + 1)⁻¹ * ((W * (W + 1)⁻¹ - 2) * ‖z‖ ^ 2) := by ring
      rw [k2] at k
      have k3 : 0 ≤ (W * (W + 1)⁻¹ - 2) * ‖z‖ ^ 2 :=
        (mul_nonneg_iff_of_pos_left (inv_pos.2 p1)).1 k
      have k4 : W * (W + 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one p1]
        linarith
      nlinarith [sq_nonneg ‖z‖, mul_nonneg (sub_nonneg.2 k4) (sq_nonneg ‖z‖)]
    have hz1 : ‖z‖ = 0 := by
      have := le_antisymm hz0 (sq_nonneg ‖z‖)
      exact (pow_eq_zero_iff two_ne_zero).1 this
    rw [← hz]
    exact norm_eq_zero.1 hz1

end SmoothCAT
