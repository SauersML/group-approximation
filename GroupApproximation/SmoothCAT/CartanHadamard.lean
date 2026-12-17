import GroupApproximation.SmoothCAT.UniversalCover
import GroupApproximation.SmoothCAT.LocalToGlobal
import GroupApproximation.SmoothCAT.Comparison

/-!
# The theorem of Cartan and Hadamard for metric spaces

PART 4 of the construction (see `Parts.lean`): the universal cover of a compact connected locally
CAT(-1) space is CAT(-1), and the same in curvature `0` for spaces with small Hadamard balls.
(Bridson and Haefliger, Theorem II.4.1.)

* `cartanHadamardZero : CartanHadamardZero`;
* `cartanHadamard : CartanHadamard`.

The proof: the universal cover is the space of local geodesics from a point (`Development.lean`); it is
a Hadamard space for the length metric (`UniversalCover.lean`); in curvature `-1` small triangles
satisfy the sharper inequality, and by gluing all triangles do (`LocalToGlobal.lean`). The hypothesis
that the compact space is geodesic is not needed.
-/

open Set

namespace SmoothCAT

/-- **The theorem of Cartan and Hadamard in curvature 0.** -/
theorem cartanHadamardZero : CartanHadamardZero := by
  intro N _ _ _ _ hN
  obtain ⟨r, hr⟩ := exists_loc hN
  obtain ⟨X, mX, cov, ρ, h1, h2, h3, -, -⟩ := exists_universalCover hr
  exact ⟨X, mX, cov, h1, h2, h3⟩

/-- In a compact locally CAT(-1) space all small triangles satisfy the inequality of Stewart. -/
theorem exists_small_stewart {M : Type*} [MetricSpace M] [CompactSpace M]
    (hM : ∀ b : M, ∃ r > 0, IsHyperbolic (Metric.ball b r)) :
    ∃ δ > 0, ∀ x y p z : M, Between x p y → dist x y < δ → dist x z < δ →
      Real.cosh (dist p z) * Real.sinh (dist x y) ≤
        Real.sinh (dist p y) * Real.cosh (dist x z) +
          Real.sinh (dist x p) * Real.cosh (dist y z) := by
  choose R hR H using hM
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric (isCompact_univ : IsCompact (univ : Set M))
    (c := fun b => Metric.ball b (R b)) (fun _ => Metric.isOpen_ball)
    (fun b _ => mem_iUnion.2 ⟨b, Metric.mem_ball_self (hR b)⟩)
  refine ⟨δ, hδ, fun x y p z h hxy hxz => ?_⟩
  obtain ⟨b, hb⟩ := hc x (mem_univ x)
  have h' : dist x p + dist p y = dist x y := h
  have mx : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  have my : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_comm]
    exact hxy
  have mz : z ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_comm]
    exact hxz
  have mp : p ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_comm]
    linarith [dist_nonneg (x := p) (y := y)]
  exact (H b).stewart ⟨x, hb mx⟩ ⟨y, hb my⟩ ⟨p, hb mp⟩ ⟨z, hb mz⟩ h

/-- **The theorem of Cartan and Hadamard in curvature -1.** -/
theorem cartanHadamard : CartanHadamard := by
  intro M _ _ _ _ hM
  have hH : ∀ b : M, ∃ r > 0, IsHyperbolic (Metric.ball b r) := fun b => by
    obtain ⟨r, hr, h⟩ := hM b
    exact ⟨r, hr, IsHyperbolic.of_isCAT h⟩
  have hZ : ∀ b : M, ∃ r > 0, IsHadamard (Metric.ball b r) := fun b => by
    obtain ⟨r, hr, h⟩ := hM b
    exact ⟨r, hr, IsHadamard.of_isCAT (catMinusOneIsCATZero _ h)⟩
  obtain ⟨r, hr⟩ := exists_loc hZ
  obtain ⟨δ, hδ, st⟩ := exists_small_stewart hH
  obtain ⟨X, mX, cov, ρ, h1, h2, h3, hρ, iso⟩ := exists_universalCover hr
  obtain ⟨σ, hσ, s1, s2⟩ : ∃ σ, 0 < σ ∧ 2 * σ ≤ ρ ∧ 2 * σ ≤ δ :=
    ⟨min ρ δ / 2, half_pos (lt_min hρ hδ), by linarith [min_le_left ρ δ],
      by linarith [min_le_right ρ δ]⟩
  have L : LocHyp X σ := by
    refine ⟨hσ, h2, fun x y p z h hxy hxz hyz => ?_⟩
    have h' : dist x p + dist p y = dist x y := h
    have e1 := iso x y (by linarith)
    have e2 := iso x z (by linarith)
    have e3 := iso y z (by linarith)
    have e4 := iso x p (by linarith [dist_nonneg (x := p) (y := y)])
    have e5 := iso p y (by linarith [dist_nonneg (x := x) (y := p)])
    have b : Between (cov x) (cov p) (cov y) := by
      unfold Between
      rw [e1, e4, e5, h']
    -- `p` is as close to `z` as the farther one of `x` and `y`
    have d : dist p z < 2 * σ := by
      have t0 : 0 ≤ dist x y := dist_nonneg
      rcases eq_or_lt_of_le t0 with t | t
      · have : dist x p = 0 := by
          linarith [dist_nonneg (x := x) (y := p), dist_nonneg (x := p) (y := y)]
        rw [← dist_eq_zero.1 this]
        exact hxz
      · have k := h2.stewart x y p z (dist x p / dist x y)
          ⟨div_nonneg dist_nonneg t0, (div_le_one t).2 (by
            linarith [dist_nonneg (x := p) (y := y)])⟩
          (by rw [div_mul_cancel₀ _ t.ne'])
          (by rw [sub_mul, div_mul_cancel₀ _ t.ne', one_mul]; linarith)
        obtain ⟨l, hl⟩ : ∃ l, l = dist x p / dist x y := ⟨_, rfl⟩
        have l0 : 0 ≤ l := by
          rw [hl]
          exact div_nonneg dist_nonneg t0
        have l1 : 0 ≤ 1 - l := by
          rw [hl, sub_nonneg]
          exact (div_le_one t).2 (by linarith [dist_nonneg (x := p) (y := y)])
        rw [← hl, dist_comm z p, dist_comm z x, dist_comm z y] at k
        obtain ⟨m, hm, m0, m1, m2⟩ : ∃ m, m < 2 * σ ∧ 0 ≤ m ∧ dist x z ≤ m ∧ dist y z ≤ m :=
          ⟨max (dist x z) (dist y z), max_lt hxz hyz, dist_nonneg.trans (le_max_left _ _),
            le_max_left _ _, le_max_right _ _⟩
        have q1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg m1 2) l1
        have q2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg m2 2) l0
        have q3 := mul_nonneg (mul_nonneg l0 l1) (sq_nonneg (dist x y))
        have q4 : dist p z ^ 2 ≤ m ^ 2 := by linarith
        exact ((sq_le_sq₀ dist_nonneg m0).1 q4).trans_lt hm
    have e6 := iso p z (by linarith)
    have k := st (cov x) (cov y) (cov p) (cov z) b (by linarith) (by linarith)
    rw [e1, e2, e3, e4, e5, e6] at k
    exact k
  exact ⟨X, mX, cov, h1, isCAT_iff.2 ⟨h2.isGeodesicSpace, L.stewart_global⟩, h3⟩

end SmoothCAT
