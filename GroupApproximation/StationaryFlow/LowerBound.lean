import GroupApproximation.StationaryFlow.Statement
import GroupApproximation.StationaryFlow.Estimates

/-!
# A stationary flow of divergence one has no moment of order `1 - 1 / D`

Let the balls have at most `C n ^ D` elements.  Then there are arbitrarily large radii `n` for
which the sphere is thin: it has at most `c / n` times as many elements as the ball `B`.  Add up
the divergence over `B`.  Inside everything cancels, so `|B|` is at most the sum of `|v|` over the
edges between `B` and its complement.  There are at most a constant times `|B| / n` of them, so
the edges with `|v| ≤ ε n` carry at most `|B| / 2`, and the others at least `|B| / 2`.  For `p ≤
1` this gives

  `(|B| / 2) ^ p ≤ ∑ |v| ^ p`, over the edges at the boundary with `|v| > ε n`.

Now take the mean.  All edges of one generator have the same law, so the right side is at most a
constant times `|B| / n` times the part of the moment above `ε n`.  For `p = 1 - 1 / D` the bound
on `|B|` gives `|B| / n ≤ const · |B| ^ p`.  So the part of the moment above `ε n` stays above a
positive constant for arbitrarily large `n`.  For a finite moment it tends to zero.

Only two consequences of stationarity are used: for every generator, all its edges have the same
law, and the divergence is `1` almost surely at every vertex.  This is `not_integrable`.
-/

namespace GroupApproximation.StationaryFlow

open MeasureTheory Filter Topology
open scoped Pointwise ENNReal

universe u w

variable {G : Type u} [Group G] {Ω : Type w}

/-! ## Balls and their boundary -/

theorem one_mem_ball (S : Finset G) (n : ℕ) : (1 : G) ∈ ball S n := by
  classical
  exact Finset.one_mem_pow (Finset.mem_insert_self _ _)

theorem one_le_card_ball (S : Finset G) (n : ℕ) : 1 ≤ (ball S n).card :=
  Finset.card_pos.2 ⟨1, one_mem_ball S n⟩

theorem ball_subset_succ (S : Finset G) (n : ℕ) : ball S n ⊆ ball S (n + 1) := by
  classical
  exact Finset.pow_subset_pow_right (Finset.mem_insert_self _ _) (Nat.le_succ n)

theorem mul_inv_mem_ball {S : Finset G} {g s : G} {n : ℕ} (hg : g ∈ ball S n) (hs : s ∈ S) :
    g * s⁻¹ ∈ ball S (n + 1) := by
  classical
  unfold ball at hg ⊢
  rw [pow_succ]
  exact Finset.mul_mem_mul hg (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.inv_mem_inv hs)))

theorem eq_one_of_mem_ball_zero {S : Finset G} {g : G} (h : g ∈ ball S 0) : g = 1 := by
  classical
  unfold ball at h
  rw [pow_zero] at h
  exact Finset.mem_one.1 h

/-- An element of the ball of radius `n + 1` is one of the ball of radius `n` times one factor. -/
theorem exists_of_mem_ball_succ {S : Finset G} {n : ℕ} {g : G} (h : g ∈ ball S (n + 1)) :
    ∃ x ∈ ball S n, ∃ y, (y = 1 ∨ y ∈ S ∨ y⁻¹ ∈ S) ∧ x * y = g := by
  classical
  unfold ball at h ⊢
  rw [pow_succ] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_mul.1 h
  rw [Finset.mem_insert, Finset.mem_union, Finset.mem_inv'] at hy
  exact ⟨x, hx, y, hy, hxy⟩

open Classical in
/-- The vertices `g` such that exactly one end of the edge from `g` to `g * s` lies in the ball. -/
noncomputable def boundary (S : Finset G) (n : ℕ) (s : G) : Finset G :=
  ball S n \ (ball S n).map (mulRightEmbedding s⁻¹) ∪
    (ball S n).map (mulRightEmbedding s⁻¹) \ ball S n

theorem card_boundary_le {S : Finset G} (n : ℕ) {s : G} (hs : s ∈ S) :
    ((boundary S n s).card : ℝ) ≤ 2 * (((ball S (n + 1)).card : ℝ) - (ball S n).card) := by
  classical
  have h1 : (ball S n).map (mulRightEmbedding s⁻¹) ⊆ ball S (n + 1) := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hg
    exact mul_inv_mem_ball hk hs
  have h2 : (boundary S n s).card + 2 * (ball S n).card ≤ 2 * (ball S (n + 1)).card :=
    card_sdiff_union_sdiff_le (Finset.card_map _) (ball_subset_succ S n) h1
  have h3 : ((boundary S n s).card : ℝ) + 2 * (ball S n).card ≤ 2 * (ball S (n + 1)).card := by
    exact_mod_cast h2
  linarith

/-- **The mass equation.**  If the divergence is `1` on the ball, then the size of the ball is at
most the sum of `|v|` over the edges at its boundary. -/
theorem card_ball_le {S : Finset G} {v : G → G → Ω → ℝ} {n : ℕ} {ω : Ω}
    (h : ∀ g ∈ ball S n, divergence S v g ω = 1) :
    ((ball S n).card : ℝ) ≤ ∑ s ∈ S, ∑ g ∈ boundary S n s, |v g s ω| := by
  classical
  calc ((ball S n).card : ℝ) = ∑ g ∈ ball S n, divergence S v g ω := by
        rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ s ∈ S, ∑ g ∈ ball S n, (v g s ω - v (g * s⁻¹) s ω) := by
        unfold divergence
        exact Finset.sum_comm
    _ ≤ ∑ s ∈ S, ∑ g ∈ boundary S n s, |v g s ω| := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have h1 : ∑ g ∈ ball S n, v (g * s⁻¹) s ω =
            ∑ g ∈ (ball S n).map (mulRightEmbedding s⁻¹), v g s ω :=
          (Finset.sum_map (ball S n) (mulRightEmbedding s⁻¹) fun g ↦ v g s ω).symm
        rw [Finset.sum_sub_distrib, h1]
        exact sum_sub_sum_le _ _ fun g ↦ v g s ω

/-- The mass equation after truncation and the power `p`. -/
theorem ofReal_half_rpow_le {S : Finset G} {v : G → G → Ω → ℝ} {n : ℕ} {ω : Ω}
    (h : ∀ g ∈ ball S n, divergence S v g ω = 1) {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam0 : 0 ≤ lam)
    (hlam : (∑ s ∈ S, ((boundary S n s).card : ℝ)) * lam ≤ ((ball S n).card : ℝ) / 2) :
    ENNReal.ofReal ((((ball S n).card : ℝ) / 2) ^ p) ≤
      ∑ s ∈ S, ∑ g ∈ boundary S n s, tail p lam (v g s ω) := by
  have hL : (0 : ℝ) < (ball S n).card := by exact_mod_cast one_le_card_ball S n
  have h1 : ((ball S n).card : ℝ) ≤
      ∑ e ∈ S.sigma fun s ↦ boundary S n s, |v e.2 e.1 ω| :=
    (card_ball_le h).trans_eq
      (Finset.sum_sigma S (fun s ↦ boundary S n s) fun e ↦ |v e.2 e.1 ω|).symm
  have h2 : ((S.sigma fun s ↦ boundary S n s).card : ℝ) * lam ≤ ((ball S n).card : ℝ) / 2 := by
    rw [Finset.card_sigma, Nat.cast_sum]
    exact hlam
  have h3 : (((ball S n).card : ℝ) / 2) ^ p ≤ ∑ s ∈ S, ∑ g ∈ boundary S n s,
      if lam < |v g s ω| then |v g s ω| ^ p else 0 :=
    (half_rpow_le (S.sigma fun s ↦ boundary S n s) (x := fun e ↦ |v e.2 e.1 ω|)
      (fun _ ↦ abs_nonneg _) hp0 hp1 hL h1 hlam0 h2).trans_eq (Finset.sum_sigma _ _ _)
  have h4 : ∀ s ∈ S, 0 ≤ ∑ g ∈ boundary S n s, if lam < |v g s ω| then |v g s ω| ^ p else 0 :=
    fun s _ ↦ Finset.sum_nonneg fun g _ ↦ ite_rpow_nonneg p lam (v g s ω)
  refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg h4]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact ENNReal.ofReal_sum_of_nonneg fun g _ ↦ ite_rpow_nonneg p lam (v g s ω)

/-! ## The mean -/

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem half_rpow_le_lintegral [IsProbabilityMeasure μ] {S : Finset G} {v : G → G → Ω → ℝ}
    (hmeas : ∀ g, ∀ s ∈ S, Measurable (v g s)) (hdiv : ∀ g, ∀ᵐ ω ∂μ, divergence S v g ω = 1)
    (n : ℕ) {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam0 : 0 ≤ lam)
    (hlam : (∑ s ∈ S, ((boundary S n s).card : ℝ)) * lam ≤ ((ball S n).card : ℝ) / 2) :
    ENNReal.ofReal ((((ball S n).card : ℝ) / 2) ^ p) ≤
      ∑ s ∈ S, ∑ g ∈ boundary S n s, ∫⁻ ω, tail p lam (v g s ω) ∂μ := by
  have h1 : ∀ᵐ ω ∂μ, ∀ g ∈ ball S n, divergence S v g ω = 1 :=
    (Filter.eventually_all_finset _).2 fun g _ ↦ hdiv g
  have h2 : ∀ g, ∀ s ∈ S, Measurable fun ω ↦ tail p lam (v g s ω) :=
    fun g s hs ↦ (measurable_tail p lam).comp (hmeas g s hs)
  calc ENNReal.ofReal ((((ball S n).card : ℝ) / 2) ^ p)
      = ∫⁻ _, ENNReal.ofReal ((((ball S n).card : ℝ) / 2) ^ p) ∂μ := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, ∑ s ∈ S, ∑ g ∈ boundary S n s, tail p lam (v g s ω) ∂μ :=
        lintegral_mono_ae (h1.mono fun _ h ↦ ofReal_half_rpow_le h hp0 hp1 hlam0 hlam)
    _ = ∑ s ∈ S, ∫⁻ ω, ∑ g ∈ boundary S n s, tail p lam (v g s ω) ∂μ :=
        lintegral_finsetSum _ fun s hs ↦ Finset.measurable_fun_sum _ fun g _ ↦ h2 g s hs
    _ = ∑ s ∈ S, ∑ g ∈ boundary S n s, ∫⁻ ω, tail p lam (v g s ω) ∂μ :=
        Finset.sum_congr rfl fun s hs ↦ lintegral_finsetSum _ fun g _ ↦ h2 g s hs

theorem lintegral_tail_eq {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : μ.map f = μ.map g) (p lam : ℝ) :
    ∫⁻ ω, tail p lam (f ω) ∂μ = ∫⁻ ω, tail p lam (g ω) ∂μ := by
  have h1 := lintegral_map (μ := μ) (measurable_tail p lam) hf
  have h2 := lintegral_map (μ := μ) (measurable_tail p lam) hg
  rw [← h1, ← h2, h]

/-- If all edges of one generator have the same law, the sum over the boundary is a number of edges
times an integral at the vertex `1`. -/
theorem sum_boundary_le {S : Finset G} {v : G → G → Ω → ℝ}
    (hmeas : ∀ g, ∀ s ∈ S, Measurable (v g s)) (hlaw : ∀ g, ∀ s ∈ S, μ.map (v g s) = μ.map (v 1 s))
    (n : ℕ) (p lam : ℝ) {A : ℝ} (hA : ∀ s ∈ S, ((boundary S n s).card : ℝ) ≤ A) :
    ∑ s ∈ S, ∑ g ∈ boundary S n s, ∫⁻ ω, tail p lam (v g s ω) ∂μ ≤
      ENNReal.ofReal A * ∑ s ∈ S, ∫⁻ ω, tail p lam (v 1 s ω) ∂μ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have h1 : ∀ g ∈ boundary S n s,
      ∫⁻ ω, tail p lam (v g s ω) ∂μ = ∫⁻ ω, tail p lam (v 1 s ω) ∂μ :=
    fun g _ ↦ lintegral_tail_eq (hmeas g s hs) (hmeas 1 s hs) (hlaw g s hs) p lam
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hA s hs)) le_rfl

/-- For arbitrarily large `n`, the part of the moment of order `1 - 1 / D` above a constant times
`n` is at least a positive constant. -/
theorem exists_le_tail [IsProbabilityMeasure μ] {S : Finset G} {v : G → G → Ω → ℝ}
    (hmeas : ∀ g, ∀ s ∈ S, Measurable (v g s)) (hlaw : ∀ g, ∀ s ∈ S, μ.map (v g s) = μ.map (v 1 s))
    (hdiv : ∀ g, ∀ᵐ ω ∂μ, divergence S v g ω = 1) {C D : ℝ} {c : ℕ} (hC : 0 < C) (hD : 1 ≤ D)
    (hball : ∀ n : ℕ, 1 ≤ n → ((ball S n).card : ℝ) ≤ C * (n : ℝ) ^ D) (hc : D < c) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ENNReal.ofReal (1 / (4 * c * C ^ (1 / D))) ≤
      ∑ s ∈ S, ∫⁻ ω, tail (1 - 1 / D) ((n : ℝ) / (4 * c * ((S.card : ℝ) + 1))) (v 1 s ω) ∂μ := by
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  have hc0 : (0 : ℝ) < c := hD0.trans hc
  have hp0 : 0 ≤ 1 - 1 / D := by linarith [(div_le_one hD0).2 hD]
  have hp1 : 1 - 1 / D ≤ 1 := by linarith [one_div_pos.2 hD0]
  have hb1 : ∀ n : ℕ, (1 : ℝ) ≤ (ball S n).card := fun n ↦ by exact_mod_cast one_le_card_ball S n
  obtain ⟨n, hnN, hn1, hstep⟩ :=
    exists_small_step (b := fun n ↦ ((ball S n).card : ℝ)) hb1 hball hc N
  have hstep' : ((ball S (n + 1)).card : ℝ) - (ball S n).card ≤ (c : ℝ) / n * (ball S n).card :=
    hstep
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hb : (0 : ℝ) < (ball S n).card := lt_of_lt_of_le one_pos (hb1 n)
  have hA : ∀ s ∈ S, ((boundary S n s).card : ℝ) ≤ 2 * ((c : ℝ) / n * (ball S n).card) :=
    fun s hs ↦ (card_boundary_le n hs).trans (by linarith)
  have hsum : ∑ s ∈ S, ((boundary S n s).card : ℝ) ≤
      (S.card : ℝ) * (2 * ((c : ℝ) / n * (ball S n).card)) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ hA
  have hlam0 : (0 : ℝ) ≤ (n : ℝ) / (4 * c * ((S.card : ℝ) + 1)) := by positivity
  have hlam := (mul_le_mul_of_nonneg_right hsum hlam0).trans
    (mul_threshold_le (Nat.cast_nonneg S.card) hb.le hc0 hn0)
  exact ⟨n, hnN, ofReal_le_of_mul_le (by positivity)
    (mul_le_half_rpow hb hc0 hn0 hC hD0 (hball n hn1))
    ((half_rpow_le_lintegral hmeas hdiv n hp0 hp1 hlam0 hlam).trans
      (sum_boundary_le hmeas hlaw n _ _ hA))⟩

/-! ## The theorems -/

/-- The lower bound, from the two consequences of stationarity that the proof uses. -/
theorem not_integrable [IsProbabilityMeasure μ] {S : Finset G} {v : G → G → Ω → ℝ}
    (hmeas : ∀ g, ∀ s ∈ S, Measurable (v g s)) (hlaw : ∀ g, ∀ s ∈ S, μ.map (v g s) = μ.map (v 1 s))
    (hdiv : ∀ g, ∀ᵐ ω ∂μ, divergence S v g ω = 1) {C D p : ℝ} (hD : 1 ≤ D) (hp : 1 - 1 / D ≤ p)
    (hball : ∀ n : ℕ, 1 ≤ n → ((ball S n).card : ℝ) ≤ C * (n : ℝ) ^ D) :
    ¬ ∀ s ∈ S, Integrable (fun ω ↦ |v 1 s ω| ^ p) μ := by
  intro hint
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  have hp0 : 0 ≤ 1 - 1 / D := by linarith [(div_le_one hD0).2 hD]
  have hC : 0 < C := by
    have h1 := hball 1 le_rfl
    rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
    have h2 : (1 : ℝ) ≤ (ball S 1).card := by exact_mod_cast one_le_card_ball S 1
    linarith
  obtain ⟨c, hc⟩ := exists_nat_gt D
  have hc0 : (0 : ℝ) < c := hD0.trans hc
  have hK : (0 : ℝ) < 4 * c * ((S.card : ℝ) + 1) := by positivity
  have hδ : 0 < 1 / (4 * (c : ℝ) * C ^ (1 / D)) := by
    have := Real.rpow_pos_of_pos hC (1 / D)
    positivity
  have hT : Tendsto (fun n : ℕ ↦ ∑ s ∈ S, ∫⁻ ω, tail (1 - 1 / D)
      ((n : ℝ) / (4 * c * ((S.card : ℝ) + 1))) (v 1 s ω) ∂μ) atTop (𝓝 (∑ _s ∈ S, 0)) :=
    tendsto_finsetSum S fun s hs ↦ tendsto_tail (hmeas 1 s hs) hK
      (integrable_rpow_of_le (hmeas 1 s hs) hp0 hp (hint s hs))
  rw [Finset.sum_const_zero] at hT
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually_lt_const (ENNReal.ofReal_pos.2 hδ))
  obtain ⟨n, hn, hle⟩ := exists_le_tail hmeas hlaw hdiv hC hD hball hc N
  exact absurd (hN n hn) (not_lt.2 hle)

/-- The same for the total flow at the vertex `1`: the sum of `|v 1 s|` over the generators has an
infinite moment of order `p`. -/
theorem not_integrable_sum [IsProbabilityMeasure μ] {S : Finset G} {v : G → G → Ω → ℝ}
    (hmeas : ∀ g, ∀ s ∈ S, Measurable (v g s)) (hlaw : ∀ g, ∀ s ∈ S, μ.map (v g s) = μ.map (v 1 s))
    (hdiv : ∀ g, ∀ᵐ ω ∂μ, divergence S v g ω = 1) {C D p : ℝ} (hD : 1 ≤ D) (hp : 1 - 1 / D ≤ p)
    (hball : ∀ n : ℕ, 1 ≤ n → ((ball S n).card : ℝ) ≤ C * (n : ℝ) ^ D) :
    ¬ Integrable (fun ω ↦ (∑ s ∈ S, |v 1 s ω|) ^ p) μ := by
  intro h
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  have hp0 : 0 ≤ p := by linarith [(div_le_one hD0).2 hD]
  refine not_integrable hmeas hlaw hdiv hD hp hball fun s hs ↦ ?_
  refine Integrable.mono' h
    ((continuous_abs.measurable.comp (hmeas 1 s hs)).pow_const p).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    (Finset.single_le_sum (f := fun s ↦ |v 1 s ω|) (fun _ _ ↦ abs_nonneg _) hs) hp0

/-- All edges of one generator have the same law. -/
theorem IsStationaryFlow.map_eq {S : Finset G} {v : G → G → Ω → ℝ} (h : IsStationaryFlow S μ v)
    (g : G) {s : G} (hs : s ∈ S) : μ.map (v g s) = μ.map (v 1 s) := by
  have h0 : Measurable fun x : G × S → ℝ ↦ x (1, ⟨s, hs⟩) := measurable_pi_apply _
  have h1 : Measurable fun ω (e : G × S) ↦ v (g * e.1) e.2 ω :=
    measurable_pi_lambda _ fun e ↦ h.measurable _ _ e.2.2
  have h2 : Measurable fun ω (e : G × S) ↦ v e.1 e.2 ω :=
    measurable_pi_lambda _ fun e ↦ h.measurable _ _ e.2.2
  have h3 := congrArg (Measure.map fun x : G × S → ℝ ↦ x (1, ⟨s, hs⟩)) (h.shift g)
  rw [Measure.map_map h0 h1, Measure.map_map h0 h2] at h3
  have h4 : (fun x : G × S → ℝ ↦ x (1, ⟨s, hs⟩)) ∘ (fun ω (e : G × S) ↦ v (g * e.1) e.2 ω) =
      v g s := by
    funext ω
    change v (g * 1) s ω = v g s ω
    rw [mul_one]
  rw [h4] at h3
  exact h3

/-- **The price of sending everything to infinity, lower bound.** -/
theorem lowerBound : LowerBound.{u, w} :=
  fun _ _ _ _ _ _ hD hp hball _ _ _ _ _ hv hdiv ↦
    not_integrable hv.measurable (fun g _ hs ↦ hv.map_eq g hs) hdiv hD hp hball

/-- The lower bound for a measure-preserving action. -/
theorem lowerBoundAction : LowerBoundAction.{u, w} := by
  intro G _ S C D p hD hp hball Ω _ μ _ _ _ _ f hf hdiv hint
  have h1 : ∀ g : G, ∀ s ∈ S, μ.map (fun ω ↦ f s (g⁻¹ • ω)) = μ.map (f s) := fun g s hs ↦
    (Measure.map_map (hf s hs) (measurable_const_smul g⁻¹)).symm.trans
      (congrArg (Measure.map (f s)) (measurePreserving_smul g⁻¹ μ).map_eq)
  refine not_integrable (μ := μ) (S := S) (v := fun g s ω ↦ f s (g⁻¹ • ω))
    (fun g s hs ↦ (hf s hs).comp (measurable_const_smul g⁻¹))
    (fun g s hs ↦ (h1 g s hs).trans (h1 1 s hs).symm) (fun g ↦ ?_) hD hp hball fun s hs ↦ ?_
  · filter_upwards [(measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae hdiv] with ω hω
    have h2 : ∀ s ∈ S, f s (g⁻¹ • ω) - f s ((g * s⁻¹)⁻¹ • ω) =
        f s (g⁻¹ • ω) - f s (s • g⁻¹ • ω) := fun s _ ↦ by
      rw [mul_inv_rev, inv_inv, mul_smul]
    exact (Finset.sum_congr rfl h2).trans hω
  · have h2 : (fun ω ↦ |f s ((1 : G)⁻¹ • ω)| ^ p) = fun ω ↦ |f s ω| ^ p := by
      funext ω
      rw [inv_one, one_smul]
    rw [h2]
    exact hint s hs

end GroupApproximation.StationaryFlow
