import GroupApproximation.SmoothCAT.ChartData

/-!
# The solution of a differential equation depends differentiably on the initial value

Let `F` be a vector field on a Banach space `V` which is `C²` near `ζ₀`. The theorem of Picard and
Lindelöf in Mathlib gives a local flow `α ζ t`, with `α ζ 0 = ζ` and `∂ₜ α = F ∘ α`, that is
Lipschitz in `ζ`. Here we show that `α` is `C¹` in `ζ`, and that its derivative `D ζ t` solves the
linearized equation `∂ₜ D = F'(α ζ t) ∘ D`, `D ζ 0 = id` (`exists_isSmoothFlow`).

The trick is to apply the theorem of Picard and Lindelöf to the larger system
`(ζ, A)' = (F ζ, F'(ζ) ∘ A)` on `V × (V →L[ℝ] V)`. It gives `α` and `D` together, with a common
Lipschitz constant. That `D` is the derivative of `α` is then one use of Gronwall's inequality
(`hasFDerivAt_of_flow`).

`IsSmoothFlow.conj` changes the time scale: it is used for geodesics, where a short time and a long
vector are the same as a long time and a short vector.
-/

open Metric Set Topology Asymptotics
open scoped NNReal

namespace SmoothCAT

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `α` is the flow of the vector field `F` for initial values in `O` and times in `(-ε, ε)`. It
stays in `W`. For times `t ≥ 0` it is differentiable in the initial value, with derivative `D`,
which is continuous and solves the linearized equation. -/
structure IsSmoothFlow (F : V → V) (W O : Set V) (ε : ℝ) (α : V → ℝ → V)
    (D : V → ℝ → V →L[ℝ] V) : Prop where
  init : ∀ ζ ∈ O, α ζ 0 = ζ
  mem : ∀ ζ ∈ O, ∀ t ∈ Ioo (-ε) ε, α ζ t ∈ W
  hasDerivAt : ∀ ζ ∈ O, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (α ζ) (F (α ζ t)) t
  init_D : ∀ ζ ∈ O, D ζ 0 = ContinuousLinearMap.id ℝ V
  hasDerivAt_D : ∀ ζ ∈ O, ∀ t ∈ Ioo (-ε) ε,
    HasDerivAt (D ζ) ((fderiv ℝ F (α ζ t)).comp (D ζ t)) t
  hasFDerivAt : ∀ ζ ∈ O, ∀ t ∈ Ico 0 ε, HasFDerivAt (fun ξ => α ξ t) (D ζ t) ζ
  continuousOn_D : ∀ t ∈ Ico 0 ε, ContinuousOn (fun ζ => D ζ t) O

/-- The remainder in the first order expansion of a map whose derivative is Lipschitz. -/
theorem norm_remainder_le {F : V → V} {s : Set V} (hs : Convex ℝ s) {K₂ : ℝ≥0}
    (hd : ∀ x ∈ s, DifferentiableAt ℝ F x) (hL : LipschitzOnWith K₂ (fderiv ℝ F) s) {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ K₂ * ‖y - x‖ ^ 2 := by
  have sub : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have b : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ K₂ * ‖y - x‖ := fun z hz =>
    (hL.norm_sub_le (sub hz) hx).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) K₂.coe_nonneg)
  have k := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z hz => hd z (sub hz)) b (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  exact k.trans_eq (by ring)

/-- If the solutions `α ξ` of `α' = F(α)` depend on the initial value `ξ` in a Lipschitz way, and
`D` solves the linearized equation along `α ζ`, then `D t` is the derivative of `ξ ↦ α ξ t`
at `ζ`. -/
theorem hasFDerivAt_of_flow {F : V → V} {s : Set V} (hs : Convex ℝ s) {K K₂ L : ℝ≥0}
    (hd : ∀ x ∈ s, DifferentiableAt ℝ F x) (hK : ∀ x ∈ s, ‖fderiv ℝ F x‖ ≤ K)
    (hL : LipschitzOnWith K₂ (fderiv ℝ F) s) {U : Set V} {ε : ℝ} {α : V → ℝ → V}
    {D : ℝ → V →L[ℝ] V} {ζ : V} (hU : U ∈ 𝓝 ζ) (h0 : ∀ ξ ∈ U, α ξ 0 = ξ)
    (hm : ∀ ξ ∈ U, ∀ t ∈ Ico 0 ε, α ξ t ∈ s)
    (hα : ∀ ξ ∈ U, ∀ t ∈ Ico 0 ε, HasDerivAt (α ξ) (F (α ξ t)) t)
    (hl : ∀ ξ ∈ U, ∀ t ∈ Ico 0 ε, ‖α ξ t - α ζ t‖ ≤ L * ‖ξ - ζ‖)
    (D0 : D 0 = ContinuousLinearMap.id ℝ V)
    (hD : ∀ t ∈ Ico 0 ε, HasDerivAt D ((fderiv ℝ F (α ζ t)).comp (D t)) t)
    {t : ℝ} (ht : t ∈ Ico 0 ε) : HasFDerivAt (fun ξ => α ξ t) (D t) ζ := by
  have hζ : ζ ∈ U := mem_of_mem_nhds hU
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = K + 1 := ⟨_, rfl⟩
  have K'1 : (K : ℝ) ≤ K' := by linarith
  have K'0 : K' ≠ 0 := by
    have := K.coe_nonneg
    linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id one_lt_two)
  refine IsBigO.of_bound (K₂ * L ^ 2 / K' * (Real.exp (K' * t) - 1)) ?_
  have near : ∀ᶠ h in 𝓝 (0 : V), ζ + h ∈ U := by
    have c : Filter.Tendsto (fun h : V => ζ + h) (𝓝 0) (𝓝 (ζ + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at c
    exact c hU
  filter_upwards [near] with h hh
  let w : ℝ → V := fun τ => α (ζ + h) τ - α ζ τ - D τ h
  let w' : ℝ → V := fun τ => F (α (ζ + h) τ) - F (α ζ τ) - fderiv ℝ F (α ζ τ) (D τ h)
  have sub : ∀ τ ∈ Icc 0 t, τ ∈ Ico 0 ε := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have dw : ∀ τ ∈ Icc 0 t, HasDerivAt w (w' τ) τ := by
    intro τ hτ
    have d3 := (hD τ (sub τ hτ)).clm_apply (hasDerivAt_const τ h)
    have d4 : HasDerivAt w _ τ := ((hα _ hh τ (sub τ hτ)).sub (hα _ hζ τ (sub τ hτ))).sub d3
    refine d4.congr_deriv ?_
    simp [w']
  have bd : ∀ τ ∈ Ico 0 t, ‖w' τ‖ ≤ K' * ‖w τ‖ + K₂ * (L * ‖h‖) ^ 2 := by
    intro τ hτ
    have hτ' := sub τ ⟨hτ.1, hτ.2.le⟩
    have m1 := hm _ hh τ hτ'
    have m2 := hm _ hζ τ hτ'
    have e : w' τ = fderiv ℝ F (α ζ τ) (w τ) +
        (F (α (ζ + h) τ) - F (α ζ τ) - fderiv ℝ F (α ζ τ) (α (ζ + h) τ - α ζ τ)) := by
      simp only [w, w', map_sub]
      abel
    have b1 : ‖fderiv ℝ F (α ζ τ) (w τ)‖ ≤ K' * ‖w τ‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ ((hK _ m2).trans K'1) _
    have b2 := norm_remainder_le hs hd hL m2 m1
    have b3 : ‖α (ζ + h) τ - α ζ τ‖ ≤ L * ‖h‖ := by
      have := hl _ hh τ hτ'
      rwa [add_sub_cancel_left] at this
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add b1 (b2.trans ?_))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b3 2) K₂.coe_nonneg
  have w0 : ‖w 0‖ ≤ 0 := by simp [w, h0 _ hh, h0 _ hζ, D0]
  have g := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun τ hτ => (dw τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (dw τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt) w0 bd t ⟨ht.1, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 K'0] at g
  simp only [zero_mul, zero_add, sub_zero] at g
  rw [norm_pow, norm_norm]
  exact g.trans_eq (by ring)

/-- **Differentiable dependence on the initial value.** -/
theorem exists_isSmoothFlow [CompleteSpace V] {F : V → V} {ζ₀ : V} (hF : ContDiffAt ℝ 2 F ζ₀)
    {U : Set V} (hU : U ∈ 𝓝 ζ₀) :
    ∃ a > 0, ∃ r > 0, ∃ ε > 0, ∃ α D, ball ζ₀ a ⊆ U ∧
      (∃ K : ℝ≥0, LipschitzOnWith K F (ball ζ₀ a)) ∧
      IsSmoothFlow F (ball ζ₀ a) (ball ζ₀ r) ε α D := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) ζ₀ := hF.fderiv_right one_add_one_eq_two.le
  obtain ⟨K₂, _, hs₂, hL₂⟩ := h1.exists_lipschitzOnWith
  have e1 : ∀ᶠ z in 𝓝 ζ₀, DifferentiableAt ℝ F z :=
    (hF.eventually two_ne_infty).mono fun z hz => hz.differentiableAt two_ne_zero
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ≥0, K = ‖fderiv ℝ F ζ₀‖₊ + 1 := ⟨_, rfl⟩
  have e2 : ∀ᶠ z in 𝓝 ζ₀, ‖fderiv ℝ F z‖₊ < K :=
    h1.continuousAt.nnnorm.tendsto.eventually_lt_const (by rw [hKdef]; exact lt_add_one _)
  obtain ⟨a, a0, ha⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hU (Filter.inter_mem hs₂ (e1.and e2)))
  have hd : ∀ x ∈ ball ζ₀ a, DifferentiableAt ℝ F x := fun x hx => (ha hx).2.2.1
  have hK : ∀ x ∈ ball ζ₀ a, ‖fderiv ℝ F x‖₊ ≤ K := fun x hx => (ha hx).2.2.2.le
  have hL : LipschitzOnWith K₂ (fderiv ℝ F) (ball ζ₀ a) := hL₂.mono fun x hx => (ha hx).2.1
  let P : V × (V →L[ℝ] V) → V × (V →L[ℝ] V) := fun p => (F p.1, (fderiv ℝ F p.1).comp p.2)
  obtain ⟨i, hi⟩ : ∃ i : V →L[ℝ] V, i = ContinuousLinearMap.id ℝ V := ⟨_, rfl⟩
  have hP : ContDiffAt ℝ 1 P (ζ₀, i) :=
    (ContDiffAt.fst' (hF.of_le one_le_two)).prodMk ((ContDiffAt.fst' h1).clm_comp contDiffAt_snd)
  obtain ⟨ε₁, ε₁0, _, r₁, _, _, r₁0, pl⟩ := IsPicardLindelof.of_contDiffAt_one hP
  obtain ⟨β, hβ, L, hβL⟩ :=
    (pl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  simp only [zero_sub, zero_add] at hβ hβL
  have pd : ∀ ξ ζ : V, dist (ξ, i) (ζ, i) = dist ξ ζ := fun ξ ζ => by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  have L0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have r₁0' : (0 : ℝ) < r₁ := r₁0
  have base := hβ (ζ₀, i) (mem_closedBall_self r₁.coe_nonneg)
  have cb : ContinuousAt (β (ζ₀, i)) 0 :=
    ((base.2 0 ⟨by linarith, ε₁0.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith) ε₁0)).continuousAt
  obtain ⟨ε₂, ε₂0, hε₂⟩ := Metric.continuousAt_iff.1 cb (a / 2) (by linarith)
  obtain ⟨r, r0, rr₁, hr⟩ : ∃ r > 0, r ≤ (r₁ : ℝ) ∧ L * r ≤ a / 2 := by
    refine ⟨min r₁ (a / (2 * (L + 1))), lt_min r₁0' (by positivity), min_le_left _ _, ?_⟩
    calc (L : ℝ) * min (r₁ : ℝ) (a / (2 * (L + 1))) ≤ (L + 1) * (a / (2 * (L + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by linarith)
      _ = a / 2 := by field_simp
  have pm : ∀ ζ ∈ ball ζ₀ r, (ζ, i) ∈ closedBall (ζ₀, i) (r₁ : ℝ) := fun ζ hζ => by
    rw [mem_closedBall, pd]
    exact (mem_ball.1 hζ).le.trans rr₁
  have small : ∀ t ∈ Ioo (-min ε₁ ε₂) (min ε₁ ε₂), t ∈ Ioo (-ε₁) ε₁ ∧ |t| < ε₂ := by
    intro t ht
    have h := abs_lt.2 ht
    exact ⟨abs_lt.1 (h.trans_le (min_le_left _ _)), h.trans_le (min_le_right _ _)⟩
  have lip : ∀ ξ ∈ ball ζ₀ r, ∀ ζ ∈ ball ζ₀ r, ∀ t ∈ Ioo (-min ε₁ ε₂) (min ε₁ ε₂),
      dist (β (ξ, i) t) (β (ζ, i) t) ≤ L * dist ξ ζ := by
    intro ξ hξ ζ hζ t ht
    have := (hβL t (Ioo_subset_Icc_self (small t ht).1)).dist_le_mul _ (pm ξ hξ) _ (pm ζ hζ)
    rwa [pd] at this
  have der : ∀ ζ ∈ ball ζ₀ r, ∀ t ∈ Ioo (-min ε₁ ε₂) (min ε₁ ε₂),
      HasDerivAt (β (ζ, i)) (P (β (ζ, i) t)) t := by
    intro ζ hζ t ht
    have h := (small t ht).1
    exact ((hβ _ (pm ζ hζ)).2 t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
  have ini : ∀ ζ ∈ ball ζ₀ r, β (ζ, i) 0 = (ζ, i) := fun ζ hζ => (hβ _ (pm ζ hζ)).1
  have mem : ∀ ζ ∈ ball ζ₀ r, ∀ t ∈ Ioo (-min ε₁ ε₂) (min ε₁ ε₂),
      (β (ζ, i) t).1 ∈ ball ζ₀ a := by
    intro ζ hζ t ht
    have k1 := lip ζ hζ ζ₀ (mem_ball_self r0) t ht
    have k2 : dist (β (ζ₀, i) t) (β (ζ₀, i) 0) < a / 2 :=
      hε₂ (by rw [Real.dist_0_eq_abs]; exact (small t ht).2)
    rw [ini ζ₀ (mem_ball_self r0)] at k2
    have k3 : dist (β (ζ, i) t).1 ζ₀ ≤ dist (β (ζ, i) t) (ζ₀, i) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have k4 := dist_triangle (β (ζ, i) t) (β (ζ₀, i) t) (ζ₀, i)
    have k5 : L * dist ζ ζ₀ ≤ L * r := mul_le_mul_of_nonneg_left (mem_ball.1 hζ).le L0
    rw [mem_ball]
    linarith
  have ε0 : 0 < min ε₁ ε₂ := lt_min ε₁0 ε₂0
  have pos : ∀ t ∈ Ico 0 (min ε₁ ε₂), t ∈ Ioo (-min ε₁ ε₂) (min ε₁ ε₂) := fun t ht =>
    ⟨(neg_neg_of_pos ε0).trans_le ht.1, ht.2⟩
  have dα : ∀ ζ ∈ ball ζ₀ r, ∀ t ∈ Ioo (-min ε₁ ε₂) (min ε₁ ε₂),
      HasDerivAt (fun τ => (β (ζ, i) τ).1) (F (β (ζ, i) t).1) t := fun ζ hζ t ht =>
    (ContinuousLinearMap.fst ℝ V (V →L[ℝ] V)).hasFDerivAt.comp_hasDerivAt t (der ζ hζ t ht)
  have dD : ∀ ζ ∈ ball ζ₀ r, ∀ t ∈ Ioo (-min ε₁ ε₂) (min ε₁ ε₂),
      HasDerivAt (fun τ => (β (ζ, i) τ).2)
        ((fderiv ℝ F (β (ζ, i) t).1).comp (β (ζ, i) t).2) t := fun ζ hζ t ht =>
    (ContinuousLinearMap.snd ℝ V (V →L[ℝ] V)).hasFDerivAt.comp_hasDerivAt t (der ζ hζ t ht)
  refine ⟨a, a0, r, r0, min ε₁ ε₂, ε0, fun ζ t => (β (ζ, i) t).1, fun ζ t => (β (ζ, i) t).2,
    fun x hx => (ha hx).1, ⟨K, (convex_ball ζ₀ a).lipschitzOnWith_of_nnnorm_fderiv_le hd hK⟩, ?_⟩
  constructor
  · intro ζ hζ
    exact congrArg Prod.fst (ini ζ hζ)
  · exact mem
  · exact dα
  · intro ζ hζ
    exact (congrArg Prod.snd (ini ζ hζ)).trans hi
  · exact dD
  · intro ζ hζ t ht
    refine hasFDerivAt_of_flow (convex_ball ζ₀ a) hd
      (fun x hx => NNReal.coe_le_coe.2 (hK x hx)) hL (L := L)
      (isOpen_ball.mem_nhds hζ) (α := fun ζ t => (β (ζ, i) t).1)
      (D := fun t => (β (ζ, i) t).2) (fun ξ hξ =>
        congrArg Prod.fst (ini ξ hξ)) (fun ξ hξ t ht => mem ξ hξ t (pos t ht))
      (fun ξ hξ t ht => dα ξ hξ t (pos t ht)) (fun ξ hξ t ht => ?_)
      ((congrArg Prod.snd (ini ζ hζ)).trans hi) (fun t ht => dD ζ hζ t (pos t ht)) ht
    rw [← dist_eq_norm, ← dist_eq_norm]
    refine le_trans ?_ (lip ξ hξ ζ hζ t (pos t ht))
    rw [Prod.dist_eq]
    exact le_max_left _ _
  · intro t ht
    refine LipschitzOnWith.continuousOn (K := L) (lipschitzOnWith_iff_dist_le_mul.2 ?_)
    intro ξ hξ ζ hζ
    refine le_trans ?_ (lip ξ hξ ζ hζ t (pos t ht))
    rw [Prod.dist_eq]
    exact le_max_right _ _

/-- A solution that starts in `O` and stays in `W` is given by the flow. -/
theorem IsSmoothFlow.eq_of_hasDerivAt {F : V → V} {W O : Set V} {ε : ℝ} {α : V → ℝ → V}
    {D : V → ℝ → V →L[ℝ] V} (h : IsSmoothFlow F W O ε α D) {K : ℝ≥0} (hK : LipschitzOnWith K F W)
    {γ : ℝ → V} {τ : ℝ} (hτ : τ < ε) (h0 : γ 0 ∈ O) (hm : ∀ t ∈ Icc 0 τ, γ t ∈ W)
    (hγ : ∀ t ∈ Icc 0 τ, HasDerivAt γ (F (γ t)) t) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    γ t = α (γ 0) t := by
  have small : ∀ t ∈ Icc 0 τ, t ∈ Ioo (-ε) ε := fun t ht =>
    ⟨by have := ht.1.trans ht.2; linarith [ht.1], ht.2.trans_lt hτ⟩
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => W) (K := K)
    (fun _ _ => hK) (fun t ht => (hγ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hγ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hm t (Ico_subset_Icc_self ht))
    (fun t ht => (h.hasDerivAt _ h0 t (small t ht)).continuousAt.continuousWithinAt)
    (fun t ht => (h.hasDerivAt _ h0 t (small t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht => h.mem _ h0 t (small t (Ico_subset_Icc_self ht))) (h.init _ h0).symm ht

/-- A smaller set of initial values. -/
theorem IsSmoothFlow.mono {F : V → V} {W O O' : Set V} {ε : ℝ} {α : V → ℝ → V}
    {D : V → ℝ → V →L[ℝ] V} (h : IsSmoothFlow F W O ε α D) (hO : O' ⊆ O) :
    IsSmoothFlow F W O' ε α D where
  init ζ hζ := h.init ζ (hO hζ)
  mem ζ hζ := h.mem ζ (hO hζ)
  hasDerivAt ζ hζ := h.hasDerivAt ζ (hO hζ)
  init_D ζ hζ := h.init_D ζ (hO hζ)
  hasDerivAt_D ζ hζ := h.hasDerivAt_D ζ (hO hζ)
  hasFDerivAt ζ hζ := h.hasFDerivAt ζ (hO hζ)
  continuousOn_D t ht := (h.continuousOn_D t ht).mono hO

/-- **Change of the time scale.** If `S⁻¹ (c F(S ζ)) = F ζ`, then `(ζ, t) ↦ S⁻¹ (α (S ζ) (c t))` is
again the flow of `F`, for times up to `ε / c`. -/
theorem IsSmoothFlow.conj {F : V → V} {W O : Set V} {ε : ℝ} {α : V → ℝ → V}
    {D : V → ℝ → V →L[ℝ] V} (h : IsSmoothFlow F W O ε α D) (S : V ≃L[ℝ] V) {c : ℝ} (c0 : 0 < c)
    (hS : ∀ ζ, S.symm (c • F (S ζ)) = F ζ) (hd : ∀ x ∈ W, DifferentiableAt ℝ F x) :
    IsSmoothFlow F (S ⁻¹' W) (S ⁻¹' O) (ε / c) (fun ζ t => S.symm (α (S ζ) (c * t)))
      (fun ζ t => (S.symm : V →L[ℝ] V).comp ((D (S ζ) (c * t)).comp (S : V →L[ℝ] V))) := by
  have time : ∀ t ∈ Ioo (-(ε / c)) (ε / c), c * t ∈ Ioo (-ε) ε := by
    rintro t ⟨t1, t2⟩
    rw [lt_div_iff₀ c0] at t2
    rw [← neg_div, div_lt_iff₀ c0] at t1
    exact ⟨by linarith, by linarith⟩
  have time' : ∀ t ∈ Ico 0 (ε / c), c * t ∈ Ico 0 ε := by
    rintro t ⟨t1, t2⟩
    rw [lt_div_iff₀ c0] at t2
    exact ⟨mul_nonneg c0.le t1, by linarith⟩
  have scale : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => c * τ) c t := fun t => by
    simpa using (hasDerivAt_id t).const_mul c
  have hS' : ∀ ζ, S.symm (c • F ζ) = F (S.symm ζ) := fun ζ => by
    rw [← hS (S.symm ζ), S.apply_symm_apply]
  have hSd : ∀ ζ ∈ W, fderiv ℝ F (S.symm ζ) =
      (S.symm : V →L[ℝ] V).comp ((c • fderiv ℝ F ζ).comp (S : V →L[ℝ] V)) := by
    intro ζ hζ
    have d1 : HasFDerivAt F (fderiv ℝ F ζ) (S (S.symm ζ)) := by
      rw [S.apply_symm_apply]
      exact (hd ζ hζ).hasFDerivAt
    have d2 := (d1.comp (S.symm ζ) S.hasFDerivAt).const_smul c
    have d3 := S.symm.hasFDerivAt.comp (S.symm ζ) d2
    have d4 : HasFDerivAt F ((S.symm : V →L[ℝ] V).comp (c • (fderiv ℝ F ζ).comp
        (S : V →L[ℝ] V))) (S.symm ζ) := by
      refine d3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ => ?_)
      exact (hS ξ).symm
    rw [d4.fderiv]
    exact ContinuousLinearMap.ext fun v => rfl
  constructor
  · intro ζ hζ
    simp only [mul_zero, h.init (S ζ) hζ, S.symm_apply_apply]
  · intro ζ hζ t ht
    show S (S.symm (α (S ζ) (c * t))) ∈ W
    rw [S.apply_symm_apply]
    exact h.mem (S ζ) hζ _ (time t ht)
  · intro ζ hζ t ht
    have d1 := (h.hasDerivAt (S ζ) hζ _ (time t ht)).scomp t (scale t)
    have d2 := S.symm.hasFDerivAt.comp_hasDerivAt t d1
    refine d2.congr_deriv ?_
    exact hS' _
  · intro ζ hζ
    ext v
    simp [h.init_D (S ζ) hζ]
  · intro ζ hζ t ht
    have d1 := (h.hasDerivAt_D (S ζ) hζ _ (time t ht)).scomp t (scale t)
    let T : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
      (ContinuousLinearMap.compL ℝ V V V (S.symm : V →L[ℝ] V)).comp
        ((ContinuousLinearMap.compL ℝ V V V).flip (S : V →L[ℝ] V))
    have d2 : HasDerivAt (fun τ => (S.symm : V →L[ℝ] V).comp
        ((D (S ζ) (c * τ)).comp (S : V →L[ℝ] V))) _ t := T.hasFDerivAt.comp_hasDerivAt t d1
    refine d2.congr_deriv ?_
    rw [hSd _ (h.mem (S ζ) hζ _ (time t ht))]
    ext v
    simp [T]
  · intro ζ hζ t ht
    have d1 := (h.hasFDerivAt (S ζ) hζ _ (time' t ht)).comp ζ S.hasFDerivAt
    exact S.symm.hasFDerivAt.comp ζ d1
  · intro t ht
    have c1 := (h.continuousOn_D _ (time' t ht)).comp S.continuous.continuousOn
      (fun ζ (hζ : ζ ∈ S ⁻¹' O) => hζ)
    exact continuousOn_const.clm_comp (c1.clm_comp continuousOn_const)

end SmoothCAT
