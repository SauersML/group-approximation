import GroupApproximation.Growth.Line.Limit
import GroupApproximation.Growth.Line.Process

/-!
# The process on the line exists

`exists_process`: for every rule with countably many slow and local clocks there is a process that makes
the move of a clock at the rate of this clock, from every start.  Its paths are constant for a while after
every time, at each site, and it has the martingale property for functions of finitely many heights.

`lineExists`: in particular the growth process on the line exists.

The process is the front after the rings of independent Poisson clocks.  For finitely many clocks the
martingale property is `IsState.martingale`; the fronts for growing finite sets of clocks become constant
(`exists_limit_front`), so it holds in the limit as well, by dominated convergence.  This is the graphical
construction of T. E. Harris (1972, 1978).
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace GroupApproximation.Growth

namespace Line

/-- A product of bounded functions along a path has a bound that does not depend on the path. -/
theorem exists_past_le {Ω : Type*} (L : List ((Front → ℝ) × ℝ≥0)) (hL : ∀ g ∈ L, FewSites g.1) :
    ∃ D, ∀ (X : ℝ≥0 → Ω → Front) (ω : Ω), |past X L ω| ≤ D := by
  induction L with
  | nil => exact ⟨1, fun X ω ↦ by rw [past, List.map_nil, List.prod_nil, abs_one]⟩
  | cons g L ih =>
    obtain ⟨D, hD⟩ := ih fun g' hg' ↦ hL g' (List.mem_cons_of_mem _ hg')
    obtain ⟨⟨C, hC⟩, -⟩ := hL g List.mem_cons_self
    refine ⟨C * D, fun X ω ↦ ?_⟩
    rw [past_cons, abs_mul]
    exact mul_le_mul (hC _) (hD X ω) (abs_nonneg _) ((abs_nonneg _).trans (hC (X g.2 ω)))

/-- **The process with countably many slow and local clocks.** -/
theorem exists_process {J : Type*} [Countable J] {R : Rings Front J} {b l : ℕ} {M : ℝ}
    (hR : IsShort R b l M) (h₀ : Front) :
    ∃ (P : Measure (J × ℕ → Reading)) (X : ℝ≥0 → (J × ℕ → Reading) → Front),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧ (∀ᵐ ω ∂P, X 0 ω = h₀) ∧
      (∀ ω t (x : ℤ), ∀ᶠ s in 𝓝[>] t, X s ω x = X t ω x) ∧
      ∀ (G gen : Front → ℝ) (B : Finset J), FewSites G → FewSites gen →
        (∀ A, B ⊆ A → ∀ h, ∑ j ∈ A, part R j G h = gen h) →
        ∀ s t : ℝ≥0, s ≤ t → ∀ L : List ((Front → ℝ) × ℝ≥0),
          (∀ g ∈ L, FewSites g.1 ∧ g.2 ≤ s) →
            ∫ ω, (G (X t ω) - G (X s ω) - ∫ r in (s : ℝ)..t, gen (X r.toNNReal ω)) *
              past X L ω ∂P = 0 := by
  classical
  obtain ⟨A, Y, Z, S, hA, hY, hZ, hSm, hS, hS', hlim⟩ := exists_limit_front hR h₀
  obtain ⟨X, hX⟩ : ∃ X : ℝ≥0 → (J × ℕ → Reading) → Front,
      ∀ t ω, X t ω = if ω ∈ S then Z (((t : ℝ), true), ω) else h₀ := ⟨_, fun _ _ ↦ rfl⟩
  have hXm : ∀ t, Measurable (X t) := fun t ↦ by
    have h1 : X t = fun ω ↦ if ω ∈ S then Z (((t : ℝ), true), ω) else h₀ := funext (hX t)
    rw [h1]
    exact Measurable.ite (p := fun ω ↦ ω ∈ S) hSm (hZ.comp measurable_prodMk_left) measurable_const
  have hXlim : ∀ ω ∈ S, ∀ (T : ℕ) (x : ℤ), ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      Y n ((t : ℝ), true) ω x = X t ω x := fun ω hω T x ↦ (hlim ω hω T x).mono fun n h t ht ↦ by
    rw [hX, if_pos hω]
    exact h ((t : ℝ), true) ht
  have hfew : ∀ F : Front → ℝ, FewSites F → ∀ ω ∈ S, ∀ T : ℕ, ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      F (Y n ((t : ℝ), true) ω) = F (X t ω) := by
    rintro F ⟨-, U, hU⟩ ω hω T
    filter_upwards [(eventually_all_finset U).2 fun x _ ↦ hXlim ω hω T x] with n h t ht
    exact hU _ _ fun x hx ↦ h x hx t ht
  refine ⟨field (times R), X, inferInstance, hXm, ?_, fun ω t x ↦ ?_, ?_⟩
  · -- before the first rings
    filter_upwards [hS] with ω hω
    refine Subtype.ext (funext fun x ↦ ?_)
    obtain ⟨n, hn⟩ := (hXlim ω hω 0 x).exists
    have h1 := hn 0 (by rw [NNReal.coe_zero, Nat.cast_zero])
    have h2 : Y n (((0 : ℝ≥0) : ℝ), true) ω = h₀ :=
      (hY n).none _ ω (hS' ω hω).1 fun e _ v hv hb ↦ by
        have h3 := before_true.1 hb
        have h4 := (hS' ω hω).2 e v hv
        rw [NNReal.coe_zero] at h3
        exact absurd ((Nat.cast_nonneg e.2).trans_lt h4) (not_lt_of_ge h3)
    rw [h2] at h1
    exact h1.symm
  · -- no ring for a while
    by_cases hω : ω ∈ S
    · obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ)
      obtain ⟨n, hn⟩ := (hXlim ω hω T x).exists
      have h1 : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ) < T :=
        ((NNReal.continuous_coe.tendsto t).eventually (eventually_lt_nhds hT)).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [(hY n).eventually_eq (hS' ω hω).1 t, h1] with s h2 h3
      rw [← hn s h3.le, ← hn t hT.le, h2]
    · exact Eventually.of_forall fun s ↦ by rw [hX, hX, if_neg hω, if_neg hω]
  · -- the martingale property
    intro G gen B hG hgen hB s t hst L hL
    have hs : (0 : ℝ) ≤ s := s.2
    have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
    have hGm : Measurable G := measurable_of_sites hG.2.choose_spec
    have hgenm : Measurable gen := measurable_of_sites hgen.2.choose_spec
    obtain ⟨C, hC⟩ := hG.1
    obtain ⟨C', hC'⟩ := hgen.1
    obtain ⟨D, hD⟩ := exists_past_le (Ω := J × ℕ → Reading) L fun g hg ↦ (hL g hg).1
    have hYm : ∀ (n : ℕ) (r : ℝ), Measurable fun ω ↦ Y n (r, true) ω := fun n r ↦
      (hY n).measurable.comp measurable_prodMk_left
    have hW : ∀ n, Measurable (past (fun (t : ℝ≥0) ω ↦ Y n ((t : ℝ), true) ω) L) := fun n ↦
      measurable_past (fun t ↦ hYm n t) L fun g hg ↦ (hL g hg).1
    -- finitely many clocks
    have h1 : ∀ᶠ n in atTop, ∫ ω, (G (Y n ((t : ℝ), true) ω) - G (Y n ((s : ℝ), true) ω) -
        ∫ r in (s : ℝ)..t, gen (Y n (r, true) ω)) *
          past (fun (t : ℝ≥0) ω ↦ Y n ((t : ℝ), true) ω) L ω ∂field (times R) = 0 := by
      filter_upwards [hA B, eventually_ge_atTop T] with n hn hnT
      have h2 := (hY n).martingale hR.rate_nonneg hR.measurable_move hGm hC (hW n) (hD _) hs hst'
        (hT.trans (Nat.cast_le.2 hnT)) fun ω hω e i h ↦ by
          refine congrArg List.prod (List.map_congr_left fun g hg ↦ congrArg g.1 ?_)
          refine (hY n).drop hω fun h3 ↦ ?_
          exact absurd ((before_true.1 h3).trans (NNReal.coe_le_coe.2 (hL g hg).2)) (not_le_of_gt h)
      simp only [hB (A n) hn] at h2
      exact h2
    -- the limit
    have h3 : ∀ᵐ ω ∂field (times R), Tendsto (fun n ↦
        (G (Y n ((t : ℝ), true) ω) - G (Y n ((s : ℝ), true) ω) -
          ∫ r in (s : ℝ)..t, gen (Y n (r, true) ω)) *
            past (fun (t : ℝ≥0) ω ↦ Y n ((t : ℝ), true) ω) L ω) atTop
        (𝓝 ((G (X t ω) - G (X s ω) - ∫ r in (s : ℝ)..t, gen (X r.toNNReal ω)) * past X L ω)) := by
      filter_upwards [hS] with ω hω
      have h4 : ∀ᶠ n in atTop, ∀ g ∈ {g | g ∈ L}, g.1 (Y n ((g.2 : ℝ), true) ω) = g.1 (X g.2 ω) :=
        (eventually_all_finite (List.finite_toSet L)).2 fun g hg ↦
          (hfew g.1 (hL g hg).1 ω hω T).mono fun n h ↦
            h g.2 ((NNReal.coe_le_coe.2 (hL g hg).2).trans (hst'.trans hT))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hfew G hG ω hω T, hfew gen hgen ω hω T, h4] with n h5 h6 h7
      have h8 : past (fun (t : ℝ≥0) ω ↦ Y n ((t : ℝ), true) ω) L ω = past X L ω :=
        congrArg List.prod (List.map_congr_left fun g hg ↦ h7 g hg)
      have h9 : ∫ r in (s : ℝ)..t, gen (Y n (r, true) ω) =
          ∫ r in (s : ℝ)..t, gen (X r.toNNReal ω) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hst'] at hr
        have h10 : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (hs.trans hr.1)
        have h11 := h6 r.toNNReal (by
          rw [h10]
          exact hr.2.trans hT)
        rw [h10] at h11
        exact h11
      rw [h5 t hT, h5 s (hst'.trans hT), h8, h9]
    -- dominated convergence
    have h4 : ∀ (n : ℕ) (ω : J × ℕ → Reading), ‖(G (Y n ((t : ℝ), true) ω) -
        G (Y n ((s : ℝ), true) ω) - ∫ r in (s : ℝ)..t, gen (Y n (r, true) ω)) *
          past (fun (t : ℝ≥0) ω ↦ Y n ((t : ℝ), true) ω) L ω‖ ≤
            (C + C + C' * |(t : ℝ) - s|) * D := fun n ω ↦ by
      have h5 : |G (Y n ((t : ℝ), true) ω) - G (Y n ((s : ℝ), true) ω)| ≤ C + C :=
        (Rings.abs_sub_le_add _ _).trans (add_le_add (hC _) (hC _))
      have h6 : ‖∫ r in (s : ℝ)..t, gen (Y n (r, true) ω)‖ ≤ C' * |(t : ℝ) - s| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ by
          rw [Real.norm_eq_abs]
          exact hC' _
      rw [Real.norm_eq_abs] at h6
      have h7 := (Rings.abs_sub_le_add (G (Y n ((t : ℝ), true) ω) - G (Y n ((s : ℝ), true) ω))
        (∫ r in (s : ℝ)..t, gen (Y n (r, true) ω))).trans (add_le_add h5 h6)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h7 (hD _ ω) (abs_nonneg _) ((abs_nonneg _).trans h7)
    have h5 : ∀ n, Measurable fun ω ↦ ∫ r in (s : ℝ)..t, gen (Y n (r, true) ω) := fun n ↦ by
      have h6 : Measurable (Function.uncurry fun (ω : J × ℕ → Reading) (r : ℝ) ↦
          gen (Y n (r, true) ω)) :=
        hgenm.comp ((hY n).measurable.comp
          ((measurable_snd.prodMk measurable_const).prodMk measurable_fst))
      simp only [intervalIntegral.integral_of_le hst']
      exact h6.stronglyMeasurable.integral_prod_right.measurable
    have h6 := tendsto_integral_of_dominated_convergence (μ := field (times R))
      (fun _ ↦ (C + C + C' * |(t : ℝ) - s|) * D)
      (fun n ↦ ((((hGm.comp (hYm n t)).sub (hGm.comp (hYm n s))).sub (h5 n)).mul
        (hW n)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall (h4 n)) h3
    exact tendsto_nhds_unique h6 (tendsto_const_nhds.congr' (h1.mono fun n h ↦ h.symm))

end Line

/-- **The growth process on the line exists**, from every start. -/
theorem lineExists : LineExists := by
  intro m c k h₀ hc hk
  have hp : 0 ≤ 1 + c := by linarith
  obtain ⟨P, X, h1, h2, h3, h4, h5⟩ := Line.exists_process (Line.lineRule_short m hp hc hk) h₀
  refine ⟨_, _, P, X, h1, h2, h3, h4, fun G hG s t hst L hL ↦ ?_⟩
  obtain ⟨⟨C, hC⟩, S, hS⟩ := hG
  obtain ⟨B, hB⟩ := Line.sum_part_eq m (1 + c) c k hS
  obtain ⟨S', _, hS'⟩ := Line.exists_agree m hp hc hk S 1
  exact h5 G (lineGen m (1 + c) c k G) B ⟨⟨C, hC⟩, S, hS⟩
    ⟨⟨_, fun h ↦ Line.lineGen_pow_le m hp hc hk hS hC 1 h⟩, S', (hS' G hS).1⟩ hB s t hst L hL

end GroupApproximation.Growth
