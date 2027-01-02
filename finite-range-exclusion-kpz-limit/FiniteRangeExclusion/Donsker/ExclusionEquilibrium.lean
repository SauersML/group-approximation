/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Stationary
public import FiniteRangeExclusion.Bridge.Invariance

/-!
# The equilibrium limit from fixed starts

`equilibriumStatement_of_everyStart`: the equilibrium statement for all exclusion processes with
drift follows from the statement for every start and from the existence of the limit objects. The
ingredients are Donsker's theorem for the start, the invariance of the fair law (which gives
tightness at each time) and the passage from fixed to random starts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

theorem chainMean_const (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) (c : ℝ) :
    ∀ (n : ℕ) (d : Fin n → ℝ), (∀ i, IsMarkovKernel (κ (d i))) → ∀ h : C(ℝ, ℝ),
      chainMean κ n d h (fun _ => c) = c := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro d hd h
    have := hd 0
    unfold chainMean
    simp only [ih (Fin.tail d) fun i => hd i.succ]
    simp

theorem chainMean_const_mul (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) (c : ℝ) :
    ∀ (n : ℕ) (d : Fin n → ℝ) (h : C(ℝ, ℝ)) (F : (Fin n → C(ℝ, ℝ)) → ℝ),
      chainMean κ n d h (fun r => c * F r) = c * chainMean κ n d h F := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro d h F
    unfold chainMean
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun g => ih _ _ _)

/-- Almost surely every waiting time is positive. -/
theorem ae_wait_pos : ∀ᵐ ω ∂(clockLaw ℤ), ∀ q : ℤ × ℤ × ℕ, 0 < (ω q).1 := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [ae_all_iff]
  intro q
  have h0 : ∀ᵐ x ∂(expMeasure 1), (0 : ℝ) < x := by
    rw [ae_iff]
    have hs : MeasurableSet {x : ℝ | ¬ 0 < x} := (measurableSet_lt measurable_const
      measurable_id).compl
    rw [← lintegral_indicator_one hs, Bridge.lintegral_expMeasure (measurable_one.indicator hs),
      setLIntegral_congr_fun measurableSet_Ioi (g := 0), lintegral_zero_fun]
    intro x hx
    have : x ∉ {x : ℝ | ¬ 0 < x} := fun h => h hx
    simp only [indicator_of_notMem this, mul_zero, Pi.zero_apply]
  have h1 : ∀ᵐ p ∂((expMeasure 1).prod (volume : Measure unitInterval)), (0 : ℝ) < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae h0
  have h2 := measurePreserving_eval_infinitePi
    (fun _ : ℤ × ℤ × ℕ => (expMeasure 1).prod (volume : Measure unitInterval)) q
  exact h2.quasiMeasurePreserving.ae h1

/-- No ring happens up to time `0`. -/
theorem state_zero {p : ℤ →₀ ℝ≥0} (hp : p.support.Nonempty) {ω : Marks ℤ}
    (hω : ∀ q : ℤ × ℤ × ℕ, 0 < (ω q).1) (η : Config) :
    state (exclusion p) ω 0 η = (η, 0) := by
  have bp : 0 < (exclusion p).bound := by
    obtain ⟨v, hv⟩ := hp
    change 0 < ∑ v ∈ p.support, (p v : ℝ)
    refine Finset.sum_pos (fun v hv => ?_) ⟨v, hv⟩
    exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv))
  have run : ∀ N, runFinite (exclusion p) ω N 0 η = (η, 0) := by
    intro N
    have empty : indexSet (exclusion p) ω N 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => ?_
      have : 0 < ringTime (exclusion p) ω q.1 q.2.1 q.2.2 :=
        div_pos (Finset.sum_pos (fun k _ => hω _) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩) bp
      exact absurd hq.1 (not_le.2 this)
    have l : ringList (exclusion p) ω N 0 = [] := by
      rw [ringList_eq_iff]
      refine Or.inl ⟨?_, fun q => ?_, List.Pairwise.nil⟩
      · rw [empty]
        exact finite_empty
      · rw [empty]
        simp
    rw [runFinite_eq_runList, l]
    rfl
  unfold state
  simp only [run]
  exact tendsto_const_nhds.limUnder_eq

/-- **The equilibrium limit from fixed starts** of the same process, for positive drift. -/
theorem equilibriumLimit_of_everyStartAt {p : ℤ →₀ ℝ≥0} (H : EveryStartAt p)
    (hp : 0 < drift p) :
    EquilibriumLimit (exclusion p) (drift p) := by
  intro κ hκ β hβ n t ht0 htm
  have := isProbabilityMeasure_fairLaw
  have := isProbabilityMeasure_clockLaw ℤ
  have := hβ.1
  have supp : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [drift, h, Finset.sum_empty] at hp
    exact lt_irrefl 0 hp
  have hd : ∀ i : Fin n, IsMarkovKernel (κ (increments t i)) := by
    intro i
    refine (hκ _ ?_).markov
    unfold increments
    rcases i with ⟨i, hi⟩
    rcases i with _ | i
    · simpa using ht0 ⟨0, hi⟩
    · have e : (⟨i + 1, hi⟩ : Fin n).castSucc =
          (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n).succ := rfl
      rw [e, Fin.cons_succ]
      exact sub_pos.2 (htm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
  have := isMarkovKernel_chainKernel κ n (increments t) hd
  set Q : Measure (C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ))) :=
    β.compProd (chainKernel κ n (increments t)) with hQ
  set Z₀ : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) → Fin (n + 1) → C(ℝ, ℝ) := fun q => Fin.cons q.1 q.2
    with hZ₀
  have mZ : Measurable Z₀ := measurable_cons n
  have limit : ∀ G : (Fin (n + 1) → C(ℝ, ℝ)) → ℝ, Measurable G → ∀ M : ℝ, (∀ r, |G r| ≤ M) →
      ∫ q, G (Z₀ q) ∂Q = ∫ h, pathMeanFrom κ t h G ∂β := by
    intro G mG M bG
    have i : Integrable (fun q => G (Z₀ q)) Q :=
      Integrable.of_bound (mG.comp mZ).aestronglyMeasurable M (ae_of_all _ fun q => bG _)
    rw [hQ, Measure.integral_compProd (hQ ▸ i)]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    exact integral_chainKernel κ n (increments t) hd h (fun r => G (Fin.cons h r))
      (mG.comp (mZ.comp (measurable_const.prodMk measurable_id))) (fun r => bG _)
  -- values at finitely many points
  have fdd : ∀ s : Finset ℝ, ∀ G : (Fin (n + 1) × s → ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, G (fun q => heightVector (exclusion p) (drift p) T t ω q.1 q.2)
        ∂(fairLaw.prod (clockLaw ℤ))) atTop (𝓝 (∫ ω, G (fun q => Z₀ ω q.1 q.2) ∂Q)) := by
    intro s G
    obtain ⟨Ω, _, P, B, _, hB⟩ := exists_standardBM
    set e : Config → Config × ℤ := fun η => (η, 0) with he
    have me : MeasurableEmbedding e := measurableEmbedding_prod_mk_right 0
    have prob : IsProbabilityMeasure (fairLaw.map e) :=
      (Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).2 inferInstance
    set W₀ : Ω × Ω → (ℝ →ᵇ ℝ) := fun ω => wdiv (twoSided (√2) B ω) with hW₀
    have path := isRandomPath_twoSided hB (√2)
    have fl := fluct_twoSided hB (√2)
    have hC : (0 : ℝ) ≤ 272 * (√2) ^ 4 * (gaussFour + 3) := by
      have : 0 ≤ gaussFour := integral_nonneg fun x => by positivity
      positivity
    have mW₀ : AEStronglyMeasurable W₀ (P.prod P) := aestronglyMeasurable_wdiv path hC fl
    set N := Fintype.card (Fin n × s) with hN
    set ix : Fin N ≃ Fin n × s := (Fintype.equivFin (Fin n × s)).symm with hix
    set k := Fintype.card s with hk
    set jx : Fin k ≃ s := (Fintype.equivFin s).symm with hjx
    set Φ : (Fin N → ℝ) × (Fin k → ℝ) → (Fin (n + 1) × s → ℝ) := fun a q =>
      Fin.cases (motive := fun _ => ℝ) (-((1 + |(q.2 : ℝ)|) * a.2 (jx.symm q.2)))
        (fun i => a.1 (ix.symm (i, q.2))) q.1 with hΦ
    have cΦ : Continuous Φ := by
      refine continuous_pi fun q => ?_
      obtain ⟨m, x⟩ := q
      induction m using Fin.cases with
      | zero =>
        simp only [hΦ, Fin.cases_zero]
        exact (continuous_const.mul ((continuous_apply _).comp continuous_snd)).neg
      | succ i =>
        simp only [hΦ, Fin.cases_succ]
        exact (continuous_apply _).comp continuous_fst
    have even0 : ∀ T : ℝ, ∀ᵐ s ∂(fairLaw.map e), Even s.2 := fun _ =>
      me.ae_map_iff.2 (ae_of_all _ fun _ => Even.zero)
    have conv := randomStart_joint_of (m := n)
      (fun η a ha A hA h₀ hh κ hκ N => H η a ha A hA h₀ hh κ hκ n N)
      (fun _ => fairLaw.map e) (fun _ => id) (fun _ => measurable_id) (fun _ => prob) even0
      startW startW_apply (P.prod P) W₀ mW₀ (tendsto_startW_fair hB) κ hκ N k t ht0 htm
      (fun a => (ix a).1) (fun a => ((ix a).2 : ℝ)) (fun j => (jx j : ℝ))
      (G.compContinuous ⟨Φ, cΦ⟩)
    -- the limit
    set G' : (Fin (n + 1) → C(ℝ, ℝ)) → ℝ := fun r => G (fun q => r q.1 q.2) with hG'
    have mG' : Measurable G' := G.continuous.measurable.comp (measurable_pi_iff.2 fun q =>
      (continuous_eval_const (q.2 : ℝ)).measurable.comp (measurable_pi_apply q.1))
    have lim : ∫ ω, pathMeanFrom κ t (weightedStart (W₀ ω)) (fun r => (G.compContinuous ⟨Φ, cΦ⟩)
          (fun a => r (ix a).1.succ ((ix a).2 : ℝ), fun j => W₀ ω (jx j : ℝ))) ∂(P.prod P) =
        ∫ q, G (fun q' => Z₀ q q'.1 q'.2) ∂Q := by
      rw [show (∫ q, G (fun q' => Z₀ q q'.1 q'.2) ∂Q) = ∫ q, G' (Z₀ q) ∂Q from rfl,
        limit G' mG' ‖G‖ (fun r => by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _),
        IsBrownianLaw.unique hβ (isBrownianLaw_brownPath hB),
        integral_map (measurable_brownPath hB).aemeasurable]
      swap
      · have mF : Measurable fun q : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) => G' (Fin.cons q.1 q.2) :=
          mG'.comp mZ
        exact (stronglyMeasurable_chainMean κ n (increments t) hd (A := C(ℝ, ℝ)) id
          measurable_id _ mF).aestronglyMeasurable
      refine integral_congr_ae ?_
      filter_upwards [ae_wdiv_apply path hC fl] with ω hω
      have back : ∀ x : ℝ, -((1 + |x|) * W₀ ω x) = -twoSided (√2) B ω x := by
        intro x
        have w : (0 : ℝ) < 1 + |x| := by positivity
        change -((1 + |x|) * wdiv (twoSided (√2) B ω) x) = _
        rw [hω x, mul_div_cancel₀ _ w.ne']
      have ws : weightedStart (W₀ ω) = brownPath hB ω := by
        ext x
        exact back x
      rw [ws]
      unfold pathMeanFrom
      congr 1
      funext r
      change G (Φ (_, _)) = G (fun q => _)
      congr 1
      funext q
      obtain ⟨m, x⟩ := q
      induction m using Fin.cases with
      | zero =>
        simp only [hΦ, Fin.cases_zero, Fin.cons_zero, Equiv.apply_symm_apply]
        exact back x
      | succ i =>
        simp only [hΦ, Fin.cases_succ, Fin.cons_succ, Equiv.apply_symm_apply]
    rw [lim] at conv
    refine conv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have me' : MeasurableEmbedding (Prod.map e (id : Marks ℤ → Marks ℤ)) :=
      me.prodMap MeasurableEmbedding.id
    have prod : (fairLaw.map e).prod (clockLaw ℤ) =
        (fairLaw.prod (clockLaw ℤ)).map (Prod.map e id) := by
      rw [← Measure.map_prod_map _ _ me.measurable measurable_id, Measure.map_id]
    rw [prod, me'.integral_map]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_wait_pos] with ω hω
    change G (Φ (_, _)) = G _
    congr 1
    funext q
    obtain ⟨m, x⟩ := q
    induction m using Fin.cases with
    | zero =>
      simp only [hΦ, Fin.cases_zero, Equiv.apply_symm_apply]
      have w : (0 : ℝ) < 1 + |(x : ℝ)| := by positivity
      rw [startW_apply, mul_div_cancel₀ _ w.ne']
      change _ = -scaledHeight (exclusion p) (drift p) T ω.2 ω.1 0 0 x
      unfold scaledHeight
      simp only [zero_mul, zero_div, state_zero supp hω]
      simp [e]
    | succ i =>
      simp only [hΦ, Fin.cases_succ, Equiv.apply_symm_apply]
      rfl
  have main : ∀ F : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, F (heightVector (exclusion p) (drift p) T t ω)
        ∂(fairLaw.prod (clockLaw ℤ))) atTop (𝓝 (∫ h, pathMeanFrom κ t h F ∂β)) := by
    intro F
    have conv := equilibrium_of_fdd (P' := Q) (exclusion p) (measurable_rate_exclusion p) hp t
      (fun i => (ht0 i).le) (fun s hs => Bridge.map_state_fairLaw supp hs) Z₀
      (fun k x => (continuous_eval_const x).measurable.comp ((measurable_pi_apply k).comp mZ))
      fdd F
    rwa [limit F F.continuous.measurable ‖F‖
      (fun r => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)] at conv
  refine ⟨main, fun ρ _ hne F => ?_⟩
  set ρ₀ : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ := ρ.compContinuous ⟨fun v => v 0, continuous_apply 0⟩
    with hρ₀
  have num := main (ρ₀ * F)
  have den := main ρ₀
  have e1 : ∀ h, pathMeanFrom κ t h (⇑(ρ₀ * F)) = ρ h * pathMeanFrom κ t h F := by
    intro h
    unfold pathMeanFrom
    rw [← chainMean_const_mul]
    rfl
  have e2 : ∀ h, pathMeanFrom κ t h ρ₀ = ρ h := by
    intro h
    exact chainMean_const κ (ρ h) n (increments t) hd h
  simp only [e1] at num
  simp only [e2] at den
  exact num.div den hne

/-- **The equilibrium limit from fixed starts**, for positive drift. -/
theorem equilibriumLimit_of_everyStart (H : ExclusionEveryStartStatement) (p : ℤ →₀ ℝ≥0)
    (hp : 0 < drift p) (hgen : AddSubgroup.closure {v : ℤ | 0 < p v} = ⊤) :
    EquilibriumLimit (exclusion p) (drift p) :=
  equilibriumLimit_of_everyStartAt (H p hp hgen) hp

/-- **TASEP at density one half**, from its fixed starts. -/
theorem equilibriumLimit_tasep (H : EveryStartAt (Finsupp.single 1 1)) :
    EquilibriumLimit (exclusion (Finsupp.single 1 1)) 1 := by
  have d : drift (Finsupp.single 1 1) = 1 := by
    rw [drift, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton]
    simp
  have h := equilibriumLimit_of_everyStartAt H (d ▸ one_pos)
  rwa [d] at h

theorem closure_oriented {p : ℤ →₀ ℝ≥0} (h : Generates p) :
    AddSubgroup.closure {v : ℤ | 0 < oriented p v} = ⊤ := by
  have le : ∀ q : ℤ →₀ ℝ≥0, (∀ v, 0 < p v → 0 < q v ∨ 0 < q (-v)) →
      AddSubgroup.closure {v : ℤ | 0 < q v} = ⊤ := by
    intro q hq
    refine top_le_iff.1 (h ▸ (AddSubgroup.closure_le _).2 fun v hv => ?_)
    have key : ∀ u, 0 < p u → u ∈ AddSubgroup.closure {v : ℤ | 0 < q v} := by
      intro u hu
      rcases hq u hu with c | c
      · exact AddSubgroup.subset_closure c
      · have c' : -u ∈ {v : ℤ | 0 < q v} := c
        have := AddSubgroup.neg_mem _ (AddSubgroup.subset_closure c')
        rwa [neg_neg] at this
    have hv' : 0 < p v + p (-v) := hv
    by_cases c : 0 < p v
    · exact key v c
    · have c' : 0 < p (-v) := by
        rw [nonpos_iff_eq_zero.1 (not_lt.1 c), zero_add] at hv'
        exact hv'
      have := AddSubgroup.neg_mem _ (key (-v) c')
      rwa [neg_neg] at this
  unfold oriented
  split
  · exact le p fun v hv => Or.inl hv
  · refine le (mirror p) fun v hv => Or.inr ?_
    change 0 < p (- -v)
    rwa [neg_neg]

theorem drift_mirror (p : ℤ →₀ ℝ≥0) : drift (mirror p) = -drift p := by
  have h : ∀ q : ℤ →₀ ℝ≥0, drift q = q.sum fun v a => (v : ℝ) * (a : ℝ) := fun _ => rfl
  rw [h, h, mirror, Finsupp.sum_equivMapDomain]
  unfold Finsupp.sum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem drift_oriented {p : ℤ →₀ ℝ≥0} (h : drift p ≠ 0) : drift (oriented p) = |drift p| := by
  unfold oriented
  split
  · next c => rw [abs_of_pos c]
  · next c => rw [drift_mirror, abs_of_neg (lt_of_le_of_ne (not_lt.1 c) h)]

/-- **The equilibrium statement follows from the statement for every start** and the existence of
the limit objects. -/
theorem equilibriumStatement_of_everyStart (hK : KPZExists) (H : ExclusionEveryStartStatement) :
    ExclusionEquilibriumStatement := by
  refine ⟨hK, fun p hp hgen => ?_⟩
  have d := drift_oriented hp
  rw [← d]
  exact equilibriumLimit_of_everyStart H (oriented p) (d ▸ abs_pos.2 hp) (closure_oriented hgen)

end FiniteRangeExclusion.Donsker
