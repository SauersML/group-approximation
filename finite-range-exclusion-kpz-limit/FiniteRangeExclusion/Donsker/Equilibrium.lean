/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Start
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The equilibrium start

The law of two-sided Brownian motion on `C(ℝ, ℝ)` is unique (`IsBrownianLaw.unique`). Independent
fair steps, rescaled, converge to it in the weighted norm, so random starts give the equilibrium
start at finitely many times and places (`equilibrium_of_randomStart`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

/-! ## Uniqueness of the Brownian law -/

/-- The sum of the first `k` entries. -/
def headSum {N : ℕ} (d : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, if h : j < N then d ⟨j, h⟩ else 0

theorem measurable_headSum {N : ℕ} (k : ℕ) : Measurable fun d : Fin N → ℝ => headSum d k := by
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  by_cases h : j < N
  · simp only [dif_pos h]
    exact measurable_pi_apply _
  · simp only [dif_neg h]
    exact measurable_const

theorem headSum_increments {N : ℕ} (a : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    headSum (fun i : Fin N => a i.succ - a i.castSucc) k = a k - a 0 := by
  set b : ℕ → ℝ := fun j => a ⟨min j N, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hb
  have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
  have bk : ∀ (j : ℕ) (hj : j < N + 1), b j = a ⟨j, hj⟩ := fun j hj =>
    congrArg a (Fin.ext (min_eq_left (Nat.le_of_lt_succ hj)))
  have e : headSum (fun i : Fin N => a i.succ - a i.castSucc) k =
      ∑ j ∈ Finset.range k, (b (j + 1) - b j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have jN : j < N := lt_of_lt_of_le (Finset.mem_range.1 hj) hk
    rw [dif_pos jN, bk (j + 1) (Nat.succ_lt_succ jN), bk j (Nat.lt_succ_of_lt jN)]
    rfl
  rw [e, Finset.sum_range_sub, bk k k.isLt, bk 0 (Nat.succ_pos _)]
  rfl

/-- Two Brownian laws give the values at finitely many points the same law. -/
theorem IsBrownianLaw.map_finset {β β' : Measure C(ℝ, ℝ)} (h : IsBrownianLaw β)
    (h' : IsBrownianLaw β') (I : Finset ℝ) :
    β.map (fun f (i : I) => f i) = β'.map (fun f (i : I) => f i) := by
  set s : Finset ℝ := insert 0 I with hs
  obtain ⟨N, hN⟩ : ∃ N, s.card = N + 1 := by
    have : 0 < s.card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self (0 : ℝ) I⟩
    exact ⟨s.card - 1, by omega⟩
  set τ : Fin (N + 1) → ℝ := fun i => s.orderEmbOfFin hN i with hτ
  have mono : Monotone τ := fun a b h => (s.orderEmbOfFin hN).monotone h
  have inv : ∀ x ∈ s, ∃ k, τ k = x := by
    intro x hx
    have : x ∈ range (s.orderEmbOfFin hN) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  obtain ⟨z, hz⟩ := inv 0 (Finset.mem_insert_self _ _)
  choose κ hκ using fun i : I => inv i (Finset.mem_insert_of_mem i.2)
  set D : C(ℝ, ℝ) → Fin N → ℝ := fun f i => f (τ i.succ) - f (τ i.castSucc) with hD
  set G : (Fin N → ℝ) → I → ℝ := fun d i => headSum d (κ i) - headSum d z with hG
  have mG : Measurable G :=
    measurable_pi_iff.2 fun i => (measurable_headSum _).sub (measurable_headSum _)
  have mev : ∀ x : ℝ, Measurable fun f : C(ℝ, ℝ) => f x := fun x =>
    (continuous_eval_const x).measurable
  have mD : Measurable D := measurable_pi_iff.2 fun i => (mev _).sub (mev _)
  have main : ∀ γ : Measure C(ℝ, ℝ), IsBrownianLaw γ →
      γ.map (fun f (i : I) => f i) =
        (Measure.pi fun i : Fin N =>
          gaussianReal 0 (2 * (τ i.succ - τ i.castSucc)).toNNReal).map G := by
    intro γ hγ
    have := hγ.1
    have law : γ.map D = Measure.pi fun i : Fin N =>
        gaussianReal 0 (2 * (τ i.succ - τ i.castSucc)).toNNReal := by
      have ind := hγ.2.independent N τ mono
      have := (iIndepFun_iff_map_fun_eq_pi_map
        fun i : Fin N => ((mev (τ i.succ)).sub (mev (τ i.castSucc))).aemeasurable).1 ind
      refine this.trans (congrArg Measure.pi (funext fun i => ?_))
      exact hγ.2.gaussian _ _ (mono i.castSucc_le_succ)
    rw [← law, Measure.map_map mG mD]
    refine Measure.map_congr ?_
    filter_upwards [hγ.2.zero] with f hf
    funext i
    have h1 := headSum_increments (fun k => f (τ k)) (κ i)
    have h2 := headSum_increments (fun k => f (τ k)) z
    simp only [Function.comp_apply, hG, hD]
    rw [h1, h2, hκ, hz]
    change f i = f i - f (τ 0) - (f 0 - f (τ 0))
    rw [show f 0 = 0 from hf]
    ring
  rw [main β h, main β' h']

/-- There is only one law of two-sided Brownian motion of diffusivity `2`. -/
theorem IsBrownianLaw.unique {β β' : Measure C(ℝ, ℝ)} (h : IsBrownianLaw β)
    (h' : IsBrownianLaw β') : β = β' := by
  have := h.1
  have := h'.1
  set R : C(ℝ, ℝ) → ℚ → ℝ := fun f q => f q with hR
  have mR : Measurable R := measurable_pi_iff.2 fun q => (continuous_eval_const (q : ℝ)).measurable
  -- the values at the rationals generate the measurable sets
  have ev : ∀ x : ℝ, @Measurable C(ℝ, ℝ) ℝ (MeasurableSpace.comap R inferInstance) _
      fun f => f x := by
    intro x
    letI : MeasurableSpace C(ℝ, ℝ) := MeasurableSpace.comap R inferInstance
    obtain ⟨q, hqr, hq⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast x)
    choose r hr using hqr
    refine measurable_of_tendsto_metrizable (f := fun n (f : C(ℝ, ℝ)) => f (r n))
      (fun n => ?_) (tendsto_pi_nhds.2 fun f => ?_)
    · exact (measurable_pi_apply (r n)).comp (comap_measurable R)
    · refine (f.continuous.tendsto x).comp ?_
      simpa only [hr] using hq
  have gen : (inferInstance : MeasurableSpace C(ℝ, ℝ)) ≤
      MeasurableSpace.comap R inferInstance := by
    refine le_of_eq_of_le ContinuousMap.measurableSpace_eq_iSup_comap_eval ?_
    exact iSup_le fun x => measurable_iff_comap_le.1 (ev x)
  have e : β.map R = β'.map R := by
    have proj : ∀ γ : Measure C(ℝ, ℝ),
        IsProjectiveLimit (γ.map R) fun J : Finset ℚ => (γ.map R).map J.restrict :=
      fun γ J => rfl
    have same : (fun J : Finset ℚ => (β.map R).map J.restrict) =
        fun J : Finset ℚ => (β'.map R).map J.restrict := by
      funext J
      set I : Finset ℝ := J.image (Rat.cast : ℚ → ℝ) with hI
      set π : (I → ℝ) → J → ℝ := fun v q => v ⟨(q.1 : ℝ), Finset.mem_image_of_mem _ q.2⟩ with hπ
      have mπ : Measurable π := measurable_pi_iff.2 fun q => measurable_pi_apply _
      have mI : Measurable fun (f : C(ℝ, ℝ)) (i : I) => f i :=
        measurable_pi_iff.2 fun i => (continuous_eval_const (i : ℝ)).measurable
      have key : ∀ γ : Measure C(ℝ, ℝ),
          (γ.map R).map J.restrict = (γ.map fun f (i : I) => f i).map π := by
        intro γ
        rw [Measure.map_map (Finset.measurable_restrict _) mR, Measure.map_map mπ mI]
        rfl
      rw [key, key, IsBrownianLaw.map_finset h h' I]
    have : ∀ J : Finset ℚ, IsFiniteMeasure ((β.map R).map J.restrict) := fun J => inferInstance
    refine (proj β).unique ?_
    rw [same]
    exact proj β'
  refine Measure.ext fun S hS => ?_
  obtain ⟨U, hU, hUS⟩ := gen S hS
  rw [← hUS, ← Measure.map_apply mR hU, ← Measure.map_apply mR hU, e]

/-! ## Linear growth of random paths -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A path with small fluctuations has at most linear growth. -/
theorem ae_wdiv_apply [IsFiniteMeasure P] {f : Ω → ℝ → ℝ} (hf : IsRandomPath f) {C : ℝ}
    {h : ℝ} (hC : 0 ≤ C) (hF : Fluct P f C h) : ∀ᵐ ω ∂P, ∀ x, wdiv (f ω) x = f ω x / (1 + |x|) := by
  set bad : Set Ω := {ω | ¬ ∃ K : ℝ, ∀ x, |f ω x / (1 + |x|)| ≤ K} with hbad
  have le : ∀ᶠ n : ℕ in atTop, P.real bad ≤ 200 * C / (1 ^ 4 * ((n : ℝ) + 1) ^ 2) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop h] with n hn
    have R0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
      (measureReal_tail_le hf hC hF one_pos R0 (by linarith))
    intro ω hω
    by_contra hcon
    refine hω (exists_weight_bound (hf.continuous ω) (R := (n : ℝ) + 1) (c := 1) fun x hx => ?_)
    have : ¬ 1 * |x| < |f ω x| := fun h => hcon ⟨x, hx, h⟩
    linarith [not_lt.1 this]
  have zero : P.real bad = 0 := by
    have lim : Tendsto (fun n : ℕ => 200 * C / (1 ^ 4 * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      simp only [one_pow, one_mul]
      exact (tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact le_antisymm (ge_of_tendsto lim le) measureReal_nonneg
  have : ∀ᵐ ω ∂P, ω ∉ bad :=
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top P _)).1 zero)
  filter_upwards [this] with ω hω x
  obtain ⟨K, hK⟩ := not_not.1 hω
  exact wdiv_apply (hf.continuous ω) hK x

/-! ## Fair steps -/

theorem isProbabilityMeasure_siteLaw_zero : IsProbabilityMeasure (siteLaw 0) := by
  constructor
  simp only [siteLaw, neg_zero, Real.exp_zero, Real.cosh_zero, mul_one, Measure.add_apply,
    Measure.smul_apply, measure_univ, smul_eq_mul]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem integral_siteLaw_zero (g : Bool → ℝ) : ∫ b, g b ∂(siteLaw 0) = (g true + g false) / 2 := by
  have := isProbabilityMeasure_siteLaw_zero
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have v : ∀ b : Bool, (siteLaw 0).real {b} = 1 / 2 := by
    intro b
    unfold Measure.real siteLaw
    cases b <;> simp
  rw [v, v, smul_eq_mul, smul_eq_mul]
  ring

theorem isProbabilityMeasure_fairLaw : IsProbabilityMeasure fairLaw := by
  have := isProbabilityMeasure_siteLaw_zero
  unfold fairLaw
  infer_instance

/-- The steps of the height under the fair law. -/
theorem isStep_fair : IsStep fairLaw (fun y (η : Config) => (stepOf (η y) : ℝ)) 1 := by
  have := isProbabilityMeasure_siteLaw_zero
  have := isProbabilityMeasure_fairLaw
  set g : Bool → ℝ := fun b => (stepOf b : ℝ) with hg
  have mg : Measurable g := measurable_of_finite g
  have mξ : ∀ y : ℤ, Measurable fun η : Config => g (η y) := fun y =>
    mg.comp (measurable_pi_apply y)
  have law : ∀ y : ℤ, fairLaw.map (fun η : Config => g (η y)) = (siteLaw 0).map g := by
    intro y
    have h : fairLaw.map (fun η : Config => η y) = siteLaw 0 :=
      Measure.infinitePi_map_eval (fun _ : ℤ => siteLaw 0) y
    rw [← h, Measure.map_map mg (measurable_pi_apply y)]
    rfl
  have int : ∀ φ : ℝ → ℝ, Measurable φ →
      ∫ η : Config, φ (g (η 0)) ∂fairLaw = (φ (g true) + φ (g false)) / 2 := by
    intro φ mφ
    rw [← integral_siteLaw_zero fun b => φ (g b), ← integral_map (mξ 0).aemeasurable
      mφ.aestronglyMeasurable, law 0, integral_map mg.aemeasurable mφ.aestronglyMeasurable]
  refine ⟨mξ, ?_, fun y => ⟨(mξ y).aemeasurable, (mξ 0).aemeasurable, ?_⟩, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℤ => siteLaw 0) (X := fun _ => g) fun _ => mg
  · rw [law y, law 0]
  · refine MemLp.of_bound (mξ 0).aestronglyMeasurable 1 (ae_of_all _ fun η => ?_)
    rw [Real.norm_eq_abs]
    simp only [hg, stepOf]
    split <;> simp
  · have := int id measurable_id
    simp only [id] at this
    rw [this]
    simp [hg, stepOf]
  · have := int (fun x => x ^ 2) (measurable_id.pow_const 2)
    rw [this]
    simp [hg, stepOf]

/-! ## The rescaled height of a start -/

theorem exists_rescale_bound (T : ℝ) (η : Config) (a : ℤ) :
    ∃ C : ℝ, ∀ X, |rescale T 0 (heightOf η a) X / (1 + |X|)| ≤ C := by
  set k₁ : ℝ := (T / 2) ^ (-(1 / 3 : ℝ)) with hk₁
  set k₂ : ℝ := (T / 2) ^ (2 / 3 : ℝ) with hk₂
  refine ⟨|k₁| * (|(a : ℝ)| + 2 + 2 * |k₂|), fun X => ?_⟩
  have step : ∀ y, |(stepOf (η y) : ℝ)| ≤ 1 := by
    intro y
    unfold stepOf
    split <;> simp
  have hw : ∀ m : ℤ, |(heightOf η a m : ℝ)| ≤ |(a : ℝ)| + |(m : ℝ)| := by
    intro m
    rw [heightOf_cast]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    have card : ∀ u v : ℤ, u ≤ v →
        |∑ y ∈ Finset.Ico u v, (stepOf (η y) : ℝ)| ≤ (v : ℝ) - u := by
      intro u v huv
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun y _ => step y).trans_eq ?_
      rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
      have : ((v - u).toNat : ℤ) = v - u := Int.toNat_of_nonneg (sub_nonneg.2 huv)
      exact_mod_cast this
    unfold walk
    split
    · next h =>
      refine (card 0 m h).trans ?_
      simpa using le_abs_self (m : ℝ)
    · next h =>
      rw [abs_neg]
      refine (card m 0 (by omega)).trans ?_
      simpa using neg_le_abs (m : ℝ)
  have hl : ∀ z : ℝ, |linear (fun m => (heightOf η a m : ℝ)) z - 0| ≤ |(a : ℝ)| + |z| + 2 := by
    intro z
    have h1 := Int.floor_le z
    have h2 := Int.lt_floor_add_one z
    have b1 : |(⌊z⌋ : ℝ)| ≤ |z| + 1 :=
      abs_le.2 ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩
    have b2 : |((⌊z⌋ + 1 : ℤ) : ℝ)| ≤ |z| + 2 := by
      push_cast
      exact abs_le.2 ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩
    refine abs_linear_sub_le _ _ _ _ ?_ ?_
    · rw [sub_zero]
      exact (hw _).trans (by linarith)
    · rw [sub_zero]
      exact (hw _).trans (by linarith)
  have e : rescale T 0 (heightOf η a) X =
      k₁ * (linear (fun m => (heightOf η a m : ℝ)) (2 * X * k₂) - 0) := rfl
  have w : (0 : ℝ) < 1 + |X| := by positivity
  rw [abs_div, abs_of_pos w, div_le_iff₀ w, e, abs_mul, mul_assoc |k₁|]
  refine mul_le_mul_of_nonneg_left ((hl _).trans ?_) (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_two]
  have := abs_nonneg X
  have := abs_nonneg (a : ℝ)
  have := abs_nonneg k₂
  nlinarith [mul_nonneg (abs_nonneg (a : ℝ)) (abs_nonneg X),
    mul_nonneg (abs_nonneg k₂) (abs_nonneg X)]

/-- The rescaled height of a start divided by `1 + |X|`. -/
noncomputable def startW (T : ℝ) (s : Config × ℤ) : ℝ →ᵇ ℝ := wdiv (rescale T 0 (heightOf s.1 s.2))

theorem startW_apply (T : ℝ) (s : Config × ℤ) (X : ℝ) :
    startW T s X = rescale T 0 (heightOf s.1 s.2) X / (1 + |X|) := by
  obtain ⟨C, hC⟩ := exists_rescale_bound T s.1 s.2
  exact wdiv_apply (continuous_rescale _ _ _) hC X

theorem startW_eq_scaledWalk {T : ℝ} (hT : 0 < T) (η : Config) :
    startW T (η, 0) = wdiv (scaledWalk (fun y (η : Config) => (stepOf (η y) : ℝ)) 2 (scale T) η) := by
  unfold startW
  congr 1
  funext X
  rw [rescale_zero_eq hT]
  unfold scaledWalk
  congr 2
  · funext m
    rw [heightOf_cast, Int.cast_zero, zero_add]
  · ring

/-! ## The equilibrium start -/

/-- The rescaled height of the fair start, divided by `1 + |X|`, converges in law to
`√2` times two-sided Brownian motion divided by `1 + |X|`. -/
theorem tendsto_startW_fair {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : StandardBM P B) (Φ : (ℝ →ᵇ ℝ) →ᵇ ℝ≥0) :
    Tendsto (fun T => ∫⁻ s, (Φ (startW T s) : ℝ≥0∞) ∂(fairLaw.map fun η => (η, (0 : ℤ)))) atTop
      (𝓝 (∫⁻ ω, (Φ (wdiv (twoSided (√2) B ω)) : ℝ≥0∞) ∂(P.prod P))) := by
  have := isProbabilityMeasure_fairLaw
  set e : Config → Config × ℤ := fun η => (η, 0) with he
  have me : MeasurableEmbedding e := measurableEmbedding_prod_mk_right 0
  set G : Ω × Ω → (ℝ →ᵇ ℝ) := fun ω => wdiv (twoSided (√2) B ω) with hG
  have path := isRandomPath_twoSided hB (√2)
  have fl := fluct_twoSided hB (√2)
  have hC : (0 : ℝ) ≤ 272 * (√2) ^ 4 * (gaussFour + 3) := by
    have : 0 ≤ gaussFour := integral_nonneg fun x => by positivity
    positivity
  have mG : AEStronglyMeasurable G (P.prod P) := aestronglyMeasurable_wdiv path hC fl
  change Tendsto (fun T => ∫⁻ s, (Φ (startW T s) : ℝ≥0∞) ∂(fairLaw.map e)) atTop
    (𝓝 (∫⁻ ω, (Φ (G ω) : ℝ≥0∞) ∂(P.prod P)))
  set Ψ : (ℝ →ᵇ ℝ) →ᵇ ℝ := Φ.comp _ (NNReal.isometry_coe.lipschitz) with hΨ
  have conv := donsker_brownian (P := P) isStep_fair two_pos tendsto_scale hB Ψ
  rw [mul_one] at conv
  have lint : ∀ {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
      (Z : A → (ℝ →ᵇ ℝ)), AEStronglyMeasurable Z ν →
      ∫⁻ a, (Φ (Z a) : ℝ≥0∞) ∂ν = ENNReal.ofReal (∫ a, Ψ (Z a) ∂ν) := by
    intro A _ ν _ Z mZ
    have i : Integrable (fun a => Ψ (Z a)) ν :=
      Integrable.of_bound (Ψ.continuous.comp_aestronglyMeasurable mZ) ‖Ψ‖
        (ae_of_all _ fun a => Ψ.norm_coe_le_norm _)
    rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun a => (Φ (Z a)).coe_nonneg)]
    refine lintegral_congr fun a => ?_
    change (Φ (Z a) : ℝ≥0∞) = ENNReal.ofReal ((Φ (Z a) : ℝ≥0) : ℝ)
    rw [ENNReal.ofReal_coe_nnreal]
  have mW : ∀ T : ℝ, AEStronglyMeasurable (fun η : Config =>
      wdiv (scaledWalk (fun y (η : Config) => (stepOf (η y) : ℝ)) 2 (scale T) η)) fairLaw :=
    fun T => aestronglyMeasurable_wdiv (isRandomPath_scaledWalk isStep_fair _ _)
      (walkConst_nonneg _ _ _ _) (fluct_scaledWalk isStep_fair two_pos _)
  rw [lint (P.prod P) G mG]
  refine (ENNReal.tendsto_ofReal conv).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [me.lintegral_map, ← lint fairLaw _ (mW T)]
  refine lintegral_congr fun η => ?_
  rw [he]
  simp only [startW_eq_scaledWalk hT]

/-- **The equilibrium start.** Random starts give, for independent fair steps with height `0` at
`0`, convergence to the KPZ fixed point from two-sided Brownian motion at finitely many times and
places. -/
theorem equilibrium_of_randomStart (H : ExclusionRandomStartStatement) (p : ℤ →₀ ℝ≥0)
    (hp : 0 < drift p) (hgen : AddSubgroup.closure {v : ℤ | 0 < p v} = ⊤)
    (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) (hκ : ∀ t > 0, IsKPZKernel t (κ t))
    (β : Measure C(ℝ, ℝ)) (hβ : IsBrownianLaw β) (m n : ℕ) (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i)
    (htm : StrictMono t) (τ : Fin n → Fin m) (X : Fin n → ℝ) (F : (Fin n → ℝ) →ᵇ ℝ) :
    Tendsto (fun T => ∫ w, F (fun i =>
        - scaledHeight (exclusion p) (drift p) T w.2 w.1 0 (t (τ i)) (X i))
          ∂(fairLaw.prod (clockLaw ℤ)))
      atTop (𝓝 (∫ h, pathMeanFrom κ t h (fun r => F (fun i => r (τ i).succ (X i))) ∂β)) := by
  have := isProbabilityMeasure_fairLaw
  have := isProbabilityMeasure_clockLaw ℤ
  obtain ⟨Ω, _, P, B, _, hB⟩ := exists_standardBM
  set e : Config → Config × ℤ := fun η => (η, 0) with he
  have me : MeasurableEmbedding e := measurableEmbedding_prod_mk_right 0
  have prob : IsProbabilityMeasure (fairLaw.map e) :=
    (Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).2 inferInstance
  set G : Ω × Ω → (ℝ →ᵇ ℝ) := fun ω => wdiv (twoSided (√2) B ω) with hG
  have path := isRandomPath_twoSided hB (√2)
  have fl := fluct_twoSided hB (√2)
  have hC : (0 : ℝ) ≤ 272 * (√2) ^ 4 * (gaussFour + 3) := by
    have : 0 ≤ gaussFour := integral_nonneg fun x => by positivity
    positivity
  have mG : AEStronglyMeasurable G (P.prod P) := aestronglyMeasurable_wdiv path hC fl
  have law := tendsto_startW_fair hB
  have even0 : ∀ T : ℝ, ∀ᵐ s ∂(fairLaw.map e), Even s.2 := fun _ =>
    me.ae_map_iff.2 (ae_of_all _ fun _ => Even.zero)
  have conv := H p hp hgen (fun _ => fairLaw.map e) (fun _ => prob) even0 startW startW_apply
    (Ω × Ω) (P.prod P) G mG law κ hκ m n t ht0 htm τ X F
  -- the limit
  have hd : ∀ i : Fin m, IsMarkovKernel (κ (increments t i)) := by
    intro i
    refine (hκ _ ?_).markov
    unfold increments
    rcases i with ⟨i, hi⟩
    rcases i with _ | i
    · simpa using ht0 ⟨0, hi⟩
    · have e : (⟨i + 1, hi⟩ : Fin m).castSucc =
          (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m).succ := rfl
      rw [e, Fin.cons_succ]
      exact sub_pos.2 (htm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
  set F' : (Fin (m + 1) → C(ℝ, ℝ)) → ℝ := fun r => F fun i => r (τ i).succ (X i) with hF'
  have mF : Measurable fun q : C(ℝ, ℝ) × (Fin m → C(ℝ, ℝ)) => F' (Fin.cons q.1 q.2) := by
    have mc : Measurable fun q : C(ℝ, ℝ) × (Fin m → C(ℝ, ℝ)) =>
        (Fin.cons q.1 q.2 : Fin (m + 1) → C(ℝ, ℝ)) := by
      refine measurable_pi_iff.2 fun i => ?_
      induction i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using measurable_fst
      | succ i =>
        simp only [Fin.cons_succ]
        exact (measurable_pi_apply i).comp measurable_snd
    have mF' : Measurable F' :=
      F.continuous.measurable.comp (measurable_pi_iff.2 fun i =>
        (continuous_eval_const (X i)).measurable.comp (measurable_pi_apply _))
    exact mF'.comp mc
  have sm := stronglyMeasurable_chainMean κ m (increments t) hd (A := C(ℝ, ℝ)) id
    measurable_id _ mF
  have lim : ∫ ω, pathMeanFrom κ t (weightedStart (G ω)) F' ∂(P.prod P) =
      ∫ h, pathMeanFrom κ t h F' ∂β := by
    rw [IsBrownianLaw.unique hβ (isBrownianLaw_brownPath hB),
      integral_map (measurable_brownPath hB).aemeasurable]
    swap
    · exact sm.aestronglyMeasurable
    refine integral_congr_ae ?_
    filter_upwards [ae_wdiv_apply path hC fl] with ω hω
    have : weightedStart (G ω) = brownPath hB ω := by
      ext x
      change -((1 + |x|) * wdiv (twoSided (√2) B ω) x) = -twoSided (√2) B ω x
      have w : (0 : ℝ) < 1 + |x| := by positivity
      rw [hω x, mul_div_cancel₀ _ w.ne']
    rw [this]
  rw [lim] at conv
  refine conv.congr fun T => ?_
  have me' : MeasurableEmbedding (Prod.map e (id : Marks ℤ → Marks ℤ)) :=
    me.prodMap MeasurableEmbedding.id
  have prod : (fairLaw.map e).prod (clockLaw ℤ) =
      (fairLaw.prod (clockLaw ℤ)).map (Prod.map e id) := by
    rw [← Measure.map_prod_map _ _ me.measurable measurable_id, Measure.map_id]
  rw [prod, me'.integral_map]
  rfl

end FiniteRangeExclusion.Donsker
