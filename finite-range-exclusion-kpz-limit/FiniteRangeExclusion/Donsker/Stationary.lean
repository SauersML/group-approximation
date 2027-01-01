/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Tightness

/-!
# Tightness from stationarity

If the configuration at every time has the fair law, the height functions at fixed times are tight,
so convergence of finitely many values is convergence in law, uniformly on compact sets
(`equilibrium_of_fdd`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Small fluctuations depend only on the law. -/
theorem Fluct.of_map {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsFiniteMeasure P]
    {Y : Ω → A} (hY : Measurable Y) (law : P.map Y = Q) {f : A → ℝ → ℝ} {C h : ℝ}
    (hF : Fluct Q f C h) : Fluct P (fun ω => f (Y ω)) C h := by
  intro a L b h1 h2 h3
  refine le_trans ?_ (hF a L b h1 h2 h3)
  have : IsFiniteMeasure Q := law ▸ inferInstance
  unfold Measure.real
  refine ENNReal.toReal_mono (measure_ne_top Q _) ?_
  rw [← law]
  exact Measure.le_map_apply hY.aemeasurable
    {ω | ∃ y ∈ Icc a (a + L), b < |f ω y - f ω a|}

theorem rescale_sub_rescale {T : ℝ} (hT : 0 < T) (c : ℝ) (η : Config) (a : ℤ) (x y : ℝ) :
    rescale T c (heightOf η a) x - rescale T c (heightOf η a) y =
      scaledWalk (fun z (η : Config) => (stepOf (η z) : ℝ)) 2 (scale T) η x -
        scaledWalk (fun z (η : Config) => (stepOf (η z) : ℝ)) 2 (scale T) η y := by
  have shift : ∀ X, rescale T c (heightOf η a) X =
      rescale T 0 (heightOf η a) X - (T / 2) ^ (-(1 / 3 : ℝ)) * c := by
    intro X
    unfold rescale
    ring
  have lin : ∀ z : ℝ, linear (fun m => (heightOf η a m : ℝ)) z =
      a + linear (walk fun z => (stepOf (η z) : ℝ)) z := by
    intro z
    unfold linear
    simp only [heightOf_cast]
    ring
  have e : ∀ X, rescale T 0 (heightOf η a) X = (√(scale T))⁻¹ * a +
      scaledWalk (fun z (η : Config) => (stepOf (η z) : ℝ)) 2 (scale T) η X := by
    intro X
    rw [rescale_zero_eq hT, lin, mul_add]
    unfold scaledWalk
    rw [show 2 * X * scale T = 2 * scale T * X by ring]
  rw [shift x, shift y, e x, e y]
  ring

/-- Heights whose configurations have the fair law have tight moduli of continuity, whatever the
height at `0` and the centring are. -/
theorem tight_of_fair [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι} {Y : ι → Ω → Config}
    (mY : ∀ i, Measurable (Y i)) (law : ∀ᶠ i in l, P.map (Y i) = fairLaw) {T : ι → ℝ}
    (hT : Tendsto T l atTop) (a : ι → Ω → ℤ) (c : ι → ℝ) (K : ℝ) {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in l, P.real {ω | ∃ x ∈ Icc (-K) K, ∃ y ∈ Icc (-K) K, |x - y| ≤ δ ∧
      η < |rescale (T i) (c i) (heightOf (Y i ω) (a i ω)) x -
        rescale (T i) (c i) (heightOf (Y i ω) (a i ω)) y|} ≤ ε := by
  have := isProbabilityMeasure_fairLaw
  set ξ : ℤ → Config → ℝ := fun z η => (stepOf (η z) : ℝ) with hξ
  set C : ℝ := walkConst fairLaw ξ 1 2 with hC
  have C0 : 0 ≤ C := walkConst_nonneg _ _ _ _
  -- restrict to the indices with the fair law
  set S : Set ι := {i | P.map (Y i) = fairLaw ∧ 0 < T i} with hS
  have Sl : ∀ᶠ i in l, i ∈ S := law.and (hT.eventually_gt_atTop 0)
  have Sl' : Tendsto ((↑) : S → ι) (comap ((↑) : S → ι) l) l := tendsto_comap
  have fl : ∀ i : S, Fluct P (fun ω => scaledWalk ξ 2 (scale (T i)) (Y i ω)) C
      (2⁻¹ * (scale (T i))⁻¹) := fun i =>
    (fluct_scaledWalk isStep_fair two_pos _).of_map (mY i) i.2.1
  have hh : Tendsto (fun i : S => 2⁻¹ * (scale (T i))⁻¹) (comap ((↑) : S → ι) l) (𝓝 0) := by
    have := (tendsto_scale.comp (hT.comp Sl')).inv_tendsto_atTop.const_mul (2⁻¹ : ℝ)
    rwa [mul_zero] at this
  obtain ⟨δ, δ0, h⟩ := tight_of_fluct (l := comap ((↑) : S → ι) l) C0 fl hh K hη hε
  refine ⟨δ, δ0, ?_⟩
  rw [eventually_comap] at h
  filter_upwards [h, Sl] with i hi hS
  have := hi ⟨i, hS⟩ rfl
  simpa only [rescale_sub_rescale hS.2] using this

variable {ι : Type} [LinearOrder ι] [Countable ι]

theorem measurable_scaledHeight_rule (R : Rule ι) (hR : ∀ i, Measurable (R.rate i))
    (d T t X : ℝ) :
    Measurable fun ω : Config × Marks ι => scaledHeight R d T ω.2 ω.1 0 t X := by
  have ms : Measurable fun ω : Config × Marks ι => state R ω.2 (t * T / d) ω.1 :=
    measurable_state R hR _
  have mstep : ∀ y : ℤ, Measurable fun ω : Config × Marks ι =>
      (stepOf ((state R ω.2 (t * T / d) ω.1).1 y) : ℝ) := fun y =>
    (measurable_of_finite (fun b : Bool => (stepOf b : ℝ))).comp
      ((measurable_pi_apply y).comp ms.fst)
  have mh : ∀ x : ℤ, Measurable fun ω : Config × Marks ι =>
      (heightOf (state R ω.2 (t * T / d) ω.1).1 (0 + 2 * (state R ω.2 (t * T / d) ω.1).2) x : ℝ) := by
    intro x
    simp only [heightOf_cast]
    refine Measurable.add ?_ ?_
    · exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
        (measurable_const.add (ms.snd.const_mul 2))
    · unfold walk
      split
      · exact Finset.measurable_fun_sum _ fun y _ => mstep y
      · exact (Finset.measurable_fun_sum _ fun y _ => mstep y).neg
  unfold scaledHeight rescale interp
  exact (((mh _).add (((mh _).sub (mh _)).const_mul _)).sub_const _).const_mul _

/-- **From finitely many values to the equilibrium limit.** If the configuration at every time has
the fair law, and the values of the height functions at finitely many points converge in law, then
the height functions converge in law, uniformly on compact sets. -/
theorem equilibrium_of_fdd {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (R : Rule ι) (hR : ∀ i, Measurable (R.rate i)) {d : ℝ} (hd : 0 < d)
    {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    (stationary : ∀ s : ℝ, 0 ≤ s →
      (fairLaw.prod (clockLaw ι)).map (fun ω => (state R ω.2 s ω.1).1) = fairLaw)
    (Z₀ : Ω' → Fin (n + 1) → C(ℝ, ℝ)) (mZ₀ : ∀ k x, Measurable fun ω => Z₀ ω k x)
    (fdd : ∀ s : Finset ℝ, ∀ G : (Fin (n + 1) × s → ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, G (fun q => heightVector R d T t ω q.1 q.2)
        ∂(fairLaw.prod (clockLaw ι))) atTop (𝓝 (∫ ω, G (fun q => Z₀ ω q.1 q.2) ∂P')))
    (F : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ) :
    Tendsto (fun T => ∫ ω, F (heightVector R d T t ω) ∂(fairLaw.prod (clockLaw ι))) atTop
      (𝓝 (∫ ω, F (Z₀ ω) ∂P')) := by
  have := isProbabilityMeasure_fairLaw
  have := isProbabilityMeasure_clockLaw ι
  set τ : Fin (n + 1) → ℝ := Fin.cons 0 t with hτ
  have τ0 : ∀ k, 0 ≤ τ k := fun k => by
    induction k using Fin.cases with
    | zero => simp [hτ]
    | succ i => simpa [hτ] using ht i
  have hv : ∀ (T : ℝ) (ω : Config × Marks ι) (k : Fin (n + 1)),
      heightVector R d T t ω k = minusHeight R d T ω.2 ω.1 0 (τ k) := by
    intro T ω k
    induction k using Fin.cases with
    | zero => simp [heightVector, hτ]
    | succ i => simp [heightVector, hτ]
  have mZ : ∀ (T : ℝ) (k : Fin (n + 1)) (x : ℝ),
      Measurable fun ω : Config × Marks ι => heightVector R d T t ω k x := by
    intro T k x
    simp only [hv]
    exact (measurable_scaledHeight_rule R hR d T (τ k) x).neg
  refine convLaw_of_fdd_of_modulus (l := atTop) (Z := fun T ω => heightVector R d T t ω)
    (Z₀ := Z₀) mZ mZ₀ fdd (fun K η ε hη hε => ?_) F
  have each : ∀ k : Fin (n + 1), ∃ δ > 0, ∀ᶠ T in atTop,
      (fairLaw.prod (clockLaw ι)).real {ω | ∃ x ∈ Icc (-K) K, ∃ y ∈ Icc (-K) K, |x - y| ≤ δ ∧
        η < |heightVector R d T t ω k x - heightVector R d T t ω k y|} ≤ ε / (n + 1) := by
    intro k
    have law : ∀ᶠ T in atTop, (fairLaw.prod (clockLaw ι)).map
        (fun ω => (state R ω.2 (τ k * T / d) ω.1).1) = fairLaw := by
      filter_upwards [eventually_ge_atTop 0] with T hT
      exact stationary _ (div_nonneg (mul_nonneg (τ0 k) hT) hd.le)
    obtain ⟨δ, δ0, h⟩ := tight_of_fair (P := fairLaw.prod (clockLaw ι)) (l := atTop)
      (Y := fun T ω => (state R ω.2 (τ k * T / d) ω.1).1)
      (fun T => (measurable_state R hR _).fst) law (T := id) tendsto_id
      (fun T ω => 0 + 2 * (state R ω.2 (τ k * T / d) ω.1).2) (fun T => τ k * T / 2) K hη
      (show 0 < ε / (n + 1) by positivity)
    refine ⟨δ, δ0, h.mono fun T hT => le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hT⟩
    rintro ω ⟨x, hx, y, hy, hxy, hb⟩
    refine ⟨x, hx, y, hy, hxy, ?_⟩
    rw [hv] at hb
    change η < |-scaledHeight R d T ω.2 ω.1 0 (τ k) x - -scaledHeight R d T ω.2 ω.1 0 (τ k) y| at hb
    rw [neg_sub_neg, abs_sub_comm] at hb
    exact hb
  choose δ δ0 h using each
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
    (Finset.lt_inf'_iff _).2 fun k _ => δ0 k, ?_⟩
  filter_upwards [eventually_all.2 h] with T hT
  refine le_trans (measureReal_mono (s₂ := ⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))),
    {ω | ∃ x ∈ Icc (-K) K, ∃ y ∈ Icc (-K) K, |x - y| ≤ δ k ∧
      η < |heightVector R d T t ω k x - heightVector R d T t ω k y|}) ?_ (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => hT k).trans_eq ?_))
  · rintro ω ⟨k, x, hx, y, hy, hxy, hb⟩
    exact mem_iUnion₂.2 ⟨k, Finset.mem_univ k, x, hx, y, hy,
      hxy.trans (Finset.inf'_le _ (Finset.mem_univ k)), hb⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

end FiniteRangeExclusion.Donsker
