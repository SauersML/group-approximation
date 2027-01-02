/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Final

/-!
# TASEP from corner starts

`tasep_cornerStarts`: TASEP from independent steps with mean `tanh (a T ^ (-1/3))` left of `0` and
`tanh (b T ^ (-1/3))` right of it converges to the KPZ fixed point started from two-sided Brownian
motion with drift.

The corner start is built from independent uniform variables, next to the fair start built from the
same variables. Their difference is the drift and two walks with small steps.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace FiniteRangeExclusion.Tasep

open FiniteRangeExclusion FiniteRangeExclusion.Donsker

/-! ## The coupling -/

/-- The uniform law on `[0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif := by
  constructor
  rw [unif, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- The density of particles of `siteLaw s`. -/
noncomputable def thr (s : ℝ) : ℝ := Real.exp (-s) / (2 * Real.cosh s)

theorem thr_add (s : ℝ) : thr s + Real.exp s / (2 * Real.cosh s) = 1 := by
  have c := Real.cosh_pos s
  rw [thr, ← add_div, div_eq_one_iff_eq (by positivity), Real.cosh_eq]
  ring

theorem thr_pos (s : ℝ) : 0 < thr s :=
  div_pos (Real.exp_pos _) (mul_pos two_pos (Real.cosh_pos _))

theorem thr_lt_one (s : ℝ) : thr s < 1 := by
  have := thr_add s
  have : 0 < Real.exp s / (2 * Real.cosh s) :=
    div_pos (Real.exp_pos _) (mul_pos two_pos (Real.cosh_pos _))
  linarith

theorem thr_zero : thr 0 = 1 / 2 := by
  simp [thr]

theorem one_sub_two_thr (s : ℝ) : 1 - 2 * thr s = Real.tanh s := by
  have c := (Real.cosh_pos s).ne'
  have h := thr_add s
  have e : Real.tanh s = Real.exp s / (2 * Real.cosh s) - thr s := by
    rw [Real.tanh_eq_sinh_div_cosh, thr, Real.sinh_eq]
    field_simp
  rw [e]
  linarith

theorem measurable_occ (p : ℝ) : Measurable fun u : ℝ => decide (u < p) := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have e : (fun u : ℝ => decide (u < p)) ⁻¹' {false} = Ici p := by
      ext u
      simp
    rw [e]
    exact measurableSet_Ici
  · have e : (fun u : ℝ => decide (u < p)) ⁻¹' {true} = Iio p := by
      ext u
      simp
    rw [e]
    exact measurableSet_Iio

theorem map_unif (s : ℝ) : unif.map (fun u => decide (u < thr s)) = siteLaw s := by
  have p0 := thr_pos s
  have p1 := thr_lt_one s
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (measurable_occ _) (measurableSet_singleton b)]
  cases b
  · have e : (fun u : ℝ => decide (u < thr s)) ⁻¹' {false} = Ici (thr s) := by
      ext u
      simp
    have i : Ici (thr s) ∩ Icc (0 : ℝ) 1 = Icc (thr s) 1 := by
      ext u
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, p0.le.trans h.1, h.2⟩⟩
    rw [e, unif, Measure.restrict_apply measurableSet_Ici, i, Real.volume_Icc]
    have q : 1 - thr s = Real.exp s / (2 * Real.cosh s) := by
      have := thr_add s
      linarith
    rw [q]
    simp [siteLaw]
  · have e : (fun u : ℝ => decide (u < thr s)) ⁻¹' {true} = Iio (thr s) := by
      ext u
      simp
    have i : Iio (thr s) ∩ Icc (0 : ℝ) 1 = Ico 0 (thr s) := by
      ext u
      simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans p1.le⟩⟩
    rw [e, unif, Measure.restrict_apply measurableSet_Iio, i, Real.volume_Ico, sub_zero]
    simp [siteLaw, thr]

instance (s : ℝ) : IsProbabilityMeasure (siteLaw s) := by
  rw [← map_unif s]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_occ _).aemeasurable).2 inferInstance

/-- The uniform variables of all sites. -/
noncomputable def uniforms : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => unif

instance : IsProbabilityMeasure uniforms := by
  unfold uniforms
  infer_instance

/-- The configuration with density `thr (s y)` at `y`. -/
noncomputable def cfg (s : ℤ → ℝ) (U : ℤ → ℝ) : Config := fun y => decide (U y < thr (s y))

theorem measurable_cfg (s : ℤ → ℝ) : Measurable (cfg s) :=
  measurable_pi_iff.2 fun y => (measurable_occ _).comp (measurable_pi_apply y)

theorem map_cfg (s : ℤ → ℝ) :
    uniforms.map (cfg s) = Measure.infinitePi fun y => siteLaw (s y) := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℤ => unif)
    (f := fun y u => decide (u < thr (s y))) fun y => measurable_occ _
  have e : (fun y : ℤ => unif.map fun u => decide (u < thr (s y)))
      = fun y => siteLaw (s y) := funext fun y => map_unif (s y)
  rw [e] at h
  exact h

/-! ## The steps of the difference -/

/-- The change of the step at a site when the density changes from `1/2` to `thr s`. -/
noncomputable def dstep (s u : ℝ) : ℝ :=
  stepOf (decide (u < thr s)) - stepOf (decide (u < thr 0))

theorem measurable_dstep (s : ℝ) : Measurable (dstep s) :=
  ((measurable_of_finite fun b : Bool => (stepOf b : ℝ)).comp (measurable_occ _)).sub
    ((measurable_of_finite fun b : Bool => (stepOf b : ℝ)).comp (measurable_occ _))

theorem abs_stepOf_le (b : Bool) : |(stepOf b : ℝ)| ≤ 1 := by
  unfold stepOf
  split <;> simp

theorem abs_dstep_le (s u : ℝ) : |dstep s u - Real.tanh s| ≤ 3 := by
  have a := abs_le.1 (abs_stepOf_le (decide (u < thr s)))
  have b := abs_le.1 (abs_stepOf_le (decide (u < thr 0)))
  have t1 := Real.neg_one_lt_tanh s
  have t2 := Real.tanh_lt_one s
  unfold dstep
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem integral_stepOf (s : ℝ) :
    ∫ u, (stepOf (decide (u < thr s)) : ℝ) ∂unif = Real.tanh s := by
  have m : Measurable fun b : Bool => (stepOf b : ℝ) := measurable_of_finite _
  rw [← integral_map (measurable_occ (thr s)).aemeasurable m.aestronglyMeasurable, map_unif,
    integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have c := Real.cosh_pos s
  have v1 : (siteLaw s).real {true} = thr s := by
    unfold Measure.real siteLaw thr
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.exp (-s) / (2 * Real.cosh s) by positivity)]
  have v2 : (siteLaw s).real {false} = 1 - thr s := by
    have q : 1 - thr s = Real.exp s / (2 * Real.cosh s) := by
      have := thr_add s
      linarith
    rw [q]
    unfold Measure.real siteLaw
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.exp s / (2 * Real.cosh s) by positivity)]
  rw [v1, v2, ← one_sub_two_thr, smul_eq_mul, smul_eq_mul]
  simp [stepOf]
  ring

/-- The centred steps. -/
noncomputable def xi (s : ℝ) (y : ℤ) (U : ℤ → ℝ) : ℝ := dstep s (U y) - Real.tanh s

theorem measurable_xi (s : ℝ) (y : ℤ) : Measurable (xi s y) :=
  ((measurable_dstep s).comp (measurable_pi_apply y)).sub_const _

theorem integral_xi (s : ℝ) (φ : ℝ → ℝ) (mφ : Measurable φ) (y : ℤ) :
    ∫ U, φ (xi s y U) ∂uniforms = ∫ u, φ (dstep s u - Real.tanh s) ∂unif := by
  have mp := measurePreserving_eval_infinitePi (fun _ : ℤ => unif) y
  have m : Measurable fun u => φ (dstep s u - Real.tanh s) :=
    mφ.comp ((measurable_dstep s).sub_const _)
  have e : uniforms.map (fun U => U y) = unif := mp.map_eq
  have h := integral_map (μ := uniforms) (φ := fun U : ℤ → ℝ => U y)
    (measurable_pi_apply y).aemeasurable (f := fun u => φ (dstep s u - Real.tanh s))
    m.aestronglyMeasurable
  rw [e] at h
  exact h.symm

theorem isStep_xi (s : ℝ) : IsStep uniforms (xi s) (∫ U, xi s 0 U ^ 2 ∂uniforms) := by
  have mg : Measurable fun u => dstep s u - Real.tanh s := (measurable_dstep s).sub_const _
  have law : ∀ y : ℤ, uniforms.map (xi s y) = unif.map fun u => dstep s u - Real.tanh s := by
    intro y
    have mp := measurePreserving_eval_infinitePi (fun _ : ℤ => unif) y
    have e : uniforms.map (fun U => U y) = unif := mp.map_eq
    rw [← e, Measure.map_map mg (measurable_pi_apply y)]
    rfl
  refine ⟨measurable_xi s, ?_,
    fun y => ⟨(measurable_xi s y).aemeasurable, (measurable_xi s 0).aemeasurable, ?_⟩, ?_, ?_,
    rfl⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℤ => unif)
      (X := fun _ u => dstep s u - Real.tanh s) fun _ => mg
  · rw [law y, law 0]
  · refine MemLp.of_bound (measurable_xi s 0).aestronglyMeasurable 3 (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs]
    exact abs_dstep_le s (U 0)
  · have h := integral_xi s id measurable_id 0
    simp only [id] at h
    have i1 : ∀ r : ℝ, Integrable (fun u => (stepOf (decide (u < thr r)) : ℝ)) unif := by
      intro r
      refine Integrable.of_bound ((measurable_of_finite fun b : Bool => (stepOf b : ℝ)).comp
        (measurable_occ _)).aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs]
      exact abs_stepOf_le _
    rw [h]
    unfold dstep
    have i2 : Integrable (fun u => (stepOf (decide (u < thr s)) : ℝ)
        - stepOf (decide (u < thr 0))) unif := (i1 s).sub (i1 0)
    rw [integral_sub i2 (integrable_const _), integral_sub (i1 s) (i1 0), integral_stepOf,
      integral_stepOf, Real.tanh_zero, integral_const, probReal_univ, one_smul, sub_zero,
      sub_self]

/-- The moments of the centred steps vanish as the density tends to one half. -/
theorem tendsto_moment {sT : ℝ → ℝ} (h : Tendsto sT atTop (𝓝 0)) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun T => ∫ U, xi (sT T) 0 U ^ k ∂uniforms) atTop (𝓝 0) := by
  have e : ∀ T, ∫ U, xi (sT T) 0 U ^ k ∂uniforms
      = ∫ u, (dstep (sT T) u - Real.tanh (sT T)) ^ k ∂unif :=
    fun T => integral_xi (sT T) (fun x => x ^ k) (measurable_id.pow_const k) 0
  simp only [e]
  have z : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂unif := by simp
  rw [z]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (3 : ℝ) ^ k)
    (Eventually.of_forall fun T => (((measurable_dstep _).sub_const _).pow_const
      k).aestronglyMeasurable)
    (Eventually.of_forall fun T => ae_of_all _ fun u => ?_) (integrable_const _) ?_
  · rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_dstep_le _ _) k
  have th : Tendsto (fun T => thr (sT T)) atTop (𝓝 (thr 0)) := by
    have c : Continuous thr :=
      (Real.continuous_exp.comp continuous_neg).div (continuous_const.mul Real.continuous_cosh)
        fun s => (mul_pos two_pos (Real.cosh_pos s)).ne'
    exact (c.tendsto 0).comp h
  have tt : Tendsto (fun T => Real.tanh (sT T)) atTop (𝓝 0) := by
    have c : Continuous Real.tanh := by
      have f : Real.tanh = fun s => 1 - 2 * thr s := funext fun s => (one_sub_two_thr s).symm
      rw [f]
      exact continuous_const.sub (continuous_const.mul
        ((Real.continuous_exp.comp continuous_neg).div (continuous_const.mul
          Real.continuous_cosh) fun s => (mul_pos two_pos (Real.cosh_pos s)).ne'))
    have := (c.tendsto 0).comp h
    rwa [Real.tanh_zero] at this
  have ne : ∀ᵐ u ∂unif, u ≠ thr 0 := by
    have : NoAtoms unif := by
      unfold unif
      infer_instance
    exact ae_iff.2 (by simp)
  filter_upwards [ne] with u hu
  have d : ∀ᶠ T in atTop, dstep (sT T) u = 0 := by
    rcases lt_or_gt_of_ne hu with l | l
    · filter_upwards [th.eventually_const_lt l] with T hT
      simp [dstep, hT, l]
    · filter_upwards [th.eventually_lt_const l] with T hT
      simp [dstep, not_lt.2 hT.le, not_lt.2 l.le]
  have lim : Tendsto (fun T => (0 - Real.tanh (sT T)) ^ k) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (0 : ℝ))).sub tt).pow k
    rwa [sub_zero, zero_pow hk] at this
  refine lim.congr' ?_
  filter_upwards [d] with T hT
  rw [hT]

/-! ## Small walks -/

theorem small_of_fluct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ → ℝ} (hf : IsRandomPath f) {C h ε : ℝ} (hC : 0 ≤ C) (hF : Fluct P f C h)
    (hh : h ≤ 1) (hε : 0 < ε) :
    P.real {ω | ε < ‖wdiv (f ω)‖} ≤ C * 2 ^ 2 / (ε / 2) ^ 4 + 200 * C / (ε ^ 4 * 1 ^ 2) := by
  have a := hF (-1) 2 (ε / 2) (by linarith) two_pos (half_pos hε)
  have b := measureReal_tail_le hf hC hF hε one_pos hh
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
    ((measureReal_union_le _ _).trans (add_le_add a b))
  intro ω hω
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨n1, n2⟩ := hcon
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at n1 n2
  have all : ∀ y, |f ω y| ≤ ε * (1 + |y|) := by
    intro y
    have ey : 0 ≤ ε * |y| := mul_nonneg hε.le (abs_nonneg y)
    rcases le_total 1 |y| with s | s
    · have := n2 y s
      linarith
    · have b1 := abs_le.1 s
      have u := n1 y ⟨b1.1, by linarith [b1.2]⟩
      have v := n1 0 ⟨by norm_num, by norm_num⟩
      rw [hf.zero] at v
      have w := abs_sub (f ω y - f ω (-1)) (0 - f ω (-1))
      have e : f ω y - f ω (-1) - (0 - f ω (-1)) = f ω y := by ring
      rw [e] at w
      linarith
  have bd : ∀ y, |f ω y / (1 + |y|)| ≤ ε := by
    intro y
    have p : 0 < 1 + |y| := by positivity
    rw [abs_div, abs_of_pos p, div_le_iff₀ p]
    exact all y
  have : ‖wdiv (f ω)‖ ≤ ε := by
    refine (BoundedContinuousFunction.norm_le hε.le).2 fun y => ?_
    rw [Real.norm_eq_abs, wdiv_apply (hf.continuous ω) bd]
    exact bd y
  exact absurd hω (not_lt.2 this)

/-! ## The rescaled walks -/

theorem linear_comp_min (g : ℤ → ℝ) (z : ℝ) :
    linear (fun m => g (min m 0)) z = linear g (min z 0) := by
  rcases lt_or_ge z 0 with s | s
  · have f : ⌊z⌋ < 0 := Int.floor_lt.2 (by simpa using s)
    rw [min_eq_left s.le]
    unfold linear
    simp only [min_eq_left f.le, min_eq_left (show ⌊z⌋ + 1 ≤ 0 by omega)]
  · have f : 0 ≤ ⌊z⌋ := Int.floor_nonneg.2 s
    rw [min_eq_right s]
    unfold linear
    simp only [min_eq_right f, min_eq_right (show (0 : ℤ) ≤ ⌊z⌋ + 1 by omega)]
    simp

theorem linear_comp_max (g : ℤ → ℝ) (z : ℝ) :
    linear (fun m => g (max m 0)) z = linear g (max z 0) := by
  rcases lt_or_ge z 0 with s | s
  · have f : ⌊z⌋ < 0 := Int.floor_lt.2 (by simpa using s)
    rw [max_eq_right s.le]
    unfold linear
    simp only [max_eq_right f.le, max_eq_right (show ⌊z⌋ + 1 ≤ 0 by omega)]
    simp
  · have f : 0 ≤ ⌊z⌋ := Int.floor_nonneg.2 s
    rw [max_eq_left s]
    unfold linear
    simp only [max_eq_left f, max_eq_left (show (0 : ℤ) ≤ ⌊z⌋ + 1 by omega)]

theorem linear_id (z : ℝ) : linear (fun m : ℤ => (m : ℝ)) z = z := by
  unfold linear
  push_cast
  ring

theorem linear_add (f g : ℤ → ℝ) (z : ℝ) :
    linear (fun m => f m + g m) z = linear f z + linear g z := by
  unfold linear
  ring

theorem linear_const_mul (c : ℝ) (f : ℤ → ℝ) (z : ℝ) :
    linear (fun m => c * f m) z = c * linear f z := by
  unfold linear
  ring

theorem walk_min (ξ : ℤ → ℝ) (m : ℤ) :
    walk ξ (min m 0) = if 0 ≤ m then 0 else walk ξ m := by
  split_ifs with h
  · rw [min_eq_right h, walk_zero]
  · rw [min_eq_left (by omega)]

theorem walk_max (ξ : ℤ → ℝ) (m : ℤ) :
    walk ξ (max m 0) = if 0 ≤ m then walk ξ m else 0 := by
  split_ifs with h
  · rw [max_eq_left h]
  · rw [max_eq_right (by omega), walk_zero]

/-- The walk of the corner start is the fair walk, the drift and the two small walks. -/
theorem walk_cfg (a b : ℝ) (U : ℤ → ℝ) (m : ℤ) :
    walk (fun y => (stepOf (cfg (fun y => if y < 0 then a else b) U y) : ℝ)) m
      = walk (fun y => (stepOf (cfg (fun _ => 0) U y) : ℝ)) m
        + Real.tanh a * (min m 0 : ℤ) + Real.tanh b * (max m 0 : ℤ)
        + walk (fun y => xi a y U) (min m 0) + walk (fun y => xi b y U) (max m 0) := by
  rw [walk_min, walk_max]
  unfold walk
  split_ifs with h
  · have e : ∀ y ∈ Finset.Ico 0 m,
        (stepOf (cfg (fun y => if y < 0 then a else b) U y) : ℝ)
          = stepOf (cfg (fun _ => 0) U y) + Real.tanh b + xi b y U := by
      intro y hy
      have y0 : ¬ y < 0 := not_lt.2 (Finset.mem_Ico.1 hy).1
      simp only [xi, dstep, cfg, if_neg y0]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Int.card_Ico, sub_zero, nsmul_eq_mul, min_eq_right h, max_eq_left h]
    have c : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [c]
    push_cast
    ring
  · have e : ∀ y ∈ Finset.Ico m 0,
        (stepOf (cfg (fun y => if y < 0 then a else b) U y) : ℝ)
          = stepOf (cfg (fun _ => 0) U y) + Real.tanh a + xi a y U := by
      intro y hy
      have y0 : y < 0 := (Finset.mem_Ico.1 hy).2
      simp only [xi, dstep, cfg, if_pos y0]
      ring
    have m0 : m < 0 := not_le.1 h
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Int.card_Ico, zero_sub, nsmul_eq_mul, min_eq_left m0.le, max_eq_right m0.le]
    have c : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -m by omega)
    rw [c]
    push_cast
    ring

theorem scaledWalk_cfg (a b : ℝ) {n : ℝ} (hn : 0 < n) (U : ℤ → ℝ) (x : ℝ) :
    scaledWalk (fun y (η : Config) => (stepOf (η y) : ℝ)) 2 n
        (cfg (fun y => if y < 0 then a else b) U) x
      = scaledWalk (fun y (η : Config) => (stepOf (η y) : ℝ)) 2 n (cfg (fun _ => 0) U) x
        + 2 * √n * (Real.tanh a * min x 0 + Real.tanh b * max x 0)
        + scaledWalk (xi a) 2 n U (min x 0) + scaledWalk (xi b) 2 n U (max x 0) := by
  have sn : 0 < √n := Real.sqrt_pos.2 hn
  have two : 0 < 2 * n := by positivity
  have mn : min (2 * n * x) 0 = 2 * n * min x 0 := by
    rw [mul_min_of_nonneg _ _ two.le, mul_zero]
  have mx : max (2 * n * x) 0 = 2 * n * max x 0 := by
    rw [mul_max_of_nonneg _ _ two.le, mul_zero]
  have main : ∀ z : ℝ,
      linear (walk fun y => (stepOf (cfg (fun y => if y < 0 then a else b) U y) : ℝ)) z
        = linear (walk fun y => (stepOf (cfg (fun _ => 0) U y) : ℝ)) z
          + Real.tanh a * min z 0 + Real.tanh b * max z 0
          + linear (walk fun y => xi a y U) (min z 0)
          + linear (walk fun y => xi b y U) (max z 0) := by
    intro z
    have f : walk (fun y => (stepOf (cfg (fun y => if y < 0 then a else b) U y) : ℝ))
        = fun m => walk (fun y => (stepOf (cfg (fun _ => 0) U y) : ℝ)) m
          + Real.tanh a * ((min m 0 : ℤ) : ℝ) + Real.tanh b * ((max m 0 : ℤ) : ℝ)
          + walk (fun y => xi a y U) (min m 0) + walk (fun y => xi b y U) (max m 0) :=
      funext (walk_cfg a b U)
    rw [f, linear_add, linear_add, linear_add, linear_add, linear_const_mul, linear_const_mul,
      linear_comp_min (fun m : ℤ => (m : ℝ)), linear_comp_max (fun m : ℤ => (m : ℝ)),
      linear_comp_min (walk fun y => xi a y U), linear_comp_max (walk fun y => xi b y U),
      linear_id, linear_id]
  unfold scaledWalk
  rw [main, mn, mx]
  have r : (√n)⁻¹ * n = √n := by
    rw [inv_mul_eq_div, Real.div_sqrt]
  have key : ∀ s t : ℝ, (√n)⁻¹ * (s * (2 * n * t)) = 2 * √n * (s * t) := by
    intro s t
    calc (√n)⁻¹ * (s * (2 * n * t)) = 2 * ((√n)⁻¹ * n) * (s * t) := by ring
      _ = 2 * √n * (s * t) := by rw [r]
  rw [mul_add, mul_add, mul_add, mul_add, key, key]
  ring

/-! ## The limit of the start -/

theorem tendsto_drift (a : ℝ) :
    Tendsto (fun T => 2 * √(scale T) * Real.tanh (a * T ^ (-(1 / 3 : ℝ)))) atTop
      (𝓝 (2 ^ (2 / 3 : ℝ) * a)) := by
  have d : HasDerivAt (fun s => Real.tanh (a * s)) a 0 := by
    have f : (fun s => Real.tanh (a * s)) = fun s => Real.sinh (a * s) / Real.cosh (a * s) :=
      funext fun s => Real.tanh_eq_sinh_div_cosh _
    rw [f]
    have l : HasDerivAt (fun s : ℝ => a * s) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have h := (l.sinh).div (l.cosh) (Real.cosh_pos _).ne'
    simpa using h
  have small : Tendsto (fun T : ℝ => T ^ (-(1 / 3 : ℝ))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_rpow_neg_atTop (by norm_num), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T T0
    exact (Real.rpow_pos_of_pos T0 _).ne'
  have slope := (hasDerivAt_iff_tendsto_slope.1 d).comp small
  have lim := slope.const_mul (2 * (2 : ℝ) ^ (-(1 / 3 : ℝ)))
  have e : 2 * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * a = 2 ^ (2 / 3 : ℝ) * a := by
    congr 1
    have : (2 : ℝ) ^ (2 / 3 : ℝ) = 2 ^ (1 : ℝ) * 2 ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add two_pos]
      norm_num
    rw [this, Real.rpow_one]
  rw [e] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T T0
  have h2 : (0 : ℝ) ≤ T / 2 := by positivity
  have sq : √(scale T) = (T / 2) ^ (1 / 3 : ℝ) := by
    rw [scale, Real.sqrt_eq_rpow, ← Real.rpow_mul h2]
    norm_num
  have split : (T / 2) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (T ^ (-(1 / 3 : ℝ)))⁻¹ := by
    rw [Real.div_rpow T0.le two_pos.le, Real.rpow_neg two_pos.le, Real.rpow_neg T0.le, inv_inv,
      div_eq_inv_mul]
  simp only [Function.comp_apply, slope_def_field, mul_zero, Real.tanh_zero, sub_zero]
  rw [sq, split]
  ring

theorem abs_cornerDrift_le (a b x : ℝ) : |a * min x 0 + b * max x 0| ≤ (|a| + |b|) * |x| := by
  have m1 : |min x 0| ≤ |x| := by
    rcases le_total x 0 with s | s
    · rw [min_eq_left s]
    · rw [min_eq_right s, abs_zero]
      exact abs_nonneg _
  have m2 : |max x 0| ≤ |x| := by
    rcases le_total x 0 with s | s
    · rw [max_eq_right s, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left s]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left m1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left m2 (abs_nonneg _))

/-- The drift divided by the weight. -/
noncomputable def driftW (a b : ℝ) : ℝ →ᵇ ℝ := wdiv fun x => a * min x 0 + b * max x 0

theorem driftW_apply (a b x : ℝ) : driftW a b x = (a * min x 0 + b * max x 0) / (1 + |x|) := by
  refine wdiv_apply (by fun_prop) (C := |a| + |b|) (fun y => ?_) x
  have p : 0 < 1 + |y| := by positivity
  rw [abs_div, abs_of_pos p, div_le_iff₀ p]
  refine (abs_cornerDrift_le a b y).trans (mul_le_mul_of_nonneg_left (by linarith) ?_)
  positivity

theorem tendsto_driftW {u v : ℝ → ℝ} {a b : ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun T => dist (driftW (u T) (v T)) (driftW a b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun T => |u T - a| + |v T - b|) atTop (𝓝 0) := by
    have := (hu.sub_const a).abs.add (hv.sub_const b).abs
    simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun T => ?_) lim
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
  rw [Real.dist_eq, driftW_apply, driftW_apply, ← sub_div]
  have p : 0 < 1 + |x| := by positivity
  rw [abs_div, abs_of_pos p, div_le_iff₀ p]
  have e : u T * min x 0 + v T * max x 0 - (a * min x 0 + b * max x 0)
      = (u T - a) * min x 0 + (v T - b) * max x 0 := by ring
  rw [e]
  refine (abs_cornerDrift_le _ _ x).trans (mul_le_mul_of_nonneg_left (by linarith) ?_)
  positivity

/-- Multiplication by the weight, into `C(ℝ, ℝ)`. -/
def unweight : C(ℝ →ᵇ ℝ, C(ℝ, ℝ)) :=
  ContinuousMap.curry ⟨fun p : (ℝ →ᵇ ℝ) × ℝ => (1 + |p.2|) * p.1 p.2,
    (continuous_const.add continuous_snd.abs).mul continuous_eval⟩

theorem unweight_apply (g : ℝ →ᵇ ℝ) (x : ℝ) : unweight g x = (1 + |x|) * g x := rfl

/-- The weighted height of the corner start. -/
noncomputable def cornerW (a' b' T : ℝ) (U : ℤ → ℝ) : ℝ →ᵇ ℝ :=
  wdiv (scaledWalk (fun y (η : Config) => (stepOf (η y) : ℝ)) 2 (scale T) (cfg (fun _ => 0) U))
    + driftW (2 * √(scale T) * Real.tanh (a' * T ^ (-(1 / 3 : ℝ))))
      (2 * √(scale T) * Real.tanh (b' * T ^ (-(1 / 3 : ℝ))))
    + wdiv (fun x => scaledWalk (xi (a' * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (min x 0))
    + wdiv (fun x => scaledWalk (xi (b' * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (max x 0))

theorem Fluct.comp_clip {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ → ℝ} {C h : ℝ} (hF : Fluct P f C h) (c : ℝ → ℝ) (mono : Monotone c)
    (lip : ∀ x y, x ≤ y → c y - c x ≤ y - x) : Fluct P (fun ω x => f ω (c x)) C h := by
  intro a L b hL Lpos bpos
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) (hF (c a) L b hL Lpos bpos)
  rintro ω ⟨y, hy, big⟩
  refine ⟨c y, ⟨mono hy.1, ?_⟩, big⟩
  have u := mono hy.2
  have v := lip a (a + L) (by linarith)
  linarith

theorem isRandomPath_comp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ → ℝ} (hf : IsRandomPath f)
    {c : ℝ → ℝ} (cc : Continuous c) (c0 : c 0 = 0) : IsRandomPath fun ω x => f ω (c x) :=
  ⟨fun ω => (hf.continuous ω).comp cc, fun ω => by rw [c0, hf.zero], fun x => hf.measurable _⟩

theorem lip_min (x y : ℝ) (h : x ≤ y) : min y 0 - min x 0 ≤ y - x := by
  rcases le_total x 0 with a | a <;> rcases le_total y 0 with b | b <;>
    simp [a, b] <;> linarith

theorem lip_max (x y : ℝ) (h : x ≤ y) : max y 0 - max x 0 ≤ y - x := by
  rcases le_total x 0 with a | a <;> rcases le_total y 0 with b | b <;>
    simp [a, b] <;> linarith

theorem tendsto_cornerT (a : ℝ) :
    Tendsto (fun T : ℝ => a * T ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).const_mul a
  rwa [mul_zero] at this

theorem tendsto_walkConst (a : ℝ) :
    Tendsto (fun T => walkConst uniforms (xi (a * T ^ (-(1 / 3 : ℝ))))
      (∫ U, xi (a * T ^ (-(1 / 3 : ℝ))) 0 U ^ 2 ∂uniforms) 2) atTop (𝓝 0) := by
  have m4 := tendsto_moment (tendsto_cornerT a) (k := 4) (by norm_num)
  have m2 := tendsto_moment (tendsto_cornerT a) (k := 2) (by norm_num)
  have := ((m4.add ((m2.pow 2).const_mul 3)).const_mul 16).mul_const ((3 * (2 : ℝ)) ^ 2)
  simpa [walkConst] using this

/-- A small walk, read on one side. -/
theorem small_side (a : ℝ) (c : ℝ → ℝ) (cc : Continuous c) (c0 : c 0 = 0) (mono : Monotone c)
    (lip : ∀ x y, x ≤ y → c y - c x ≤ y - x) :
    (∀ T, AEStronglyMeasurable
      (fun U => wdiv (fun x => scaledWalk (xi (a * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (c x)))
      uniforms) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun T => uniforms.real {U | ε < ‖wdiv
      (fun x => scaledWalk (xi (a * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (c x))‖}) atTop (𝓝 0) := by
  have path : ∀ T, IsRandomPath fun U x =>
      scaledWalk (xi (a * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (c x) := fun T =>
    isRandomPath_comp (isRandomPath_scaledWalk (isStep_xi _) 2 (scale T)) cc c0
  have fl : ∀ T, Fluct uniforms (fun U x =>
        scaledWalk (xi (a * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (c x))
      (walkConst uniforms (xi (a * T ^ (-(1 / 3 : ℝ))))
        (∫ U, xi (a * T ^ (-(1 / 3 : ℝ))) 0 U ^ 2 ∂uniforms) 2) (2⁻¹ * (scale T)⁻¹) := fun T =>
    Fluct.comp_clip (fluct_scaledWalk (isStep_xi _) two_pos (scale T)) c mono lip
  refine ⟨fun T => aestronglyMeasurable_wdiv (path T) (walkConst_nonneg _ _ _ _) (fl T),
    fun ε hε => ?_⟩
  have lim := tendsto_walkConst a
  have bound : Tendsto (fun T => walkConst uniforms (xi (a * T ^ (-(1 / 3 : ℝ))))
        (∫ U, xi (a * T ^ (-(1 / 3 : ℝ))) 0 U ^ 2 ∂uniforms) 2 * 2 ^ 2 / (ε / 2) ^ 4
      + 200 * walkConst uniforms (xi (a * T ^ (-(1 / 3 : ℝ))))
        (∫ U, xi (a * T ^ (-(1 / 3 : ℝ))) 0 U ^ 2 ∂uniforms) 2 / (ε ^ 4 * 1 ^ 2)) atTop
      (𝓝 0) := by
    have := ((lim.mul_const (2 ^ 2)).div_const ((ε / 2) ^ 4)).add
      ((lim.const_mul 200).div_const (ε ^ 4 * 1 ^ 2))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ bound
  filter_upwards [tendsto_scale.eventually_ge_atTop 1] with T hT
  refine small_of_fluct (path T) (walkConst_nonneg _ _ _ _) (fl T) ?_ hε
  have : (scale T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  linarith

set_option maxHeartbeats 1600000 in
/-- **The corner start converges**, in the weighted uniform norm. -/
theorem convLaw_cornerW {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : StandardBM P B) (a' b' : ℝ) :
    (∀ T, AEStronglyMeasurable (cornerW a' b' T) uniforms) ∧
    ConvLaw atTop (cornerW a' b') uniforms
      (fun ω => wdiv (twoSided (√2) B ω)
        + driftW (2 ^ (2 / 3 : ℝ) * a') (2 ^ (2 / 3 : ℝ) * b')) (P.prod P) := by
  have := isProbabilityMeasure_fairLaw
  set ξ : ℤ → Config → ℝ := fun y η => (stepOf (η y) : ℝ) with hξ
  set c := driftW (2 ^ (2 / 3 : ℝ) * a') (2 ^ (2 / 3 : ℝ) * b') with hc
  have fair : uniforms.map (cfg fun _ => 0) = fairLaw := map_cfg _
  have hpath : ∀ T, IsRandomPath fun η => scaledWalk ξ 2 (scale T) η := fun T =>
    isRandomPath_scaledWalk isStep_fair 2 (scale T)
  have mfair : ∀ T, AEStronglyMeasurable (fun η => wdiv (scaledWalk ξ 2 (scale T) η))
      fairLaw := fun T =>
    aestronglyMeasurable_wdiv (hpath T) (walkConst_nonneg _ _ _ _)
      (fluct_scaledWalk isStep_fair two_pos (scale T))
  have mp : MeasurePreserving (cfg fun _ => 0) uniforms fairLaw := ⟨measurable_cfg _, fair⟩
  have m0 : ∀ T, AEStronglyMeasurable
      (fun U => wdiv (scaledWalk ξ 2 (scale T) (cfg (fun _ => 0) U))) uniforms :=
    fun T => (mfair T).comp_measurePreserving mp
  obtain ⟨ma, sa⟩ := small_side a' (fun x => min x 0) (by fun_prop) (min_self 0)
    (fun x y h => min_le_min h le_rfl) lip_min
  obtain ⟨mb, sb⟩ := small_side b' (fun x => max x 0) (by fun_prop) (max_self 0)
    (fun x y h => max_le_max h le_rfl) lip_max
  have mZ : ∀ T, AEStronglyMeasurable (cornerW a' b' T) uniforms := fun T =>
    (((m0 T).add aestronglyMeasurable_const).add (ma T)).add (mb T)
  refine ⟨mZ, ?_⟩
  have path0 := isRandomPath_twoSided hB (√2)
  have fl0 := fluct_twoSided hB (√2)
  have hC : (0 : ℝ) ≤ 272 * (√2) ^ 4 * (gaussFour + 3) := by
    have : 0 ≤ gaussFour := integral_nonneg fun x => by positivity
    positivity
  have mG : AEStronglyMeasurable (fun ω => wdiv (twoSided (√2) B ω)) (P.prod P) :=
    aestronglyMeasurable_wdiv path0 hC fl0
  have mZ0 : AEStronglyMeasurable (fun ω => wdiv (twoSided (√2) B ω) + c) (P.prod P) :=
    mG.add aestronglyMeasurable_const
  refine convLaw_of_approx mZ mZ0 fun ε hε => ⟨fun T U =>
    wdiv (scaledWalk ξ 2 (scale T) (cfg (fun _ => 0) U)) + c,
    fun ω => wdiv (twoSided (√2) B ω) + c, fun T => (m0 T).add aestronglyMeasurable_const, mZ0,
    ?_, ?_, ?_⟩
  · intro F
    have d := donsker_brownian (c := 2) isStep_fair two_pos tendsto_scale hB
    have e : √(2 * 1) = √2 := by rw [mul_one]
    rw [e] at d
    have h := d (F.compContinuous ⟨fun g => g + c, continuous_id.add continuous_const⟩)
    refine h.congr fun T => ?_
    have m : AEStronglyMeasurable (fun η => F (wdiv (scaledWalk ξ 2 (scale T) η) + c))
        fairLaw := F.continuous.comp_aestronglyMeasurable
      ((mfair T).add aestronglyMeasurable_const)
    rw [← fair] at m
    have i := integral_map (measurable_cfg fun _ => 0).aemeasurable m
    rw [fair] at i
    exact i
  · have e3 : (0 : ℝ) < ε / 3 := by positivity
    have t1 := tendsto_driftW (tendsto_drift a') (tendsto_drift b')
    have t2 := (sa _ e3).add (sb _ e3)
    rw [add_zero] at t2
    filter_upwards [t1.eventually_le_const e3, t2.eventually_le_const hε] with T d1 d2
    refine le_trans (measureReal_mono (t := {U | ε / 3 < ‖wdiv (fun x =>
        scaledWalk (xi (a' * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (min x 0))‖}
      ∪ {U | ε / 3 < ‖wdiv (fun x =>
        scaledWalk (xi (b' * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (max x 0))‖}) ?_
      (measure_ne_top _ _)) ((measureReal_union_le _ _).trans d2)
    intro U hU
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨n1, n2⟩ := hcon
    rw [mem_ofPred_eq, not_lt] at n1 n2
    refine absurd hU (not_lt.2 ?_)
    rw [dist_eq_norm] at d1 ⊢
    unfold cornerW
    rw [← hc] at d1
    set u := wdiv (scaledWalk ξ 2 (scale T) (cfg (fun _ => 0) U))
    set v := driftW (2 * √(scale T) * Real.tanh (a' * T ^ (-(1 / 3 : ℝ))))
      (2 * √(scale T) * Real.tanh (b' * T ^ (-(1 / 3 : ℝ))))
    set w := wdiv (fun x =>
      scaledWalk (xi (a' * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (min x 0))
    set z := wdiv (fun x =>
      scaledWalk (xi (b' * T ^ (-(1 / 3 : ℝ)))) 2 (scale T) U (max x 0))
    have e : u + v + w + z - (u + c) = (v - c) + w + z := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (v - c) w
    linarith
  · have e : {ω : Ω × Ω | ε < dist (wdiv (twoSided (√2) B ω) + c)
        (wdiv (twoSided (√2) B ω) + c)} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω h => ?_
      rw [mem_ofPred_eq, dist_self] at h
      exact absurd h (not_lt.2 hε.le)
    rw [e, measureReal_empty]
    exact hε.le

set_option maxHeartbeats 1600000 in
/-- The weighted height of the corner start is `cornerW`. -/
theorem startW_cfg (a' b' : ℝ) {T : ℝ} (hT : 0 < T) (U : ℤ → ℝ) :
    startW T (cfg (fun y => if y < 0 then a' * T ^ (-(1 / 3 : ℝ))
      else b' * T ^ (-(1 / 3 : ℝ))) U, 0) = cornerW a' b' T U := by
  have n0 : 0 < scale T := Real.rpow_pos_of_pos (by linarith) _
  set a := a' * T ^ (-(1 / 3 : ℝ)) with ha
  set b := b' * T ^ (-(1 / 3 : ℝ)) with hb
  ext x
  have key : ∀ η : Config, startW T (η, 0) x
      = scaledWalk (fun y (η : Config) => (stepOf (η y) : ℝ)) 2 (scale T) η x / (1 + |x|) := by
    intro η
    rw [startW_apply, rescale_zero_eq hT]
    unfold scaledWalk
    congr 2
    congr 1
    · funext m
      rw [heightOf_cast, Int.cast_zero, zero_add]
    · ring
  have fair : wdiv (scaledWalk (fun y (η : Config) => (stepOf (η y) : ℝ)) 2 (scale T)
        (cfg (fun _ => 0) U)) x
      = scaledWalk (fun y (η : Config) => (stepOf (η y) : ℝ)) 2 (scale T)
        (cfg (fun _ => 0) U) x / (1 + |x|) := by
    rw [← startW_eq_scaledWalk hT, key]
  have side : ∀ (s : ℝ) (c : ℝ → ℝ), Continuous c → (∀ x, |c x| ≤ |x|) →
      wdiv (fun x => scaledWalk (xi s) 2 (scale T) U (c x)) x
        = scaledWalk (xi s) 2 (scale T) U (c x) / (1 + |x|) := by
    intro s c cc cle
    have path := isRandomPath_scaledWalk (isStep_xi s) 2 (scale T)
    have step : ∀ y, |xi s y U| ≤ 3 := fun y => abs_dstep_le s (U y)
    have walkb : ∀ m : ℤ, |walk (fun y => xi s y U) m| ≤ 3 * |(m : ℝ)| := by
      intro m
      unfold walk
      split_ifs with h
      · refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun y _ => step y).trans (le_of_eq ?_))
        have c : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
        rw [Finset.sum_const, Int.card_Ico, sub_zero, nsmul_eq_mul, c,
          abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ m), mul_comm]
      · rw [abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun y _ => step y).trans (le_of_eq ?_))
        have m0 : m ≤ 0 := by omega
        have c : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -m by omega)
        rw [Finset.sum_const, Int.card_Ico, zero_sub, nsmul_eq_mul, c,
          abs_of_nonpos (by exact_mod_cast m0 : (m : ℝ) ≤ 0), mul_comm]
    have lin : ∀ z : ℝ, |linear (walk fun y => xi s y U) z| ≤ 3 * (|z| + 2) := by
      intro z
      have f1 := Int.floor_le z
      have f2 := Int.lt_floor_add_one z
      have z1 := le_abs_self z
      have z2 := neg_abs_le z
      have at_ : ∀ m : ℤ, |(m : ℝ)| ≤ |z| + 2 →
          |walk (fun y => xi s y U) m| ≤ 3 * (|z| + 2) := fun m hm =>
        (walkb m).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
      have a := abs_le.1 (at_ ⌊z⌋ (abs_le.2 ⟨by linarith, by linarith⟩))
      have b := abs_le.1 (at_ (⌊z⌋ + 1) (abs_le.2
        ⟨by push_cast; linarith, by push_cast; linarith⟩))
      have t0 : 0 ≤ z - ⌊z⌋ := by linarith
      have t1 : 0 ≤ 1 - (z - ⌊z⌋) := by linarith
      have e : linear (walk fun y => xi s y U) z
          = (1 - (z - ⌊z⌋)) * walk (fun y => xi s y U) ⌊z⌋
            + (z - ⌊z⌋) * walk (fun y => xi s y U) (⌊z⌋ + 1) := by
        unfold linear
        ring
      have l1 := mul_le_mul_of_nonneg_left a.1 t1
      have l2 := mul_le_mul_of_nonneg_left b.1 t0
      have u1 := mul_le_mul_of_nonneg_left a.2 t1
      have u2 := mul_le_mul_of_nonneg_left b.2 t0
      rw [e, abs_le]
      constructor <;> linarith
    set K : ℝ := (√(scale T))⁻¹ * (3 * (2 * scale T + 2)) with hK
    refine wdiv_apply ((path.continuous U).comp cc) (C := K) (fun y => ?_) x
    have p : 0 < 1 + |y| := by positivity
    rw [abs_div, abs_of_pos p, div_le_iff₀ p]
    unfold scaledWalk
    have i0 : 0 ≤ (√(scale T))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_nonneg i0, hK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((lin _).trans ?_) i0
    have az : |2 * scale T * c y| ≤ 2 * scale T * |y| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * scale T)]
      exact mul_le_mul_of_nonneg_left (cle y) (by positivity)
    have y0 := abs_nonneg y
    have ny := mul_nonneg n0.le y0
    linarith
  have cmin : ∀ x : ℝ, |min x 0| ≤ |x| := fun x => by
    rcases le_total x 0 with s | s
    · rw [min_eq_left s]
    · rw [min_eq_right s, abs_zero]
      exact abs_nonneg _
  have cmax : ∀ x : ℝ, |max x 0| ≤ |x| := fun x => by
    rcases le_total x 0 with s | s
    · rw [max_eq_right s, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left s]
  unfold cornerW
  simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, ← ha, ← hb]
  rw [key, fair, driftW_apply, side a _ (by fun_prop) cmin, side b _ (by fun_prop) cmax,
    scaledWalk_cfg a b n0]
  ring

/-! ## The process from the corner start -/

set_option maxHeartbeats 6000000 in
/-- **TASEP from corner starts.** The points are `(t (τ i), X i)`, where `τ i = 0` stands for the
time `0`. -/
theorem tasep_cornerStarts (a' b' : ℝ)
    (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) (hκ : ∀ t > 0, IsKPZKernel t (κ t))
    (β : Measure C(ℝ, ℝ)) (hβ : IsBrownianLaw β)
    (k n : ℕ) (t : Fin k → ℝ) (ht0 : ∀ i, 0 < t i) (htm : StrictMono t)
    (τ : Fin n → Fin (k + 1)) (X : Fin n → ℝ) (F : (Fin n → ℝ) →ᵇ ℝ) :
    Tendsto (fun T => ∫ w, F (fun i =>
        - scaledHeight (exclusion Bridge.tasep) 1 T w.2 w.1 0
            ((Fin.cons 0 t : Fin (k + 1) → ℝ) (τ i)) (X i))
          ∂((cornerLaw (a' * T ^ (-(1 / 3 : ℝ))) (b' * T ^ (-(1 / 3 : ℝ)))).prod
            (clockLaw ℤ)))
      atTop (𝓝 (∫ h, pathMeanFrom κ t (h - cornerDrift a' b')
        (fun r => F (fun i => r (τ i) (X i))) ∂β)) := by
  have := isProbabilityMeasure_clockLaw ℤ
  have := hβ.1
  have supp : Bridge.tasep.support.Nonempty := by
    rw [Bridge.tasep_support]
    exact Finset.singleton_nonempty _
  obtain ⟨Ω, _, P, B, _, hB⟩ := exists_standardBM
  have eβ : (P.prod P).map (brownPath hB) = β := (isBrownianLaw_brownPath hB).unique hβ
  obtain ⟨mZ, conv⟩ := convLaw_cornerW hB a' b'
  set cd : C(ℝ, ℝ) := cornerDrift a' b' with hcd
  set Z0 : Ω × Ω → (ℝ →ᵇ ℝ) := fun ω => wdiv (twoSided (√2) B ω)
    + driftW (2 ^ (2 / 3 : ℝ) * a') (2 ^ (2 / 3 : ℝ) * b') with hZ0
  have path0 := isRandomPath_twoSided hB (√2)
  have fl0 := fluct_twoSided hB (√2)
  have hC : (0 : ℝ) ≤ 272 * (√2) ^ 4 * (gaussFour + 3) := by
    have : 0 ≤ gaussFour := integral_nonneg fun x => by positivity
    positivity
  have mZ0 : AEStronglyMeasurable Z0 (P.prod P) :=
    (aestronglyMeasurable_wdiv path0 hC fl0).add aestronglyMeasurable_const
  have lim0 : ∀ᵐ ω ∂(P.prod P), -(unweight (Z0 ω)) = brownPath hB ω - cd := by
    filter_upwards [ae_wdiv_apply path0 hC fl0] with ω hω
    ext x
    have p : (1 + |x|) ≠ 0 := by positivity
    change -((1 + |x|) * Z0 ω x) = -twoSided (√2) B ω x - cd x
    have c : cd x = 2 ^ (2 / 3 : ℝ) * (a' * min x 0 + b' * max x 0) := rfl
    simp only [hZ0, BoundedContinuousFunction.coe_add, Pi.add_apply]
    rw [hω x, driftW_apply, c]
    field_simp
    ring
  set s : ℝ → ℤ → ℝ := fun T y =>
    if y < 0 then a' * T ^ (-(1 / 3 : ℝ)) else b' * T ^ (-(1 / 3 : ℝ)) with hs
  set S : ℝ → (ℤ → ℝ) → Config × ℤ := fun T U => (cfg (s T) U, 0) with hS
  have mS : ∀ T, Measurable (S T) := fun T => (measurable_cfg _).prodMk measurable_const
  have prof_eq : ∀ T : ℝ, 0 < T → ∀ U, prof T (S T U) = unweight (cornerW a' b' T U) := by
    intro T T0 U
    have e := startW_cfg a' b' T0 U
    ext x
    rw [unweight_apply, ← e, startW_apply]
    change rescale T 0 (heightOf (cfg (s T) U) 0) x = _
    have p : (1 + |x|) ≠ 0 := by positivity
    field_simp
    rfl
  set V : ℝ → (ℤ → ℝ) → (Fin 0 → ℝ) := fun _ _ => Fin.elim0 with hV
  set g : C(ℝ, ℝ) → (Fin 0 → ℝ) × C(ℝ, ℝ) := fun h => (Fin.elim0, h - cd) with hg
  have cg : Continuous g := continuous_const.prodMk (continuous_id.sub continuous_const)
  set ν : Measure ((Fin 0 → ℝ) × C(ℝ, ℝ)) := β.map g with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff cg.measurable.aemeasurable).2 inferInstance
  have hlaw : ∀ G : (Fin 0 → ℝ) × C(ℝ, ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ U, G (V T U, -prof T (S T U)) ∂uniforms) atTop
        (𝓝 (∫ z, G z ∂ν)) := by
    intro G
    have h := conv (G.compContinuous ⟨fun w => (Fin.elim0, -(unweight w)),
      continuous_const.prodMk (unweight.continuous.neg)⟩)
    have target : ∫ ω, G (Fin.elim0, -(unweight (Z0 ω))) ∂(P.prod P) = ∫ z, G z ∂ν := by
      rw [hν, integral_map cg.measurable.aemeasurable G.continuous.aestronglyMeasurable,
        ← eβ, integral_map (measurable_brownPath hB).aemeasurable
        (G.continuous.comp cg).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [lim0] with ω hω
      rw [hω]
    rw [← target]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T T0
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    change G (Fin.elim0, -(unweight (cornerW a' b' T U))) = _
    rw [prof_eq T T0 U]
  have hlin : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ T in atTop,
      uniforms.real {U | prof T (S T U) ∉ bounded M} ≤ ε := by
    intro ε hε
    set χ : ℕ → (ℝ →ᵇ ℝ) →ᵇ ℝ := fun M =>
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun w => max 0 (min 1 (‖w‖ - M + 1)))
        (continuous_const.max (continuous_const.min
          ((continuous_norm.sub continuous_const).add continuous_const)))
        1 (fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _)) with hχ
    have dct : Tendsto (fun M : ℕ => ∫ ω, χ M (Z0 ω) ∂(P.prod P)) atTop (𝓝 0) := by
      have z : (0 : ℝ) = ∫ _ : Ω × Ω, (0 : ℝ) ∂(P.prod P) := by simp
      rw [z]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun M => (χ M).continuous.comp_aestronglyMeasurable mZ0) (integrable_const _)
        (fun M => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · change ‖max 0 (min 1 (‖Z0 ω‖ - M + 1))‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖Z0 ω‖ + 1)] with M hM
        change (0 : ℝ) = max 0 (min 1 (‖Z0 ω‖ - M + 1))
        rw [max_eq_left]
        exact (min_le_right _ _).trans (by linarith)
    obtain ⟨M, hM⟩ := (dct.eventually_lt_const hε).exists
    refine ⟨M, ?_⟩
    filter_upwards [(conv (χ M)).eventually_lt_const hM, eventually_gt_atTop (0 : ℝ)]
      with T hT T0
    have int : Integrable (fun U => χ M (cornerW a' b' T U)) uniforms :=
      Integrable.of_bound ((χ M).continuous.comp_aestronglyMeasurable (mZ T)) ‖χ M‖
        (ae_of_all _ fun U => (χ M).norm_coe_le_norm _)
    have markov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun U => (le_max_left _ _ : (0 : ℝ) ≤ χ M (cornerW a' b' T U))) int 1
    rw [one_mul] at markov
    refine le_trans (measureReal_mono (fun U hU => ?_) (measure_ne_top _ _))
      (markov.trans hT.le)
    change (1 : ℝ) ≤ max 0 (min 1 (‖cornerW a' b' T U‖ - M + 1))
    refine le_max_of_le_right (le_min le_rfl ?_)
    have big : (M : ℝ) < ‖cornerW a' b' T U‖ := by
      by_contra hcon
      refine hU fun x => ?_
      rw [prof_eq T T0 U, unweight_apply, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + |x|), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← Real.norm_eq_abs]
      exact ((cornerW a' b' T U).norm_coe_le_norm x).trans (not_lt.1 hcon)
    linarith
  -- the points at the time `0` and at the later times
  have main : ∀ (m j : ℕ) (u : Fin m → ℝ), (∀ i, 0 < u i) → StrictMono u →
      ∀ (σ : Fin j → Fin m) (Y : Fin j → ℝ) (y : Fin n → ℝ)
        (G : ((Fin 0 → ℝ) × ((Fin j → ℝ) × (Fin n → ℝ))) →ᵇ ℝ),
      Tendsto (fun T => ∫ w, G (Fin.elim0, (fun i =>
          - scaledHeight (exclusion Bridge.tasep) (drift Bridge.tasep) T w.2 (S T w.1).1
              (S T w.1).2 (u (σ i)) (Y i),
          fun i => -prof T (S T w.1) (y i))) ∂(uniforms.prod (clockLaw ℤ)))
        atTop (𝓝 (∫ z, chainMean κ m (increments u) z.2
          (fun r => G (z.1, (fun i => r (σ i) (Y i), fun i => z.2 (y i)))) ∂ν)) := by
    intro m j u hu um σ Y y G
    have every : EveryStartN Bridge.tasep m := fun η a ha A hA h₀ hh κ hκ n =>
      everyStartAt_tasep η a ha A hA h₀ hh κ hκ m n
    exact randomStart_compact every uniforms S mS (fun _ _ => Even.zero) V
      (fun _ => measurable_const) ν hlaw hlin κ hκ j n u hu um σ Y y G
  -- rewriting the integrals
  have change_law : ∀ T : ℝ, ∫ w, F (fun i =>
        - scaledHeight (exclusion Bridge.tasep) 1 T w.2 w.1 0
            ((Fin.cons 0 t : Fin (k + 1) → ℝ) (τ i)) (X i))
          ∂((cornerLaw (a' * T ^ (-(1 / 3 : ℝ))) (b' * T ^ (-(1 / 3 : ℝ)))).prod
            (clockLaw ℤ))
      = ∫ w, F (fun i =>
        - scaledHeight (exclusion Bridge.tasep) 1 T w.2 (cfg (s T) w.1) 0
            ((Fin.cons 0 t : Fin (k + 1) → ℝ) (τ i)) (X i)) ∂(uniforms.prod (clockLaw ℤ)) := by
    intro T
    have law : uniforms.map (cfg (s T))
        = cornerLaw (a' * T ^ (-(1 / 3 : ℝ))) (b' * T ^ (-(1 / 3 : ℝ))) := by
      rw [map_cfg]
      unfold cornerLaw
      congr 1
      funext y
      simp only [hs]
      split_ifs <;> rfl
    have mp : MeasurePreserving (cfg (s T)) uniforms
        (cornerLaw (a' * T ^ (-(1 / 3 : ℝ))) (b' * T ^ (-(1 / 3 : ℝ)))) :=
      ⟨measurable_cfg _, law⟩
    have mpp := mp.prod (MeasurePreserving.id (clockLaw ℤ))
    have meas : Measurable fun w : Config × Marks ℤ => F (fun i =>
        - scaledHeight (exclusion Bridge.tasep) 1 T w.2 w.1 0
            ((Fin.cons 0 t : Fin (k + 1) → ℝ) (τ i)) (X i)) :=
      F.continuous.measurable.comp (measurable_pi_iff.2 fun i =>
        (measurable_scaledHeight_rule (exclusion Bridge.tasep)
          (measurable_rate_exclusion _) _ _ _ _).neg)
    have h := integral_map (μ := uniforms.prod (clockLaw ℤ))
      (φ := Prod.map (cfg (s T)) id) mpp.measurable.aemeasurable
      (f := fun w : Config × Marks ℤ => F (fun i =>
        - scaledHeight (exclusion Bridge.tasep) 1 T w.2 w.1 0
            ((Fin.cons 0 t : Fin (k + 1) → ℝ) (τ i)) (X i)))
      meas.aestronglyMeasurable
    rw [mpp.map_eq] at h
    exact h
  simp only [change_law]
  have zero : ∀ (T : ℝ), ∀ᵐ w ∂(uniforms.prod (clockLaw ℤ)), ∀ x : ℝ,
      scaledHeight (exclusion Bridge.tasep) 1 T w.2 (cfg (s T) w.1) 0 0 x
        = prof T (S T w.1) x := by
    intro T
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_wait_pos] with w hw x
    unfold scaledHeight
    simp only [zero_mul, zero_div, state_zero supp hw]
    rw [mul_zero, add_zero]
    rfl
  have dr : drift Bridge.tasep = 1 := Bridge.drift_tasep
  rcases Nat.eq_zero_or_pos k with rfl | kpos
  · have τ0 : ∀ i, τ i = 0 := fun i => Subsingleton.elim (α := Fin 1) _ _
    set G : ((Fin 0 → ℝ) × ((Fin 0 → ℝ) × (Fin n → ℝ))) →ᵇ ℝ :=
      F.compContinuous ⟨fun z => z.2.2, continuous_snd.comp continuous_snd⟩ with hG
    have h := main 0 0 t ht0 htm Fin.elim0 Fin.elim0 X G
    have target : ∫ z, chainMean κ 0 (increments t) z.2
          (fun r => G (z.1, (fun i => r (Fin.elim0 i) (Fin.elim0 i), fun i => z.2 (X i)))) ∂ν
        = ∫ h, pathMeanFrom κ t (h - cd) (fun r => F (fun i => r (τ i) (X i))) ∂β := by
      rw [hν, integral_map cg.measurable.aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun h => ?_)
        unfold pathMeanFrom
        simp only [τ0]
        rfl
      · have e : (fun z : (Fin 0 → ℝ) × C(ℝ, ℝ) => chainMean κ 0 (increments t) z.2
            (fun r => G (z.1, (fun i => r (Fin.elim0 i) (Fin.elim0 i), fun i => z.2 (X i)))))
            = fun z => F fun i => z.2 (X i) := rfl
        rw [e]
        exact (F.continuous.comp (continuous_pi fun i =>
          (continuous_eval_const (X i)).comp continuous_snd)).aestronglyMeasurable
    rw [target] at h
    refine h.congr fun T => integral_congr_ae ?_
    filter_upwards [zero T] with w hw
    change F (fun i => -prof T (S T w.1) (X i)) = _
    congr 1
    funext i
    rw [τ0 i, Fin.cons_zero, hw]
  · set σ : Fin n → Fin k := fun i =>
      if h : τ i = 0 then ⟨0, kpos⟩ else (τ i).pred h with hσ
    set π : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun z i =>
      if τ i = 0 then z.2 i else z.1 i with hπ
    have cπ : Continuous π := by
      refine continuous_pi fun i => ?_
      simp only [hπ]
      split_ifs
      · exact (continuous_apply i).comp continuous_snd
      · exact (continuous_apply i).comp continuous_fst
    set G : ((Fin 0 → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) →ᵇ ℝ :=
      F.compContinuous ⟨fun z => π z.2, cπ.comp continuous_snd⟩ with hG
    have h := main k n t ht0 htm σ X X G
    have pick : ∀ (h : C(ℝ, ℝ)) (r : Fin k → C(ℝ, ℝ)),
        π (fun i => r (σ i) (X i), fun i => h (X i))
          = fun i => (Fin.cons h r : Fin (k + 1) → C(ℝ, ℝ)) (τ i) (X i) := by
      intro h r
      funext i
      simp only [hπ, hσ]
      by_cases c : τ i = 0
      · rw [if_pos c, c, Fin.cons_zero]
      · rw [if_neg c, dif_neg c]
        conv_rhs => rw [← Fin.succ_pred (τ i) c, Fin.cons_succ]
    have target : ∫ z, chainMean κ k (increments t) z.2
          (fun r => G (z.1, (fun i => r (σ i) (X i), fun i => z.2 (X i)))) ∂ν
        = ∫ h, pathMeanFrom κ t (h - cd) (fun r => F (fun i => r (τ i) (X i))) ∂β := by
      have eG : ∀ (z : (Fin 0 → ℝ) × C(ℝ, ℝ)),
          (fun r : Fin k → C(ℝ, ℝ) => G (z.1, (fun i => r (σ i) (X i), fun i => z.2 (X i))))
            = fun r => F fun i => (Fin.cons z.2 r : Fin (k + 1) → C(ℝ, ℝ)) (τ i) (X i) := by
        intro z
        funext r
        change F (π (fun i => r (σ i) (X i), fun i => z.2 (X i))) = _
        rw [pick]
      have hd : ∀ i : Fin k, IsMarkovKernel (κ (increments t i)) := by
        intro i
        refine (hκ _ ?_).markov
        unfold increments
        rcases i with ⟨i, hi⟩
        rcases i with _ | i
        · simpa using ht0 ⟨0, hi⟩
        · have e : (⟨i + 1, hi⟩ : Fin k).castSucc =
              (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin k).succ := rfl
          rw [e, Fin.cons_succ]
          exact sub_pos.2 (htm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
      have mF : Measurable fun q : ((Fin 0 → ℝ) × C(ℝ, ℝ)) × (Fin k → C(ℝ, ℝ)) =>
          F fun i => (Fin.cons q.1.2 q.2 : Fin (k + 1) → C(ℝ, ℝ)) (τ i) (X i) := by
        refine F.continuous.measurable.comp (measurable_pi_iff.2 fun i => ?_)
        refine (continuous_eval_const (X i)).measurable.comp ?_
        induction τ i using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using measurable_fst.snd
        | succ j => simpa only [Fin.cons_succ] using
            (measurable_pi_apply j).comp measurable_snd
      have sm := stronglyMeasurable_chainMean κ k (increments t) hd
        (A := (Fin 0 → ℝ) × C(ℝ, ℝ)) Prod.snd measurable_snd _ mF
      rw [hν, integral_map cg.measurable.aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun h => ?_)
        unfold pathMeanFrom
        simp only [eG]
        rfl
      · simp only [eG]
        exact sm.aestronglyMeasurable
    rw [target] at h
    refine h.congr fun T => integral_congr_ae ?_
    filter_upwards [zero T] with w hw
    change F (π (_, _)) = _
    congr 1
    funext i
    simp only [hπ, hσ]
    by_cases c : τ i = 0
    · rw [if_pos c, c, Fin.cons_zero, hw]
    · rw [if_neg c, dif_neg c, dr]
      conv_rhs => rw [← Fin.succ_pred (τ i) c, Fin.cons_succ]
      rfl

end FiniteRangeExclusion.Tasep
