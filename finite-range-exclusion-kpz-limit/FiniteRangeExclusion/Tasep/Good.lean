/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Current

/-!
# The typical behaviour of a stationary TASEP at one time

`good_stationary`: for sites with a density within `β / (2 τ)` of one half, with high
probability the current up to the time `τ ^ 3` is near its mean, the initial and the final
heights are near a line everywhere, and the final height has a small modulus of continuity at
the scale `τ ^ 2`.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

open FiniteRangeExclusion FiniteRangeExclusion.Donsker

/-- Independent sites with mean step `m`. -/
noncomputable def bern (m : ℝ) : Measure Bool :=
  ENNReal.ofReal ((1 - m) / 2) • Measure.dirac true
    + ENNReal.ofReal ((1 + m) / 2) • Measure.dirac false

theorem isProbabilityMeasure_bern {m : ℝ} (hm : |m| ≤ 1) : IsProbabilityMeasure (bern m) := by
  have h := abs_le.1 hm
  refine ⟨?_⟩
  unfold bern
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
  congr 1
  ring

theorem meanStep_bern {m : ℝ} (hm : |m| ≤ 1) : meanStep (bern m) = m := by
  have h := abs_le.1 hm
  have d : density (bern m) = (1 - m) / 2 := by
    unfold density Measure.real bern
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton true),
      Measure.dirac_apply' _ (measurableSet_singleton true)]
    simp only [Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true,
      Set.indicator_of_notMem, smul_eq_mul, mul_one, mul_zero, add_zero]
    exact ENNReal.toReal_ofReal (by linarith)
  unfold meanStep
  rw [d]
  ring

/-- The height of a configuration, from height `0` at the origin. -/
def h0 (ζ : Config) (x : ℤ) : ℤ := heightAt 0 (ζ, 0) x

theorem measurable_h0 (x : ℤ) : Measurable fun ζ : Config => (h0 ζ x : ℝ) := by
  have e : (fun ζ : Config => (h0 ζ x : ℝ))
      = fun ζ => walk (fun y => (stepOf (ζ y) : ℝ)) x := by
    funext ζ
    unfold h0 heightAt
    rw [heightOf_cast]
    simp
  rw [e]
  have mstep : ∀ z : ℤ, Measurable fun ζ : Config => (stepOf (ζ z) : ℝ) := fun z =>
    (measurable_of_finite (fun b : Bool => (stepOf b : ℝ))).comp (measurable_pi_apply z)
  unfold walk
  split
  · exact Finset.measurable_fun_sum _ fun z _ => mstep z
  · exact (Finset.measurable_fun_sum _ fun z _ => mstep z).neg

variable (ν : Measure Bool) [IsProbabilityMeasure ν]

/-- The sites where the height leaves the line by more than `M (τ + |x| / τ)`. -/
def offLine (M τ : ℝ) : Set Config :=
  {ζ | ∃ x : ℤ, M * (τ + |(x : ℝ)| / τ) < |(h0 ζ x : ℝ) - x * meanStep ν|}

/-- The sites where the height has a large increment at a short distance. -/
def rough (e L δ τ : ℝ) : Set Config :=
  {ζ | ∃ x y : ℤ, |(x : ℝ)| ≤ L * τ ^ 2 ∧ |(y : ℝ)| ≤ L * τ ^ 2 ∧
    |(x : ℝ) - y| ≤ δ * τ ^ 2 ∧ e * τ < |(h0 ζ y : ℝ) - h0 ζ x - ((y : ℝ) - x) * meanStep ν|}

theorem measurableSet_offLine (M τ : ℝ) : MeasurableSet (offLine ν M τ) := by
  have : offLine ν M τ = ⋃ x : ℤ,
      {ζ | M * (τ + |(x : ℝ)| / τ) < |(h0 ζ x : ℝ) - x * meanStep ν|} := by
    ext ζ
    simp only [offLine, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [this]
  exact MeasurableSet.iUnion fun x =>
    measurableSet_lt measurable_const ((measurable_h0 x).sub_const _).abs

theorem measurableSet_rough (e L δ τ : ℝ) : MeasurableSet (rough ν e L δ τ) := by
  have : rough ν e L δ τ = ⋃ x : ℤ, ⋃ y : ℤ,
      {ζ | |(x : ℝ)| ≤ L * τ ^ 2 ∧ |(y : ℝ)| ≤ L * τ ^ 2 ∧ |(x : ℝ) - y| ≤ δ * τ ^ 2 ∧
        e * τ < |(h0 ζ y : ℝ) - h0 ζ x - ((y : ℝ) - x) * meanStep ν|} := by
    ext ζ
    simp only [rough, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [this]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ?_))
  exact measurableSet_lt measurable_const
    (((measurable_h0 y).sub (measurable_h0 x)).sub_const _).abs

theorem h0_right (ζ : Config) (v : ℤ) (k : ℕ) :
    (h0 ζ (v + k) : ℝ) - h0 ζ v = dev ν ζ v k + k * meanStep ν :=
  heightAt_right ν 0 ζ v k

theorem h0_zero (ζ : Config) : h0 ζ 0 = 0 := by
  unfold h0
  rw [heightAt_zero]
  simp

set_option maxHeartbeats 1600000 in
/-- The height is near the line everywhere. -/
theorem offLine_small {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 1 ≤ τ →
    ∀ (ν : Measure Bool) [IsProbabilityMeasure ν],
      (productLaw ν).real (offLine ν M τ) ≤ ε := by
  set M : ℝ := max 4 (4 * Real.log (8 / ε) + 4) with hM
  have M4 : 4 ≤ M := le_max_left _ _
  have M0 : 0 ≤ M := by linarith
  refine ⟨M, M0, fun τ hτ ν _ => ?_⟩
  have τ0 : 0 < τ := by linarith
  set q : ℝ := Real.exp (-(M / 4)) with hq
  have q0 : 0 < q := Real.exp_pos _
  have qh : q ≤ 1 / 2 := by
    have a : q ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have := Real.exp_neg_one_lt_d9
    linarith
  have qe : q ≤ ε / 8 := by
    have a : Real.log (8 / ε) ≤ M / 4 := by
      have := le_max_right 4 (4 * Real.log (8 / ε) + 4)
      rw [← hM] at this
      linarith
    have b : Real.exp (-(M / 4)) ≤ Real.exp (-Real.log (8 / ε)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at b
    exact b
  set n : ℕ → ℕ := fun j => ⌈((j : ℝ) + 1) * τ ^ 2⌉₊ with hn
  set y : ℕ → ℝ := fun j => M * τ * ((j : ℝ) + 1) with hy
  set E : ℕ → Set Config := fun j => {ζ | ∃ k ≤ n j, y j ≤ |dev ν ζ 0 k|}
    ∪ {ζ | ∃ k ≤ n j, y j ≤ |devBack ν ζ 0 k|} with hE
  have sub : offLine ν M τ ⊆ ⋃ j, E j := by
    rintro ζ ⟨x, hx⟩
    set j : ℕ := ⌊|(x : ℝ)| / τ ^ 2⌋₊ with hj
    have j1 : (j : ℝ) ≤ |(x : ℝ)| / τ ^ 2 := Nat.floor_le (by positivity)
    have j2 : |(x : ℝ)| / τ ^ 2 < j + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ (pow_pos τ0 2)] at j1
    rw [div_lt_iff₀ (pow_pos τ0 2)] at j2
    have th : y j ≤ M * (τ + |(x : ℝ)| / τ) := by
      have : (j : ℝ) * τ ≤ |(x : ℝ)| / τ := by
        rw [le_div_iff₀ τ0]
        linarith
      have := mul_le_mul_of_nonneg_left this M0
      simp only [hy]
      linarith
    have kn : x.natAbs ≤ n j := by
      have a : (x.natAbs : ℝ) = |(x : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have : (x.natAbs : ℝ) ≤ (n j : ℝ) := by
        rw [a]
        exact j2.le.trans (Nat.le_ceil _)
      exact_mod_cast this
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    rcases Int.natAbs_eq x with ex | ex
    · refine Or.inl ⟨x.natAbs, kn, th.trans (hx.le.trans (le_of_eq ?_))⟩
      have d := h0_right ν ζ 0 x.natAbs
      rw [zero_add, ← ex, h0_zero, Int.cast_zero, sub_zero] at d
      have c : ((x.natAbs : ℕ) : ℝ) = x := by
        rw [← Int.cast_natCast (R := ℝ), ← ex]
      rw [d, c, add_sub_cancel_right]
    · refine Or.inr ⟨x.natAbs, kn, th.trans (hx.le.trans (le_of_eq ?_))⟩
      have d := heightAt_left ν 0 ζ 0 x.natAbs
      have e0 : (0 : ℤ) - (x.natAbs : ℤ) = x := by omega
      rw [e0] at d
      change (h0 ζ 0 : ℝ) - h0 ζ x = _ at d
      rw [h0_zero, Int.cast_zero, zero_sub] at d
      have c : ((x.natAbs : ℕ) : ℝ) = -x := by
        have : ((x.natAbs : ℕ) : ℤ) = -x := by omega
        rw [← Int.cast_natCast (R := ℝ), this, Int.cast_neg]
      rw [c] at d
      have : (h0 ζ x : ℝ) - x * meanStep ν = -devBack ν ζ 0 x.natAbs := by linarith
      rw [this, abs_neg]
  have one : ∀ j, (productLaw ν) (E j) ≤ ENNReal.ofReal (4 * q * q ^ j) := by
    intro j
    set θ : ℝ := 1 / (2 * τ) with hθ
    have θ0 : 0 ≤ θ := by positivity
    have θ1 : θ ≤ 1 / 2 := by
      rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have nj : (n j : ℝ) ≤ ((j : ℝ) + 2) * τ ^ 2 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ ((j : ℝ) + 1) * τ ^ 2 by positivity)).le
      have t2 : 1 ≤ τ ^ 2 := one_le_pow₀ hτ
      simp only [hn]
      linarith
    have ex : -θ * y j + (n j : ℝ) * θ ^ 2 ≤ -(M / 4) * ((j : ℝ) + 1) := by
      have a := mul_le_mul_of_nonneg_right nj (sq_nonneg θ)
      have e1 : θ * y j = M * ((j : ℝ) + 1) / 2 := by
        simp only [hθ, hy]
        field_simp
      have e2 : ((j : ℝ) + 2) * τ ^ 2 * θ ^ 2 = ((j : ℝ) + 2) / 4 := by
        rw [hθ]
        field_simp
        ring
      have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have := mul_le_mul_of_nonneg_right M4 (show (0 : ℝ) ≤ j + 1 by linarith)
      rw [neg_mul, e1]
      linarith
    have v : 2 * Real.exp (-θ * y j + (n j : ℝ) * θ ^ 2) ≤ 2 * q * q ^ j := by
      have : Real.exp (-θ * y j + (n j : ℝ) * θ ^ 2) ≤ q ^ (j + 1) := by
        rw [hq, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 (ex.trans_eq ?_)
        push_cast
        ring
      rw [pow_succ] at this
      linarith
    have b := ENNReal.ofReal_le_ofReal v
    have r := (walk_right ν 0 (n j) (y := y j) θ0 θ1).trans b
    have l := (walk_left ν 0 (n j) (y := y j) θ0 θ1).trans b
    have e : 4 * q * q ^ j = 2 * q * q ^ j + 2 * q * q ^ j := by ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le _ _).trans (add_le_add r l)
  have sm : Summable fun j : ℕ => 4 * q * q ^ j :=
    (summable_geometric_of_lt_one q0.le (by linarith)).mul_left _
  have total : (productLaw ν) (offLine ν M τ) ≤ ENNReal.ofReal ε := by
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans
      ((ENNReal.tsum_le_tsum one).trans ?_))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) sm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one q0.le (by linarith)]
    have a : (1 - q)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (show 1 / 2 ≤ 1 - q by linarith)
      norm_num at this ⊢
      exact this
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ 4 * q by positivity)
    linarith
  exact ENNReal.toReal_le_of_le_ofReal hε.le total

set_option maxHeartbeats 1600000 in
/-- The height has a small modulus of continuity. -/
theorem rough_small {ε e L : ℝ} (hε : 0 < ε) (he : 0 < e) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ τ : ℝ in atTop, ∀ (ν : Measure Bool) [IsProbabilityMeasure ν],
      (productLaw ν).real (rough ν e L δ τ) ≤ ε := by
  have lim : Tendsto (fun u : ℝ => u * Real.exp (-(e ^ 2 / 64 * u))) atTop (nhds 0) := by
    have c : 0 < e ^ 2 / 64 := by positivity
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop c)
    have h2 := h1.const_mul (e ^ 2 / 64)⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun u => ?_
    simp only [Function.comp, id_eq, pow_one]
    have := c.ne'
    field_simp
  have pos : 0 < ε / (4 * L + 10) := by positivity
  obtain ⟨u, hu, u1⟩ := ((lim.eventually_le_const pos).and (eventually_ge_atTop (1 : ℝ))).exists
  have u0 : 0 < u := by linarith
  set δ : ℝ := 1 / u with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := by
    rw [hδ, div_le_one u0]
    exact u1
  refine ⟨δ, δ0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop u,
    eventually_ge_atTop (e * u)] with τ τ1 τu τe
  intro ν _
  have τ0 : 0 < τ := by linarith
  have big : 1 ≤ δ * τ ^ 2 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, le_div_iff₀ u0]
    have := mul_le_mul_of_nonneg_left τ1 τ0.le
    linarith
  set n : ℕ := ⌈δ * τ ^ 2⌉₊ with hn
  have n1 : δ * τ ^ 2 ≤ n := Nat.le_ceil _
  have n2 : (n : ℝ) ≤ 2 * (δ * τ ^ 2) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ δ * τ ^ 2 by positivity)).le
    rw [← hn] at this
    linarith
  have n0 : 0 < n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le (by linarith) n1
    exact_mod_cast this
  set N : ℕ := ⌈L / δ⌉₊ + 1 with hN
  set E : ℤ → Set Config := fun i =>
    {ζ | ∃ k ≤ 2 * n, e * τ / 2 ≤ |dev ν ζ (i * n) k|} with hE
  have sub : rough ν e L δ τ ⊆ ⋃ i ∈ Finset.Icc (-(N : ℤ)) N, E i := by
    have main : ∀ (ζ : Config) (x y : ℤ), x ≤ y → |(x : ℝ)| ≤ L * τ ^ 2 →
        |(x : ℝ) - y| ≤ δ * τ ^ 2 →
        e * τ < |(h0 ζ y : ℝ) - h0 ζ x - ((y : ℝ) - x) * meanStep ν| →
        ζ ∈ ⋃ i ∈ Finset.Icc (-(N : ℤ)) N, E i := by
      intro ζ x y xy hx hxy big'
      set i : ℤ := x / (n : ℤ) with hi
      have nz : (0 : ℤ) < n := by exact_mod_cast n0
      have r0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg _ nz.ne'
      have r1 : x % (n : ℤ) < n := Int.emod_lt_of_pos _ nz
      have dm : (n : ℤ) * i + x % (n : ℤ) = x := Int.mul_ediv_add_emod x n
      have len : y - x ≤ n := by
        have : ((y - x : ℤ) : ℝ) ≤ (n : ℝ) := by
          push_cast
          have := (abs_le.1 hxy).1
          linarith
        exact_mod_cast this
      set k₁ : ℕ := (x - i * n).toNat with hk1
      set k₂ : ℕ := (y - i * n).toNat with hk2
      have c1 : i * (n : ℤ) + k₁ = x := by
        rw [mul_comm] at dm ⊢
        omega
      have c2 : i * (n : ℤ) + k₂ = y := by
        rw [mul_comm] at dm
        omega
      have k1n : k₁ ≤ 2 * n := by
        rw [mul_comm] at dm
        omega
      have k2n : k₂ ≤ 2 * n := by
        rw [mul_comm] at dm
        omega
      have iN : i ∈ Finset.Icc (-(N : ℤ)) N := by
        have ir : |(i : ℝ)| ≤ N := by
          have nr : (0 : ℝ) < n := by exact_mod_cast n0
          have a : (i : ℝ) * n ≤ x := by
            have : i * (n : ℤ) ≤ x := by omega
            exact_mod_cast this
          have b : (x : ℝ) < ((i : ℝ) + 1) * n := by
            have : x < (i + 1) * (n : ℤ) := by
              have e' : (i + 1) * (n : ℤ) = (n : ℤ) * i + n := by ring
              omega
            exact_mod_cast this
          have q : L * τ ^ 2 ≤ L / δ * n := by
            have := mul_le_mul_of_nonneg_left n1 (show 0 ≤ L / δ by positivity)
            refine le_trans (le_of_eq ?_) this
            field_simp
          have c : L / δ ≤ (⌈L / δ⌉₊ : ℝ) := Nat.le_ceil _
          have d := mul_le_mul_of_nonneg_right c nr.le
          have x1 := abs_le.1 hx
          have en : (N : ℝ) = ⌈L / δ⌉₊ + 1 := by
            rw [hN]
            push_cast
            ring
          rw [abs_le, en]
          constructor
          · refine le_of_mul_le_mul_right ?_ nr
            have : -((⌈L / δ⌉₊ : ℝ) + 1) * n = -(⌈L / δ⌉₊ * n) - n := by ring
            have : ((i : ℝ) + 1) * n = i * n + n := by ring
            linarith
          · refine le_of_mul_le_mul_right ?_ nr
            have : ((⌈L / δ⌉₊ : ℝ) + 1) * n = ⌈L / δ⌉₊ * n + n := by ring
            linarith
        have := abs_le.1 ir
        rw [Finset.mem_Icc]
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      have d1 := h0_right ν ζ (i * n) k₁
      have d2 := h0_right ν ζ (i * n) k₂
      rw [c1] at d1
      rw [c2] at d2
      have yx : ((y : ℝ) - x) = k₂ - k₁ := by
        have : y - x = (k₂ : ℤ) - k₁ := by omega
        exact_mod_cast this
      have eq : (h0 ζ y : ℝ) - h0 ζ x - ((y : ℝ) - x) * meanStep ν
          = dev ν ζ (i * n) k₂ - dev ν ζ (i * n) k₁ := by
        rw [yx, sub_mul]
        linarith
      rw [eq] at big'
      refine Set.mem_iUnion₂.2 ⟨i, iN, ?_⟩
      by_contra con
      simp only [hE, Set.mem_ofPred_eq, not_exists, not_and, not_le] at con
      have a := con k₁ k1n
      have b := con k₂ k2n
      have := abs_sub (dev ν ζ (i * n) k₂) (dev ν ζ (i * n) k₁)
      linarith
    rintro ζ ⟨x, y, hx, hy, hxy, h⟩
    rcases le_total x y with s | s
    · exact main ζ x y s hx hxy h
    · refine main ζ y x s hy (by rwa [abs_sub_comm]) ?_
      rw [← abs_neg]
      refine lt_of_lt_of_le h (le_of_eq (congrArg _ ?_))
      ring
  set θ : ℝ := e / (16 * δ * τ) with hθ
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ ≤ 1 / 2 := by
    have : θ = e * u / (16 * τ) := by
      rw [hθ, hδ]
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set v : ℝ := Real.exp (-(e ^ 2 / 64 * u)) with hv
  have one : ∀ i, (productLaw ν) (E i) ≤ ENNReal.ofReal (2 * v) := by
    intro i
    refine (walk_right ν (i * n) (2 * n) (y := e * τ / 2) θ0 θ1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by norm_num)))
    have n3 : ((2 * n : ℕ) : ℝ) ≤ 4 * (δ * τ ^ 2) := by
      push_cast
      linarith
    have a := mul_le_mul_of_nonneg_right n3 (sq_nonneg θ)
    have e1 : θ * (e * τ / 2) = e ^ 2 / 32 * u := by
      rw [hθ, hδ]
      field_simp
      ring
    have e2 : 4 * (δ * τ ^ 2) * θ ^ 2 = e ^ 2 / 64 * u := by
      rw [hθ, hδ]
      field_simp
      ring
    rw [neg_mul, e1]
    linarith
  have card : ((Finset.Icc (-(N : ℤ)) N).card : ℝ) ≤ (2 * L + 5) * u := by
    have c : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    have Nr : (N : ℝ) ≤ L * u + 2 := by
      have e' : L / δ = L * u := by
        rw [hδ]
        field_simp
      have := (Nat.ceil_lt_add_one (show 0 ≤ L / δ by positivity)).le
      rw [hN]
      push_cast
      linarith
    rw [c]
    push_cast
    nlinarith
  have total : (productLaw ν) (rough ν e L δ τ) ≤ ENNReal.ofReal ε := by
    refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
      ((sum_le_sum fun i _ => one i).trans ?_))
    rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have v0 : 0 ≤ v := (Real.exp_pos _).le
    have a := mul_le_mul_of_nonneg_right card (show 0 ≤ 2 * v by positivity)
    have b := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4 * L + 10 by positivity)
    have c : (4 * L + 10) * (ε / (4 * L + 10)) = ε := by
      have : 4 * L + 10 ≠ 0 := by positivity
      field_simp
    rw [← hv] at b
    linarith
  exact ENNReal.toReal_le_of_le_ofReal hε.le total

/-- The configuration at time `τ ^ 3`. -/
noncomputable def final (τ : ℝ) (p : Config × Marks ℤ) : Config :=
  (full jumpOne (τ ^ 3) p.2 p.1).1

theorem measurable_final (τ : ℝ) : Measurable (final τ) :=
  measurable_fst.comp (measurable_full (p := jumpOne) (τ ^ 3))

/-- A good run from independent sites. -/
def good (C M e L δ τ : ℝ) : Set (Config × Marks ℤ) :=
  {p | |(current (τ ^ 3) p.1 p.2 : ℝ) - (1 - meanStep ν ^ 2) / 4 * τ ^ 3| ≤ C * τ ∧
    p.1 ∉ offLine ν M τ ∧ final τ p ∉ offLine ν M τ ∧ final τ p ∉ rough ν e L δ τ}

theorem measurableSet_good (C M e L δ τ : ℝ) : MeasurableSet (good ν C M e L δ τ) := by
  have a : Measurable fun p : Config × Marks ℤ => (current (τ ^ 3) p.1 p.2 : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_current _)
  refine (measurableSet_le (a.sub_const _).abs measurable_const).inter ?_
  refine ((measurableSet_offLine ν M τ).preimage measurable_fst).compl.inter ?_
  exact ((measurableSet_offLine ν M τ).preimage (measurable_final τ)).compl.inter
    ((measurableSet_rough ν e L δ τ).preimage (measurable_final τ)).compl

theorem jointLaw_final (τ : ℝ) (hτ : 0 ≤ τ) {B : Set Config} (hB : MeasurableSet B) :
    (jointLaw ν).real (final τ ⁻¹' B) = (productLaw ν).real B := by
  have h := map_state_product ν (t := τ ^ 3) (by positivity)
  have e : (jointLaw ν) (final τ ⁻¹' B) = (productLaw ν) B := by
    conv_rhs => rw [← h]
    rw [Measure.map_apply _ hB]
    · rfl
    · exact measurable_final τ
  unfold Measure.real
  rw [e]

theorem jointLaw_fst {B : Set Config} (hB : MeasurableSet B) :
    (jointLaw ν).real (Prod.fst ⁻¹' B) = (productLaw ν).real B := by
  have := isProbabilityMeasure_clockLaw ℤ
  have e : (Prod.fst ⁻¹' B : Set (Config × Marks ℤ)) = B ×ˢ Set.univ := by
    ext p
    simp
  unfold jointLaw Measure.real
  rw [e, Measure.prod_prod, measure_univ, mul_one]

/-- **A stationary run is good with high probability.** The constants do not depend on the
density. -/
theorem good_stationary :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ e L : ℝ, 0 < e → 0 < L →
      ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, ∀ᶠ τ : ℝ in atTop,
        ∀ (ν : Measure Bool) [IsProbabilityMeasure ν], meanStep ν = β / τ →
          (jointLaw ν).real (good ν (C₀ * (|β| + 1) / ε) M e L δ τ)ᶜ ≤ 4 * ε := by
  obtain ⟨C₀, C00, tight⟩ := current_tight
  refine ⟨C₀, C00, fun ε hε => ?_⟩
  obtain ⟨M, M0, line⟩ := offLine_small hε
  refine ⟨M, M0, fun e L he hL => ?_⟩
  obtain ⟨δ, δ0, mod⟩ := rough_small (L := L) hε he hL
  refine ⟨δ, δ0, fun β => ?_⟩
  filter_upwards [tight |β| ε (abs_nonneg β) hε, mod, eventually_ge_atTop (1 : ℝ)]
    with τ cur md τ1
  intro ν _ hm
  have τ0 : 0 < τ := by linarith
  have a := cur ν (by rw [hm, abs_div, abs_of_pos τ0])
  have mean : density ν * (1 - density ν) * τ ^ 3 = (1 - meanStep ν ^ 2) / 4 * τ ^ 3 := by
    unfold meanStep
    ring
  rw [mean] at a
  set C : ℝ := C₀ * (|β| + 1) / ε with hC
  set A : Set (Config × Marks ℤ) := {p | C * τ
    ≤ |(current (τ ^ 3) p.1 p.2 : ℝ) - (1 - meanStep ν ^ 2) / 4 * τ ^ 3|} with hA
  have sub : (good ν C M e L δ τ)ᶜ ⊆ A ∪ (Prod.fst ⁻¹' offLine ν M τ
      ∪ (final τ ⁻¹' offLine ν M τ ∪ final τ ⁻¹' rough ν e L δ τ)) := by
    intro p hp
    by_contra con
    simp only [Set.mem_union, Set.mem_preimage, not_or] at con
    obtain ⟨c1, c2, c3, c4⟩ := con
    refine hp ⟨?_, c2, c3, c4⟩
    exact (not_le.1 c1).le
  have u : ∀ s t : Set (Config × Marks ℤ),
      (jointLaw ν).real (s ∪ t) ≤ (jointLaw ν).real s + (jointLaw ν).real t :=
    fun s t => measureReal_union_le s t
  have b := (jointLaw_fst ν (measurableSet_offLine ν M τ)).trans_le (line τ τ1 ν)
  have c := (jointLaw_final ν τ τ0.le (measurableSet_offLine ν M τ)).trans_le (line τ τ1 ν)
  have d := (jointLaw_final ν τ τ0.le (measurableSet_rough ν e L δ τ)).trans_le (md ν)
  refine (measureReal_mono sub).trans ((u _ _).trans ?_)
  have := u (Prod.fst ⁻¹' offLine ν M τ)
    (final τ ⁻¹' offLine ν M τ ∪ final τ ⁻¹' rough ν e L δ τ)
  have := u (final τ ⁻¹' offLine ν M τ) (final τ ⁻¹' rough ν e L δ τ)
  linarith

end FiniteRangeExclusion.Tasep
