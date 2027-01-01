/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Walk
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Existence of Brownian motion

Mathlib has the predicate `IsBrownianReal` but no example. We take the projective limit of the
Gaussian family and prove that it has a continuous modification, through the maximal inequality on
dyadic grids. Then the two-sided motion, its fluctuation bound and its grid increments give the
limit in Donsker's theorem (`exists_brownian_limit`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped NNReal ENNReal

namespace FiniteRangeExclusion.Donsker

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- The fourth moment of the standard Gaussian. -/
noncomputable def gaussFour : ℝ := ∫ x, x ^ 4 ∂(gaussianReal 0 1)

theorem gaussFour_nonneg : 0 ≤ gaussFour := integral_nonneg fun x => by positivity

theorem integral_pow_four_gaussian (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = (v : ℝ) ^ 2 * gaussFour := by
  have e : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  have : ∀ x : ℝ, (√(v : ℝ) * x) ^ 4 = (v : ℝ) ^ 2 * x ^ 4 := by
    intro x
    rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (√(v : ℝ)), Real.sq_sqrt (NNReal.coe_nonneg v)]
  simp only [this]
  rw [integral_const_mul]
  rfl

/-- The point `u + k L / 2^M`. -/
noncomputable def gridPoint (u L : ℝ≥0) (M k : ℕ) : ℝ≥0 := u + k * (L / 2 ^ M)

theorem gridPoint_zero (u L : ℝ≥0) (M : ℕ) : gridPoint u L M 0 = u := by simp [gridPoint]

theorem monotone_gridPoint (u L : ℝ≥0) (M : ℕ) : Monotone (gridPoint u L M) := fun a b h => by
  unfold gridPoint
  gcongr

theorem gridPoint_succ_level (u L : ℝ≥0) (M k : ℕ) :
    gridPoint u L (M + 1) (2 * k) = gridPoint u L M k := by
  unfold gridPoint
  rw [pow_succ]
  congr 1
  push_cast
  field_simp

/-- Some grid point of level `M` in `[u, u+L]` is more than `b` away from the value at `u`. -/
def gridBad (X : ℝ≥0 → Ω → ℝ) (u L : ℝ≥0) (b : ℝ) (M : ℕ) : Set Ω :=
  {ω | ∃ k ≤ 2 ^ M, b < |X (gridPoint u L M k) ω - X u ω|}

theorem monotone_gridBad (u L : ℝ≥0) (b : ℝ) : Monotone (gridBad X u L b) := by
  refine monotone_nat_of_le_succ fun M ω ⟨k, hk, h⟩ => ⟨2 * k, ?_, ?_⟩
  · rw [pow_succ]
    omega
  · rwa [gridPoint_succ_level]

theorem measureReal_gridBad_le [IsProbabilityMeasure P] (hX : IsPreBrownianReal X P)
    (mX : ∀ t, Measurable (X t)) (u L : ℝ≥0) {b : ℝ} (hb : 0 < b) (M : ℕ) :
    P.real (gridBad X u L b M) ≤ (gaussFour + 3) * (L : ℝ) ^ 2 / b ^ 4 := by
  set p := gridPoint u L M with hp
  set h : ℝ≥0 := L / 2 ^ M with hh
  set Y : ℕ → Ω → ℝ := fun i ω => X (p (i + 1)) ω - X (p i) ω with hY
  have mY : ∀ i, Measurable (Y i) := fun i => (mX _).sub (mX _)
  have law : ∀ i, HasLaw (Y i) (gaussianReal 0 h) P := by
    intro i
    have := hX.hasLaw_sub (p (i + 1)) (p i)
    have e : nnDist (p (i + 1)).val (p i).val = h := by
      have hstep : p (i + 1) = p i + h := by
        simp only [hp, gridPoint, hh]
        push_cast
        ring
      rw [hstep]
      refine NNReal.eq ?_
      rw [coe_nnDist, Real.dist_eq]
      change |((p i + h : ℝ≥0) : ℝ) - (p i : ℝ)| = h
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg h)]
    rw [e] at this
    exact this
  have hind : iIndepFun Y P := by
    rw [iIndepFun_iff_finset]
    intro s
    obtain ⟨n, hn⟩ := s.exists_nat_subset_range
    have base := hX.hasIndepIncrements n (fun i : Fin (n + 1) => p i)
      fun i j hij => monotone_gridPoint u L M hij
    have hg : Function.Injective fun i : s =>
        (⟨i.1, Finset.mem_range.1 (hn i.2)⟩ : Fin n) :=
      fun i j hij => Subtype.ext (congrArg Fin.val hij :)
    exact (base.precomp hg :)
  have m4 : ∀ i, MemLp (Y i) 4 P := by
    intro i
    have h1 : MemLp id 4 (P.map (Y i)) := by
      rw [(law i).map_eq]
      exact memLp_id_gaussianReal' 4 (by simp)
    exact h1.comp_of_map (mY i).aemeasurable
  have mom : ∀ (i : ℕ) (k : ℕ), ∫ ω, Y i ω ^ k ∂P = ∫ x, x ^ k ∂(gaussianReal 0 h) := by
    intro i k
    rw [← (law i).map_eq, integral_map (mY i).aemeasurable (by fun_prop)]
  have m1 : ∀ i, ∫ ω, Y i ω ∂P = 0 := by
    intro i
    rw [(law i).integral_eq, integral_id_gaussianReal]
  have m2 : ∀ i, ∫ ω, Y i ω ^ 2 ∂P ≤ h := by
    intro i
    have h2 : ∫ ω, Y i ω ^ 2 ∂P = Var[Y i; P] :=
      (variance_of_integral_eq_zero (mY i).aemeasurable (m1 i)).symm
    rw [h2, (law i).variance_eq, variance_id_gaussianReal]
  have m4' : ∀ i, ∫ ω, Y i ω ^ 4 ∂P ≤ (h : ℝ) ^ 2 * gaussFour := by
    intro i
    rw [mom, integral_pow_four_gaussian]
  have hsum : ∀ ω (k : ℕ), ∑ i ∈ Finset.range k, Y i ω = X (p k) ω - X u ω := by
    intro ω k
    have := Finset.sum_range_sub (fun i => X (p i) ω) k
    simp only [hp, gridPoint_zero] at this
    exact this
  have hmax := maximal_fourth (P := P) (X := Y) mY hind m4 m1 (2 ^ M) hb.le
  have hmom := (moment_sum_le (P := P) (X := Y) mY hind m4 m1 m2 m4' (2 ^ M)).2
  have e : gridBad X u L b M = {ω | ∃ k ≤ 2 ^ M, b < |∑ i ∈ Finset.range k, Y i ω|} := by
    ext ω
    simp only [gridBad, mem_setOf_eq, hsum, hp]
  have hhL : (h : ℝ) * (2 ^ M : ℕ) = L := by
    rw [hh]
    push_cast
    field_simp
  have key := hmax.trans hmom
  rw [← e] at key
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < b ^ 4), mul_comm]
  refine key.trans_eq ?_
  rw [← hhL]
  ring

theorem measureReal_iUnion_gridBad_le [IsProbabilityMeasure P] (hX : IsPreBrownianReal X P)
    (mX : ∀ t, Measurable (X t)) (u L : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    P.real (⋃ M, gridBad X u L b M) ≤ (gaussFour + 3) * (L : ℝ) ^ 2 / b ^ 4 := by
  have hc : 0 ≤ (gaussFour + 3) * (L : ℝ) ^ 2 / b ^ 4 :=
    div_nonneg (mul_nonneg (by linarith [gaussFour_nonneg]) (sq_nonneg _)) (by positivity)
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  rw [(monotone_gridBad u L b).measure_iUnion]
  refine iSup_le fun M => ?_
  rw [← ofReal_measureReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (measureReal_gridBad_le hX mX u L hb M)

/-- The dyadic point of level `m` below `t`. -/
noncomputable def dyad (m : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ m⌋₊ : ℝ≥0) / 2 ^ m

theorem dyad_le (m : ℕ) (t : ℝ≥0) : dyad m t ≤ t := by
  unfold dyad
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

theorem lt_dyad_add (m : ℕ) (t : ℝ≥0) : t < dyad m t + 1 / 2 ^ m := by
  unfold dyad
  rw [← add_div, lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

/-- The dyadic points of level `M ≥ m` of a block of level `m` are grid points of the block. -/
theorem exists_gridPoint_eq_dyad {m M : ℕ} (h : m ≤ M) (t : ℝ≥0) :
    ∃ k ≤ 2 ^ (M - m), gridPoint (dyad m t) (1 / 2 ^ m) (M - m) k = dyad M t := by
  set j := ⌊t * 2 ^ m⌋₊ with hj
  set i := ⌊t * 2 ^ M⌋₊ with hi
  have e : (2 : ℝ≥0) ^ M = 2 ^ m * 2 ^ (M - m) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have h1 : j * 2 ^ (M - m) ≤ i := by
    refine Nat.le_floor ?_
    push_cast
    rw [e, ← mul_assoc]
    exact mul_le_mul_left (Nat.floor_le (by positivity)) _
  have h2 : i < (j + 1) * 2 ^ (M - m) := by
    rw [hi, Nat.floor_lt (by positivity)]
    push_cast
    rw [e, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by positivity)
  rw [add_mul, one_mul] at h2
  refine ⟨i - j * 2 ^ (M - m), by omega, ?_⟩
  have hadd : j * 2 ^ (M - m) + (i - j * 2 ^ (M - m)) = i := by omega
  have hcast : (j : ℝ≥0) * 2 ^ (M - m) + ((i - j * 2 ^ (M - m) : ℕ) : ℝ≥0) = i := by
    exact_mod_cast hadd
  unfold gridPoint dyad
  rw [← hj, ← hi, ← hcast, e]
  field_simp

/-- The block bound at level `m` for the blocks in `[0, K]`. -/
def BlockGood (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (K m : ℕ) : Prop :=
  ∀ j < K * 2 ^ m, ω ∉ ⋃ M, gridBad X ((j : ℝ≥0) / 2 ^ m) (1 / 2 ^ m) ((7 / 8) ^ m) M

theorem ae_eventually_blockGood [IsProbabilityMeasure P] (hX : IsPreBrownianReal X P)
    (mX : ∀ t, Measurable (X t)) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, ∀ᶠ m in atTop, BlockGood X ω K m := by
  rw [ae_all_iff]
  intro K
  set A : ℕ → Set Ω := fun m => ⋃ j ∈ Finset.range (K * 2 ^ m),
    ⋃ M, gridBad X ((j : ℝ≥0) / 2 ^ m) (1 / 2 ^ m) ((7 / 8) ^ m) M with hA
  set C := (gaussFour + 3) * K with hC
  have C0 : 0 ≤ C := mul_nonneg (by linarith [gaussFour_nonneg]) K.cast_nonneg
  set r : ℝ := 2048 / 2401 with hr
  have bound : ∀ m, P.real (A m) ≤ C * r ^ m := by
    intro m
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun (j : ℕ) _ => measureReal_iUnion_gridBad_le hX mX
      ((j : ℝ≥0) / 2 ^ m) (1 / 2 ^ m) (b := (7 / 8) ^ m) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e1 : (((1 : ℝ≥0) / 2 ^ m : ℝ≥0) : ℝ) = 1 / 2 ^ m := by push_cast; rfl
    have e2 : ((7 / 8 : ℝ) ^ m) ^ 4 = (2401 / 4096) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have e3 : r ^ m * (2401 / 4096) ^ m * 2 ^ m = 1 := by
      rw [← mul_pow, ← mul_pow, hr]
      norm_num
    have e4 : r ^ m = 1 / ((2401 / 4096) ^ m * 2 ^ m) := by
      rw [eq_div_iff (by positivity), ← mul_assoc]
      exact e3
    rw [e1, e2, hC, e4]
    push_cast
    field_simp
  have hs : Summable fun m => C * r ^ m :=
    (summable_geometric_of_lt_one (by rw [hr]; norm_num) (by rw [hr]; norm_num)).mul_left C
  have hsum : ∑' m, P (A m) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' m, C * r ^ m)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg C0 (by positivity)) hs]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [← ofReal_measureReal (measure_ne_top P (A m))]
    exact ENNReal.ofReal_le_ofReal (bound m)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with m hm j hj h
  exact hm (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, h⟩)

theorem abs_sub_dyad_le {ω : Ω} {K m M : ℕ} (hg : BlockGood X ω K m) (h : m ≤ M) {t : ℝ≥0}
    (ht : t < K) : |X (dyad M t) ω - X (dyad m t) ω| ≤ (7 / 8) ^ m := by
  have hj : ⌊t * 2 ^ m⌋₊ < K * 2 ^ m := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    exact mul_lt_mul_of_pos_right ht (by positivity)
  obtain ⟨k, hk, e⟩ := exists_gridPoint_eq_dyad h t
  by_contra hcon
  refine hg _ hj (mem_iUnion.2 ⟨M - m, k, hk, ?_⟩)
  have e' : ((⌊t * 2 ^ m⌋₊ : ℕ) : ℝ≥0) / 2 ^ m = dyad m t := rfl
  rw [e', e]
  exact not_le.1 hcon

/-- Values at dyadic points of a fine level for nearby times are close. -/
theorem abs_dyad_sub_dyad_le {ω : Ω} {K m M : ℕ} (hg : BlockGood X ω K m) (h : m ≤ M)
    {s t : ℝ≥0} (hs : s < K) (ht : t < K) (hst : s ≤ t) (hts : t ≤ s + 1 / 2 ^ m) :
    |X (dyad M s) ω - X (dyad M t) ω| ≤ 3 * (7 / 8) ^ m := by
  set j := ⌊s * 2 ^ m⌋₊ with hj
  set i := ⌊t * 2 ^ m⌋₊ with hi
  have hji : j ≤ i := Nat.floor_le_floor (mul_le_mul_left hst _)
  have hij : i ≤ j + 1 := by
    rw [hi, hj, ← Nat.floor_add_one (by positivity)]
    refine Nat.floor_le_floor ?_
    have := mul_le_mul_left hts ((2 : ℝ≥0) ^ m)
    rwa [add_mul, one_div_mul_cancel (by positivity)] at this
  have hmid : |X (dyad m s) ω - X (dyad m t) ω| ≤ (7 / 8) ^ m := by
    rcases (show i = j ∨ i = j + 1 by omega) with h1 | h1
    · have : dyad m s = dyad m t := by
        unfold dyad
        rw [← hj, ← hi, h1]
      rw [this, sub_self, abs_zero]
      positivity
    · have hjK : j < K * 2 ^ m := by
        rw [hj, Nat.floor_lt (by positivity)]
        push_cast
        exact mul_lt_mul_of_pos_right hs (by positivity)
      have e : dyad m t = gridPoint (dyad m s) (1 / 2 ^ m) 0 1 := by
        unfold dyad gridPoint
        rw [← hj, ← hi, h1]
        push_cast
        ring
      by_contra hcon
      refine hg j hjK (mem_iUnion.2 ⟨0, 1, by norm_num, ?_⟩)
      have e' : ((j : ℕ) : ℝ≥0) / 2 ^ m = dyad m s := rfl
      rw [e', ← e, abs_sub_comm]
      exact not_le.1 hcon
  have h1 := abs_sub_dyad_le hg h hs
  have h2 := abs_sub_dyad_le hg h ht
  have t1 := abs_sub_le (X (dyad M s) ω) (X (dyad m s) ω) (X (dyad M t) ω)
  have t2 := abs_sub_le (X (dyad m s) ω) (X (dyad m t) ω) (X (dyad M t) ω)
  rw [abs_sub_comm (X (dyad m t) ω)] at t2
  linarith

/-- A standard Brownian motion with all paths continuous and starting at `0`. -/
structure StandardBM (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  pre : IsPreBrownianReal B P
  continuous : ∀ ω, Continuous fun t => B t ω
  zero : ∀ ω, B 0 ω = 0
  measurable : ∀ t, Measurable (B t)

/-- A measurable pre-Brownian motion has a modification that is a standard Brownian motion. -/
theorem exists_modification [IsProbabilityMeasure P] (hX : IsPreBrownianReal X P)
    (mX : ∀ t, Measurable (X t)) : ∃ B : ℝ≥0 → Ω → ℝ, StandardBM P B := by
  have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := hX.eval_zero_ae_eq_zero
  have hae : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ ∀ K : ℕ, ∀ᶠ m in atTop, BlockGood X ω K m :=
    h0.and (ae_eventually_blockGood hX mX)
  set bad := toMeasurable P {ω | ¬ (X 0 ω = 0 ∧ ∀ K : ℕ, ∀ᶠ m in atTop, BlockGood X ω K m)}
    with hbad
  have bad0 : P bad = 0 := by
    rw [hbad, measure_toMeasurable]
    exact ae_iff.1 hae
  have mbad : MeasurableSet bad := measurableSet_toMeasurable _ _
  have good : ∀ ω ∉ bad, X 0 ω = 0 ∧ ∀ K : ℕ, ∀ᶠ m in atTop, BlockGood X ω K m := by
    intro ω hω
    by_contra hcon
    exact hω (subset_toMeasurable _ _ hcon)
  set Z : ℕ → ℝ≥0 → Ω → ℝ := fun M t => badᶜ.indicator (X (dyad M t)) with hZ
  set B : ℝ≥0 → Ω → ℝ := fun t ω => limUnder atTop fun M => Z M t ω with hB
  have zbad : ∀ ω ∈ bad, ∀ t, (fun M => Z M t ω) = fun _ => 0 := by
    intro ω hω t
    funext M
    exact indicator_of_notMem (by simpa using hω) _
  have zgood : ∀ ω ∉ bad, ∀ t M, Z M t ω = X (dyad M t) ω := fun ω hω t M =>
    indicator_of_mem (by simpa using hω) _
  have geo : Tendsto (fun m : ℕ => (3 : ℝ) * (7 / 8) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 3
  have conv : ∀ ω t, Tendsto (fun M => Z M t ω) atTop (𝓝 (B t ω)) := by
    intro ω t
    refine tendsto_nhds_limUnder ?_
    by_cases hω : ω ∈ bad
    · exact ⟨0, by rw [zbad ω hω]; exact tendsto_const_nhds⟩
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨K, hK⟩ := exists_nat_gt t
    obtain ⟨m, hm1, hm2⟩ := (((good ω hω).2 K).and
      (geo.eventually_lt_const hε)).exists
    refine ⟨m, fun M hM => ?_⟩
    rw [Real.dist_eq, zgood ω hω, zgood ω hω]
    have := abs_sub_dyad_le hm1 hM hK
    have p : (0 : ℝ) ≤ (7 / 8) ^ m := by positivity
    linarith
  have cont : ∀ ω, Continuous fun t => B t ω := by
    intro ω
    by_cases hω : ω ∈ bad
    · have : (fun t => B t ω) = fun _ => 0 := by
        funext t
        exact tendsto_nhds_unique (conv ω t) (by rw [zbad ω hω]; exact tendsto_const_nhds)
      rw [this]
      exact continuous_const
    rw [Metric.continuous_iff]
    intro t ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (t + 1)
    obtain ⟨m, hm1, hm2⟩ := (((good ω hω).2 K).and
      (geo.eventually_lt_const hε)).exists
    refine ⟨(1 / 2) ^ m, by positivity, fun s hs => ?_⟩
    have hd : |(s : ℝ) - t| < (1 / 2) ^ m := by
      rw [← Real.dist_eq]
      exact hs
    have hp1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hd' := abs_lt.1 hd
    have hsK : s < (K : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe] at hK ⊢
      push_cast at hK ⊢
      linarith
    have htK : t < (K : ℝ≥0) := lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hK
    have e : ((1 / 2 ^ m : ℝ≥0) : ℝ) = (1 / 2) ^ m := by
      push_cast
      rw [div_pow, one_pow]
    have lim : ∀ᶠ M in atTop, |X (dyad M s) ω - X (dyad M t) ω| ≤ 3 * (7 / 8) ^ m := by
      filter_upwards [eventually_ge_atTop m] with M hM
      rcases le_total s t with h | h
      · refine abs_dyad_sub_dyad_le hm1 hM hsK htK h ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_add, e]
        linarith
      · rw [abs_sub_comm]
        refine abs_dyad_sub_dyad_le hm1 hM htK hsK h ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_add, e]
        linarith
    have : |B s ω - B t ω| ≤ 3 * (7 / 8) ^ m := by
      refine le_of_tendsto ((conv ω s).sub (conv ω t)).abs ?_
      filter_upwards [lim] with M hM
      rwa [zgood ω hω, zgood ω hω]
    rw [Real.dist_eq]
    exact lt_of_le_of_lt this hm2
  have mB : ∀ t, Measurable (B t) := by
    intro t
    refine measurable_of_tendsto_metrizable (f := fun M => Z M t)
      (fun M => (mX _).indicator mbad.compl) (tendsto_pi_nhds.2 fun ω => conv ω t)
  have dy0 : ∀ M, dyad M 0 = 0 := fun M => le_antisymm (dyad_le M 0) zero_le
  have zero : ∀ ω, B 0 ω = 0 := by
    intro ω
    refine tendsto_nhds_unique (conv ω 0) ?_
    by_cases hω : ω ∈ bad
    · rw [zbad ω hω]
      exact tendsto_const_nhds
    refine tendsto_const_nhds.congr fun M => ?_
    rw [zgood ω hω, dy0, (good ω hω).1]
  have mod : ∀ t, X t =ᵐ[P] B t := by
    intro t
    have hm : TendstoInMeasure P (fun M => X (dyad M t)) atTop (X t) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
      have bound : ∀ M, eLpNorm (X (dyad M t) - X t) 2 P ≤
          ENNReal.ofReal ((√(1 / 2)) ^ M) := by
        intro M
        have law := hX.hasLaw_sub (dyad M t) t
        have e : eLpNorm (X (dyad M t) - X t) 2 P =
            eLpNorm id 2 (P.map (X (dyad M t) - X t)) :=
          (eLpNorm_map_measure aestronglyMeasurable_id
            ((mX _).sub (mX _)).aemeasurable).symm
        have v : (nnDist (dyad M t).val t.val : ℝ) ≤ (1 / 2) ^ M := by
          rw [coe_nnDist, Real.dist_eq]
          have h1 : ((dyad M t : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast dyad_le M t
          have h2 : (t : ℝ) < dyad M t + 1 / 2 ^ M := by exact_mod_cast lt_dyad_add M t
          change |((dyad M t : ℝ≥0) : ℝ) - t| ≤ _
          rw [abs_sub_comm, abs_of_nonneg (by linarith), div_pow, one_pow]
          linarith
        rw [e, law.map_eq]
        have m2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (nnDist (dyad M t).val t.val)) :=
          memLp_id_gaussianReal' 2 (by simp)
        rw [m2.eLpNorm_eq_integral_rpow_norm two_ne_zero (by simp)]
        refine ENNReal.ofReal_le_ofReal ?_
        have i2 : ∫ x, ‖(id x : ℝ)‖ ^ (2 : ℝ≥0∞).toReal
            ∂(gaussianReal 0 (nnDist (dyad M t).val t.val)) =
            (nnDist (dyad M t).val t.val : ℝ) := by
          have := variance_id_gaussianReal (μ := 0) (v := nnDist (dyad M t).val t.val)
          rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at this
          simpa using this
        rw [i2, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
        refine (Real.sqrt_le_sqrt v).trans_eq ?_
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
          Real.mul_self_sqrt (by norm_num)]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ => zero_le) bound
      have hlt : √(1 / 2 : ℝ) < 1 := by
        rw [Real.sqrt_lt' one_pos]
        norm_num
      simpa using ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hlt)
    obtain ⟨ns, hns, hlim⟩ := hm.exists_seq_tendsto_ae
    have nb : ∀ᵐ ω ∂P, ω ∉ bad := measure_eq_zero_iff_ae_notMem.1 bad0
    filter_upwards [hlim, nb] with ω h1 h2
    refine tendsto_nhds_unique h1 (((conv ω t).comp hns.tendsto_atTop).congr fun k => ?_)
    rw [Function.comp_apply, zgood ω h2]
  exact ⟨B, hX.congr mod, cont, zero, mB⟩

/-- Standard Brownian motion exists. -/
theorem exists_standardBM : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ StandardBM P B := by
  have hp := BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  have : ∀ I : Finset ℝ≥0, IsProbabilityMeasure (BrownianReal.projectiveFamily I) :=
    fun I => inferInstance
  set Q : Measure (ℝ≥0 → ℝ) := projectiveLimit (ι := ℝ≥0) (α := fun _ => ℝ)
    BrownianReal.projectiveFamily hp with hQ
  have hpre : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) Q :=
    ⟨fun I => ⟨(Finset.measurable_restrict I).aemeasurable,
      isProjectiveLimit_projectiveLimit hp I⟩⟩
  obtain ⟨B, hB⟩ := exists_modification hpre fun t => measurable_pi_apply t
  exact ⟨ℝ≥0 → ℝ, inferInstance, Q, B, isProbabilityMeasure_projectiveLimit hp, hB⟩

/-! ## The two-sided motion -/

/-- The two-sided path with variance `σ^2` per unit of `x`, from two standard motions. -/
noncomputable def twoSided (σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω × Ω) (x : ℝ) : ℝ :=
  σ * (B x.toNNReal ω.1 + B (-x).toNNReal ω.2)

variable {B : ℝ≥0 → Ω → ℝ}

theorem isRandomPath_twoSided (hB : StandardBM P B) (σ : ℝ) : IsRandomPath (twoSided σ B) where
  continuous ω := continuous_const.mul
    (((hB.continuous ω.1).comp continuous_real_toNNReal).add
      ((hB.continuous ω.2).comp (continuous_real_toNNReal.comp continuous_neg)))
  zero ω := by simp [twoSided, hB.zero]
  measurable _ := (((hB.measurable _).comp measurable_fst).add
    ((hB.measurable _).comp measurable_snd)).const_mul _

theorem StandardBM.measureReal_osc_le [IsProbabilityMeasure P] (hB : StandardBM P B)
    (u v L : ℝ≥0) (huv : u ≤ v) (hvL : v ≤ u + L) {b : ℝ} (hb : 0 < b) :
    P.real {ω | ∃ t ∈ Icc u v, b < |B t ω - B u ω|} ≤
      (gaussFour + 3) * (L : ℝ) ^ 2 / b ^ 4 := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_iUnion_gridBad_le hB.pre hB.measurable u L hb)
  rintro ω ⟨t, ⟨h1, h2⟩, h3⟩
  have htL : t ≤ u + L := h2.trans hvL
  rcases eq_or_ne L 0 with rfl | hL
  · rw [add_zero] at htL
    rw [le_antisymm htL h1, sub_self, abs_zero] at h3
    exact absurd h3 (not_lt.2 hb.le)
  have Lpos : 0 < L := pos_iff_ne_zero.2 hL
  obtain ⟨s, hs⟩ : ∃ s, s = t - u := ⟨_, rfl⟩
  have ht : t = u + s := by rw [hs, add_tsub_cancel_of_le h1]
  have hsL : s ≤ L := by
    rw [hs]
    exact tsub_le_iff_left.2 htL
  -- grid points converging to `t`
  set k : ℕ → ℕ := fun M => ⌊s / L * 2 ^ M⌋₊ with hk
  have kle : ∀ M, k M ≤ 2 ^ M := by
    intro M
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_of_le_one_left (by positivity) ((div_le_one Lpos).2 hsL)
  have glim : Tendsto (fun M => gridPoint u L M (k M)) atTop (𝓝 t) := by
    have e : ∀ M, gridPoint u L M (k M) = u + dyad M (s / L) * L := by
      intro M
      unfold gridPoint dyad
      simp only [hk]
      ring
    have d : Tendsto (fun M => dyad M (s / L)) atTop (𝓝 (s / L)) := by
      have half : Tendsto (fun M : ℕ => (1 : ℝ≥0) / 2 ^ M) atTop (𝓝 0) := by
        have := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num)
        simpa [div_pow] using this
      have lo : Tendsto (fun M : ℕ => s / L - 1 / 2 ^ M) atTop (𝓝 (s / L)) := by
        simpa using (tendsto_const_nhds (x := s / L)).sub half
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
        (fun M => ?_) (fun M => dyad_le _ _)
      exact tsub_le_iff_right.2 (lt_dyad_add M (s / L)).le
    have := (d.mul_const L).const_add u
    rw [div_mul_cancel₀ _ hL, ← ht] at this
    exact this.congr fun M => (e M).symm
  have lim : Tendsto (fun M => |B (gridPoint u L M (k M)) ω - B u ω|) atTop
      (𝓝 |B t ω - B u ω|) :=
    ((((hB.continuous ω).tendsto t).comp glim).sub_const _).abs
  obtain ⟨M, hM⟩ := (lim.eventually_const_lt h3).exists
  exact mem_iUnion.2 ⟨M, k M, kle M, hM⟩

theorem fluct_twoSided [IsProbabilityMeasure P] (hB : StandardBM P B) (σ : ℝ) :
    Fluct (P.prod P) (twoSided σ B) (272 * σ ^ 4 * (gaussFour + 3)) 0 := by
  intro a L b hL Lpos bpos
  have g0 := gaussFour_nonneg
  have rhs : 0 ≤ 272 * σ ^ 4 * (gaussFour + 3) * L ^ 2 / b ^ 4 := by
    have : 0 ≤ σ ^ 4 := by positivity
    have : 0 ≤ gaussFour + 3 := by linarith
    positivity
  rcases eq_or_ne σ 0 with h | h
  · have e : {ω : Ω × Ω | ∃ y ∈ Icc a (a + L), b < |twoSided σ B ω y - twoSided σ B ω a|} = ∅ :=
      eq_empty_of_forall_notMem fun ω ⟨y, _, hy⟩ => by
        simp [twoSided, h] at hy
        linarith
    rw [e, measureReal_empty]
    exact rhs
  have aσ : 0 < |σ| := abs_pos.2 h
  set c := b / (2 * |σ|) with hc
  have cpos : 0 < c := by positivity
  set E1 : Set Ω := {ω | ∃ t ∈ Icc a.toNNReal (a + L).toNNReal, c < |B t ω - B a.toNNReal ω|}
    with hE1
  set E2 : Set Ω := {ω | ∃ t ∈ Icc (-(a + L)).toNNReal (-a).toNNReal,
    c < |B t ω - B (-(a + L)).toNNReal ω|} with hE2
  -- on the negative side the anchor is the right end
  set E3 : Set Ω := {ω | ∃ t ∈ Icc (-(a + L)).toNNReal (-a).toNNReal,
    2 * c < |B t ω - B (-a).toNNReal ω|} with hE3
  have len : ∀ x y : ℝ, x ≤ y → y ≤ x + L → y.toNNReal ≤ x.toNNReal + L.toNNReal := by
    intro x y _ h2
    refine (Real.toNNReal_le_toNNReal h2).trans Real.toNNReal_add_le
  set c' := b / (4 * |σ|) with hc'
  have c'pos : 0 < c' := by positivity
  set F1 : Set (Ω × Ω) := {ω | ω.1 ∈ E1} with hF1
  set F2 : Set (Ω × Ω) := {ω | ω.2 ∈ {ω : Ω | ∃ t ∈ Icc (-(a + L)).toNNReal (-a).toNNReal,
    c' < |B t ω - B (-(a + L)).toNNReal ω|}} with hF2
  have hsub : {ω : Ω × Ω | ∃ y ∈ Icc a (a + L), b < |twoSided σ B ω y - twoSided σ B ω a|} ⊆
      F1 ∪ F2 := by
    rintro ω ⟨y, ⟨h1, h2⟩, h3⟩
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have n1 : |B y.toNNReal ω.1 - B a.toNNReal ω.1| ≤ c := by
      by_contra hlt
      exact hcon.1 ⟨y.toNNReal, ⟨Real.toNNReal_le_toNNReal h1, Real.toNNReal_le_toNNReal h2⟩,
        not_le.1 hlt⟩
    have n2 : ∀ z, a ≤ z → z ≤ a + L →
        |B (-z).toNNReal ω.2 - B (-(a + L)).toNNReal ω.2| ≤ c' := by
      intro z z1 z2
      by_contra hlt
      exact hcon.2 ⟨(-z).toNNReal, ⟨Real.toNNReal_le_toNNReal (neg_le_neg z2),
        Real.toNNReal_le_toNNReal (neg_le_neg z1)⟩, not_le.1 hlt⟩
    have m1 := n2 y h1 h2
    have m2 := n2 a le_rfl (by linarith)
    have n3 : |B (-y).toNNReal ω.2 - B (-a).toNNReal ω.2| ≤ 2 * c' := by
      have := abs_sub_le (B (-y).toNNReal ω.2) (B (-(a + L)).toNNReal ω.2) (B (-a).toNNReal ω.2)
      rw [abs_sub_comm (B (-(a + L)).toNNReal ω.2)] at this
      linarith
    have e : twoSided σ B ω y - twoSided σ B ω a =
        σ * ((B y.toNNReal ω.1 - B a.toNNReal ω.1) +
          (B (-y).toNNReal ω.2 - B (-a).toNNReal ω.2)) := by
      unfold twoSided
      ring
    rw [e, abs_mul] at h3
    have h4 : |σ| * (c + 2 * c') = b := by
      rw [hc, hc']
      field_simp
      ring
    have h5 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add n1 n3))
      (abs_nonneg σ)
    linarith
  have L' : (L.toNNReal : ℝ) = L := Real.coe_toNNReal _ Lpos.le
  have p1 : P.real E1 ≤ (gaussFour + 3) * L ^ 2 / c ^ 4 := by
    have := hB.measureReal_osc_le a.toNNReal (a + L).toNNReal L.toNNReal
      (Real.toNNReal_le_toNNReal (by linarith)) (len _ _ (by linarith) le_rfl) cpos
    rwa [L'] at this
  have p2 : P.real {ω : Ω | ∃ t ∈ Icc (-(a + L)).toNNReal (-a).toNNReal,
      c' < |B t ω - B (-(a + L)).toNNReal ω|} ≤ (gaussFour + 3) * L ^ 2 / c' ^ 4 := by
    have := hB.measureReal_osc_le (-(a + L)).toNNReal (-a).toNNReal L.toNNReal
      (Real.toNNReal_le_toNNReal (by linarith))
      (len _ _ (by linarith) (by linarith)) c'pos
    rwa [L'] at this
  have q1 : (P.prod P).real F1 = P.real E1 := by
    have : F1 = E1 ×ˢ univ := by
      ext ω
      simp [hF1]
    rw [this, measureReal_prod_prod, probReal_univ, mul_one]
  have q2 : (P.prod P).real F2 = P.real {ω : Ω | ∃ t ∈ Icc (-(a + L)).toNNReal (-a).toNNReal,
      c' < |B t ω - B (-(a + L)).toNNReal ω|} := by
    have : F2 = univ ×ˢ {ω : Ω | ∃ t ∈ Icc (-(a + L)).toNNReal (-a).toNNReal,
        c' < |B t ω - B (-(a + L)).toNNReal ω|} := by
      ext ω
      simp [hF2]
    rw [this, measureReal_prod_prod, probReal_univ, one_mul]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [q1, q2]
  refine (add_le_add p1 p2).trans ?_
  have σ4 : |σ| ^ 4 = σ ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have e : (gaussFour + 3) * L ^ 2 / c ^ 4 + (gaussFour + 3) * L ^ 2 / c' ^ 4 =
      272 * σ ^ 4 * (gaussFour + 3) * L ^ 2 / b ^ 4 := by
    rw [hc, hc', div_pow, div_pow, mul_pow, mul_pow, σ4]
    field_simp
    ring
  rw [e]

/-! ## Grid increments and the limit in Donsker's theorem -/

theorem sum_Ico_neg_nat (F : ℤ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Ico (-(N : ℤ)) N, F j =
      (∑ i : Fin N, F (i : ℕ)) + ∑ i : Fin N, F (-((i : ℕ) : ℤ) - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F i), Fin.sum_univ_eq_sum_range (fun i => F (-i - 1))]
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Finset.Ico (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
        insert (-(N : ℤ) - 1) (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) N)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ,
      Finset.sum_range_succ]
    · ring
    · simp
    · simp only [Finset.mem_insert, Finset.mem_Ico]
      omega

/-- The characteristic function of the increments over the first `N` cells of width `δ`. -/
theorem StandardBM.integral_exp_increments [IsProbabilityMeasure P] (hB : StandardBM P B)
    {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) (r : Fin N → ℝ) :
    ∫ ω, exp ((∑ i, r i * (B (((i : ℕ) + 1) * δ).toNNReal ω -
        B ((i : ℕ) * δ).toNNReal ω) : ℝ) * I) ∂P =
      ∏ i, exp (-(δ * r i ^ 2 / 2) : ℝ) := by
  set τ : Fin (N + 1) → ℝ≥0 := fun i => (((i : ℕ) : ℝ) * δ).toNNReal with hτ
  have mono : Monotone τ := fun i j h => Real.toNNReal_le_toNNReal
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hδ)
  set D : Fin N → Ω → ℝ := fun i ω => B (τ i.succ) ω - B (τ i.castSucc) ω with hD
  have mD : ∀ i, Measurable (D i) := fun i => (hB.measurable _).sub (hB.measurable _)
  have hind : iIndepFun D P := hB.pre.hasIndepIncrements N τ mono
  have law : ∀ i, P.map (D i) = gaussianReal 0 δ.toNNReal := by
    intro i
    have := (hB.pre.hasLaw_sub (τ i.succ) (τ i.castSucc)).map_eq
    have e : nnDist (τ i.succ).val (τ i.castSucc).val = δ.toNNReal := by
      refine NNReal.eq ?_
      rw [coe_nnDist, Real.dist_eq, Real.coe_toNNReal _ hδ]
      change |((τ i.succ : ℝ≥0) : ℝ) - (τ i.castSucc : ℝ)| = δ
      have v : ∀ k : Fin (N + 1), (τ k : ℝ) = ((k : ℕ) : ℝ) * δ := fun k =>
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hδ)
      rw [v, v, Fin.val_succ, Fin.val_castSucc, Nat.cast_add_one, add_mul, one_mul,
        add_sub_cancel_left, abs_of_nonneg hδ]
    rw [e] at this
    exact this
  set Y : Fin N → Ω → ℝ := fun i ω => r i * D i ω with hY
  have mY : ∀ i, Measurable (Y i) := fun i => (mD i).const_mul _
  have iY : iIndepFun Y P := hind.comp (fun i x => r i * x) fun i => measurable_const_mul _
  have key := iY.charFun_map_fun_sum_eq_prod fun i => (mY i).aemeasurable
  have lhs : ∫ ω, exp ((∑ i, r i * (B (((i : ℕ) + 1) * δ).toNNReal ω -
      B ((i : ℕ) * δ).toNNReal ω) : ℝ) * I) ∂P =
      charFun (P.map fun ω => ∑ i, Y i ω) 1 := by
    rw [charFun_apply_real, integral_map
      (Finset.measurable_fun_sum _ fun i _ => mY i).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hY, hD, hτ, Fin.val_succ, Fin.val_castSucc, Nat.cast_add_one, ofReal_one, one_mul]
  rw [lhs, key, Finset.prod_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : P.map (Y i) = (P.map (D i)).map (r i * ·) := by
    rw [Measure.map_map (measurable_const_mul _) (mD i)]
    rfl
  rw [e, charFun_map_mul, mul_one, law, charFun_gaussianReal]
  push_cast [Real.coe_toNNReal _ hδ]
  ring_nf

theorem gridGaussian_twoSided [IsProbabilityMeasure P] (hB : StandardBM P B) (σ : ℝ) :
    GridGaussian (P.prod P) (twoSided σ B) (σ ^ 2) := by
  intro δ hδ N t
  set T : ℤ → ℝ := fun j => if h : j ∈ Finset.Ico (-(N : ℤ)) N then t ⟨j, h⟩ else 0 with hT
  have hTt : ∀ j : Cells N, t j = T j.1 := fun j => by
    simp only [hT, dif_pos j.2, Subtype.coe_eta]
  set rp : Fin N → ℝ := fun i => σ * T (i : ℕ) with hrp
  set rm : Fin N → ℝ := fun i => -(σ * T (-((i : ℕ) : ℤ) - 1)) with hrm
  set S : (Fin N → ℝ) → Ω → ℝ := fun r ω => ∑ i, r i * (B (((i : ℕ) + 1) * δ).toNNReal ω -
    B ((i : ℕ) * δ).toNNReal ω) with hS
  have split : ∀ ω : Ω × Ω, ∑ j, t j * incr δ N (twoSided σ B ω) j = S rp ω.1 + S rm ω.2 := by
    intro ω
    have h1 : ∑ j, t j * incr δ N (twoSided σ B ω) j =
        ∑ j ∈ Finset.Ico (-(N : ℤ)) N,
          T j * (twoSided σ B ω (((j : ℝ) + 1) * δ) - twoSided σ B ω ((j : ℝ) * δ)) := by
      rw [← Finset.sum_coe_sort (Finset.Ico (-(N : ℤ)) N)]
      exact Finset.sum_congr rfl fun j _ => by rw [hTt j]; rfl
    rw [h1, sum_Ico_neg_nat]
    simp only [hS]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have a : (0 : ℝ) ≤ (i : ℕ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      have b : (0 : ℝ) ≤ ((i : ℕ) + 1) * δ := mul_nonneg (by positivity) hδ.le
      simp only [twoSided, Int.cast_natCast, hrp]
      rw [Real.toNNReal_of_nonpos (neg_nonpos.2 a), Real.toNNReal_of_nonpos (neg_nonpos.2 b),
        hB.zero]
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      have a : (0 : ℝ) ≤ (i : ℕ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      have b : (0 : ℝ) ≤ ((i : ℕ) + 1) * δ := mul_nonneg (by positivity) hδ.le
      have e1 : (((-((i : ℕ) : ℤ) - 1 : ℤ) : ℝ) + 1) * δ = -((i : ℕ) * δ) := by
        push_cast
        ring
      have e2 : ((-((i : ℕ) : ℤ) - 1 : ℤ) : ℝ) * δ = -(((i : ℕ) + 1) * δ) := by
        push_cast
        ring
      simp only [twoSided, e1, e2, neg_neg, hrm]
      rw [Real.toNNReal_of_nonpos (neg_nonpos.2 a), Real.toNNReal_of_nonpos (neg_nonpos.2 b),
        hB.zero]
      ring
  have e : ∀ ω : Ω × Ω, exp ((∑ j, t j * incr δ N (twoSided σ B ω) j : ℝ) * I) =
      exp ((S rp ω.1 : ℝ) * I) * exp ((S rm ω.2 : ℝ) * I) := by
    intro ω
    rw [split, ofReal_add, add_mul, Complex.exp_add]
  simp only [e]
  rw [integral_prod_mul (fun ω => exp ((S rp ω : ℝ) * I)) (fun ω => exp ((S rm ω : ℝ) * I))]
  simp only [hS]
  rw [hB.integral_exp_increments hδ.le, hB.integral_exp_increments hδ.le]
  have R : ∏ j : Cells N, exp (-(σ ^ 2 * δ * t j ^ 2 / 2) : ℝ) =
      exp ((∑ j ∈ Finset.Ico (-(N : ℤ)) N, -(σ ^ 2 * δ * T j ^ 2 / 2) : ℝ)) := by
    rw [ofReal_sum, Complex.exp_sum, ← Finset.prod_coe_sort (Finset.Ico (-(N : ℤ)) N)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hTt j, ofReal_neg]
  rw [R, sum_Ico_neg_nat, ofReal_add, Complex.exp_add, ofReal_sum, ofReal_sum, Complex.exp_sum,
    Complex.exp_sum]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;> congr 1 <;> push_cast [hrp, hrm] <;>
    ring

/-- A random path with the increments of two-sided Brownian motion of variance `σ^2` per unit of
`x`, and the fluctuation bound, exists. -/
theorem exists_brownian_limit (σ : ℝ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (g : Ω → ℝ → ℝ) (C : ℝ), IsProbabilityMeasure P ∧ IsRandomPath g ∧ Fluct P g C 0 ∧
      GridGaussian P g (σ ^ 2) := by
  obtain ⟨Ω, _, P, B, _, hB⟩ := exists_standardBM
  exact ⟨Ω × Ω, inferInstance, P.prod P, twoSided σ B, _, inferInstance,
    isRandomPath_twoSided hB σ, fluct_twoSided hB σ, gridGaussian_twoSided hB σ⟩

/-- **Donsker's theorem with its limit**: the rescaled two-sided walks converge in law, in the
norm `sup |f x| / (1 + |x|)`, to two-sided Brownian motion of variance `c v` per unit of `x`. -/
theorem donsker_brownian {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {ξ : ℤ → Ω₀ → ℝ} {v c : ℝ} (h : IsStep P₀ ξ v) (hc : 0 < c)
    {l : Filter ι} [l.IsCountablyGenerated] {n : ι → ℝ} (hn : Tendsto n l atTop)
    [IsProbabilityMeasure P] (hB : StandardBM P B) :
    ConvLaw l (fun i ω => wdiv (scaledWalk ξ c (n i) ω)) P₀
      (fun ω => wdiv (twoSided (√(c * v)) B ω)) (P.prod P) := by
  have hv : 0 ≤ c * v := mul_nonneg hc.le h.var_nonneg
  refine donsker h hc hn (isRandomPath_twoSided hB _) (fluct_twoSided hB _) ?_
  have := gridGaussian_twoSided hB (√(c * v))
  rwa [Real.sq_sqrt hv] at this

end FiniteRangeExclusion.Donsker
