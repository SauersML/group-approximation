import GroupApproximation.Taut.Cusp.Decay
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The volume of the cusps from a count of separated points

`HasNet F q` says that for every `N ≥ 1` there are at least `N ^ q` elements of the horospherical
group with gauge at most `b N` and mutual distance at least 1. For a Heisenberg group these are the
elements with integral coordinates.

Let `box ρ` be the set of the points `u a(-s) k` with `gauge u ≤ ρ` and `0 ≤ s ≤ 1`. If the points
are contracted until their mutual distance is `3 ρ`, with `N ρ ≥ 1`, the translates of `box ρ` are
disjoint and in a fixed compact set. So the volume of `box ρ` is at most a constant times `ρ ^ q`
(`exists_measure_box_le`). The part of the cusp of depth between `t + j` and `t + j + 1` is a
translate of `box (R exp (-(t + j)))`, and the sum over `j` is a geometric series
(`hasDecay_of_hasNet`).
-/

open MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace GroupApproximation.Taut.Cusp.CuspFrame

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The elements of `P` that are quotients of elements of `K` keep the horospheres and have gauge
0. -/
def IsThin (F : CuspFrame G) : Prop :=
  ∀ k ∈ F.K, ∀ k' ∈ F.K, k' * k⁻¹ ∈ F.P → F.lev (k' * k⁻¹) = 0 ∧ F.gauge (k' * k⁻¹) = 0

/-- There are at least `N ^ q` separated points of gauge at most `b N`. -/
def HasNet (F : CuspFrame G) (q : ℕ) : Prop :=
  ∃ b : ℝ, ∀ N : ℕ, 1 ≤ N → ∃ Λ : Finset G, (∀ x ∈ Λ, x ∈ F.flat ∧ F.gauge x ≤ b * N) ∧
    (∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → 1 ≤ F.gauge (x⁻¹ * y)) ∧ N ^ q ≤ Λ.card

/-- The points `u a(-s) k` with `gauge u ≤ ρ` and `0 ≤ s ≤ 1`. -/
def box (F : CuspFrame G) (ρ : ℝ) : Set G :=
  {x | ∃ u ∈ F.flat, F.gauge u ≤ ρ ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ k ∈ F.K, x = u * F.a (-s) * k}

variable {F : CuspFrame G}

theorem box_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : F.box ρ ⊆ F.box ρ' := by
  rintro x ⟨u, hu, hu', hx⟩
  exact ⟨u, hu, hu'.trans h, hx⟩

theorem isCompact_box [IsTopologicalGroup G] (ρ : ℝ) : IsCompact (F.box ρ) := by
  have h : F.box ρ = {u | u ∈ F.flat ∧ F.gauge u ≤ ρ} * (fun s => F.a (-s)) '' Icc (0 : ℝ) 1 *
      F.K := by
    ext x
    constructor
    · rintro ⟨u, hu, hu', s, hs, k, hk, rfl⟩
      exact Set.mul_mem_mul (Set.mul_mem_mul ⟨hu, hu'⟩ ⟨s, hs, rfl⟩) hk
    · rintro ⟨_, ⟨u, hu, _, ⟨s, hs, rfl⟩, rfl⟩, k, hk, rfl⟩
      exact ⟨u, hu.1, hu.2, s, hs, k, hk, rfl⟩
  rw [h]
  exact ((F.isCompact_ball ρ).mul (isCompact_Icc.image (F.continuous_a.comp continuous_neg))).mul
    F.isCompact_K

/-- **Translates by separated points are disjoint.** -/
theorem disjoint_box (hF : F.IsThin) {x y : G} (hx : x ∈ F.flat) (hy : y ∈ F.flat) {ρ : ℝ}
    (h : 2 * ρ < F.gauge (x⁻¹ * y)) : Disjoint (x • F.box ρ) (y • F.box ρ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨u, hu, hur, s, -, k, hk, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, hvr, t, -, l, hl, rfl⟩, e⟩
  have e0 : y * (v * F.a (-t) * l) = x * (u * F.a (-s) * k) := e
  obtain ⟨w, hw⟩ : ∃ w, w = v⁻¹ * (y⁻¹ * x) * u := ⟨_, rfl⟩
  have hwf : w ∈ F.flat := by
    rw [hw]
    exact F.flat.mul_mem (F.flat.mul_mem (F.flat.inv_mem hv)
      (F.flat.mul_mem (F.flat.inv_mem hy) hx)) hu
  have e1 : l * k⁻¹ = F.a t * w * F.a (-s) := by
    have h1 : l = F.a t * v⁻¹ * y⁻¹ * (x * (u * F.a (-s) * k)) := by
      rw [← e0, F.a_neg]
      group
    rw [h1, hw]
    group
  have hwa : w * F.a (-s) ∈ F.P := F.P.mul_mem hwf.1 (F.a_mem _)
  have hP : l * k⁻¹ ∈ F.P := by
    rw [e1, mul_assoc]
    exact F.P.mul_mem (F.a_mem t) hwa
  obtain ⟨h1, h2⟩ := hF k hk l hl hP
  rw [e1, mul_assoc, F.lev_mul _ (F.a_mem t) _ hwa, F.lev_mul _ hwf.1 _ (F.a_mem _), F.lev_a,
    F.lev_a, hwf.2] at h1
  have hst : t = s := by linarith
  rw [e1, hst, F.gauge_conj w hwf.1 hwf.2] at h2
  have h3 : F.gauge w = 0 := (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
  have e2 : x⁻¹ * y = u * w⁻¹ * v⁻¹ := by
    rw [hw]
    group
  have hw' := F.flat.inv_mem hwf
  have h4 := F.gauge_mul_le (F.flat.mul_mem hu hw') (F.flat.inv_mem hv)
  have h5 := F.gauge_mul_le hu hw'
  rw [F.gauge_inv w hwf.1 hwf.2, h3] at h5
  rw [← e2, F.gauge_inv v hv.1 hv.2] at h4
  linarith

theorem smul_box_subset {x : G} (hx : x ∈ F.flat) (ρ : ℝ) :
    x • F.box ρ ⊆ F.box (F.gauge x + ρ) := by
  rintro _ ⟨_, ⟨u, hu, hur, s, hs, k, hk, rfl⟩, rfl⟩
  refine ⟨x * u, F.flat.mul_mem hx hu, (F.gauge_mul_le hx hu).trans (add_le_add le_rfl hur), s, hs,
    k, hk, ?_⟩
  change x * (u * F.a (-s) * k) = _
  simp only [mul_assoc]

variable [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {q : ℕ}

/-- The volume of a small box. -/
theorem exists_measure_box_le_one (hF : F.IsThin) (hq : F.HasNet q) :
    ∃ V : ℝ≥0∞, V ≠ ∞ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → μ (F.box ρ) ≤ V * ENNReal.ofReal (ρ ^ q) := by
  classical
  obtain ⟨b, hb⟩ := hq
  refine ⟨μ (F.box (6 * |b| + 1)), (isCompact_box _).measure_lt_top.ne, fun ρ hρ hρ1 => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈ρ⁻¹⌉₊ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N * ρ := by
    have h1 : ρ⁻¹ ≤ N := hN ▸ Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 hρ.le
    rwa [inv_mul_cancel₀ hρ.ne'] at h2
  have hN2 : N * ρ ≤ 2 := by
    have h1 : (N : ℝ) < ρ⁻¹ + 1 := hN ▸ Nat.ceil_lt_add_one (inv_nonneg.2 hρ.le)
    have h2 := mul_le_mul_of_nonneg_right h1.le hρ.le
    rw [add_mul, inv_mul_cancel₀ hρ.ne', one_mul] at h2
    linarith
  have hN0 : 1 ≤ N := by
    refine Nat.one_le_iff_ne_zero.2 fun h => ?_
    rw [h, Nat.cast_zero, zero_mul] at hN1
    exact absurd hN1 (not_le.2 zero_lt_one)
  obtain ⟨Λ, hΛ, hsep, hcard⟩ := hb N hN0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = -Real.log (3 * ρ) := ⟨_, rfl⟩
  have hσ' : Real.exp (-σ) = 3 * ρ := by rw [hσ, neg_neg, Real.exp_log (by positivity)]
  obtain ⟨f, hf⟩ : ∃ f : G → G, ∀ x, f x = F.a σ * x * F.a (-σ) := ⟨_, fun _ => rfl⟩
  have hfl : ∀ x ∈ Λ, f x ∈ F.flat := fun x hx => by
    rw [hf]
    exact F.conj_a_mem_flat (hΛ x hx).1 σ
  have hfg : ∀ x ∈ Λ, F.gauge (f x) ≤ 6 * |b| := fun x hx => by
    rw [hf, F.gauge_conj x (hΛ x hx).1.1 (hΛ x hx).1.2, hσ']
    have h1 : F.gauge x ≤ |b| * N :=
      (hΛ x hx).2.trans (mul_le_mul_of_nonneg_right (le_abs_self b) N.cast_nonneg)
    calc 3 * ρ * F.gauge x ≤ 3 * ρ * (|b| * N) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * |b| * (N * ρ) := by ring
      _ ≤ 3 * |b| * 2 := mul_le_mul_of_nonneg_left hN2 (by positivity)
      _ = 6 * |b| := by ring
  have hdisj : (Λ : Set G).PairwiseDisjoint fun x => f x • F.box ρ := fun x hx y hy hxy => by
    refine disjoint_box hF (hfl x hx) (hfl y hy) ?_
    have e : (f x)⁻¹ * f y = F.a σ * (x⁻¹ * y) * F.a (-σ) := by
      rw [hf, hf, F.a_neg]
      group
    have h1 := F.flat.mul_mem (F.flat.inv_mem (hΛ x hx).1) (hΛ y hy).1
    rw [e, F.gauge_conj _ h1.1 h1.2, hσ']
    have h2 := mul_le_mul_of_nonneg_left (hsep x hx y hy hxy) (by positivity : 0 ≤ 3 * ρ)
    linarith
  have hsum : (Λ.card : ℝ≥0∞) * μ (F.box ρ) ≤ μ (F.box (6 * |b| + 1)) := by
    have h1 := measure_biUnion_finset (μ := μ) hdisj fun x _ =>
      ((isCompact_box (F := F) ρ).measurableSet).const_smul (f x)
    simp only [measure_smul, Finset.sum_const, nsmul_eq_mul] at h1
    rw [← h1]
    refine measure_mono (iUnion₂_subset fun x hx => ?_)
    exact (smul_box_subset (hfl x hx) ρ).trans (box_mono (add_le_add (hfg x hx) hρ1))
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (ρ ^ q) * Λ.card := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 : ℝ) ≤ (N * ρ) ^ q := one_le_pow₀ hN1
      _ = ρ ^ q * (N ^ q : ℕ) := by
        rw [mul_pow, Nat.cast_pow, mul_comm]
      _ ≤ ρ ^ q * Λ.card := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hcard) (by positivity)
  calc μ (F.box ρ) = 1 * μ (F.box ρ) := (one_mul _).symm
    _ ≤ ENNReal.ofReal (ρ ^ q) * Λ.card * μ (F.box ρ) := mul_le_mul_left h1 _
    _ = Λ.card * μ (F.box ρ) * ENNReal.ofReal (ρ ^ q) := by ring
    _ ≤ μ (F.box (6 * |b| + 1)) * ENNReal.ofReal (ρ ^ q) := mul_le_mul_left hsum _

/-- **The volume of a box.** -/
theorem exists_measure_box_le (hF : F.IsThin) (hq : F.HasNet q) (ρ₀ : ℝ) :
    ∃ V : ℝ≥0∞, V ≠ ∞ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → μ (F.box ρ) ≤ V * ENNReal.ofReal (ρ ^ q) := by
  obtain ⟨V, hV, hVρ⟩ := exists_measure_box_le_one (μ := μ) hF hq
  refine ⟨V + μ (F.box ρ₀), ENNReal.add_ne_top.2 ⟨hV, (isCompact_box _).measure_lt_top.ne⟩,
    fun ρ hρ hρ0 => ?_⟩
  rw [add_mul]
  rcases le_or_gt ρ 1 with h | h
  · exact (hVρ ρ hρ h).trans le_self_add
  · refine le_trans ?_ le_add_self
    refine (measure_mono (box_mono hρ0)).trans ?_
    conv_lhs => rw [← mul_one (μ (F.box ρ₀)), ← ENNReal.ofReal_one]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (one_le_pow₀ h.le)) _

/-- **The volume of the cusps decreases exponentially,** with the exponent from the count. -/
theorem hasDecay_of_hasNet (hF : F.IsThin) (hq : F.HasNet q) (hq0 : q ≠ 0) : F.HasDecay μ q := by
  intro R T
  obtain ⟨R', hR'⟩ : ∃ R', R' = max R 1 := ⟨_, rfl⟩
  have hRR : R ≤ R' := hR' ▸ le_max_left _ _
  have hR0 : 0 < R' := zero_lt_one.trans_le (hR' ▸ le_max_right _ _)
  obtain ⟨V, hV, hVρ⟩ := exists_measure_box_le (μ := μ) hF hq (R' * Real.exp (-T))
  have hlt : ENNReal.ofReal (Real.exp (-(q : ℝ))) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hq0)))
  refine ⟨V * ENNReal.ofReal (R' ^ q) * (1 - ENNReal.ofReal (Real.exp (-(q : ℝ))))⁻¹,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hlt).ne'), fun t ht => ?_⟩
  have hsub : F.tail R t ⊆ ⋃ j : ℕ, F.a (-(t + j)) • F.box (R' * Real.exp (-(t + j))) := by
    rintro x ⟨u, hu, hur, s, hs, k, hk, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = ⌊s - t⌋₊ := ⟨_, rfl⟩
    have h1 : (j : ℝ) ≤ s - t := hj ▸ Nat.floor_le (sub_nonneg.2 hs)
    have h2 : s - t < j + 1 := hj ▸ Nat.lt_floor_add_one _
    refine mem_iUnion.2 ⟨j, F.a (t + j) * u * F.a (-(t + j)) * F.a (-(s - (t + j))) * k,
      ⟨_, F.conj_a_mem_flat hu (t + j), ?_, s - (t + j), ⟨by linarith, by linarith⟩, k, hk, rfl⟩,
      ?_⟩
    · rw [F.gauge_conj u hu.1 hu.2, mul_comm]
      exact mul_le_mul_of_nonneg_right (hur.trans hRR) (Real.exp_pos _).le
    · change F.a (-(t + j)) * (F.a (t + j) * u * F.a (-(t + j)) * F.a (-(s - (t + j))) * k) = _
      have e : F.a (-s) = F.a (-(t + j)) * F.a (-(s - (t + j))) := by
        rw [← F.a_add]
        congr 1
        ring
      rw [e, F.a_neg (t + j)]
      group
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hterm : ∀ j : ℕ, μ (F.a (-(t + j)) • F.box (R' * Real.exp (-(t + j)))) ≤
      V * ENNReal.ofReal (R' ^ q) * ENNReal.ofReal (Real.exp (-(q * t))) *
        ENNReal.ofReal (Real.exp (-(q : ℝ))) ^ j := fun j => by
    rw [measure_smul]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine (hVρ _ (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
      hR0.le)).trans_eq ?_
    have h1 : (R' * Real.exp (-(t + j))) ^ q =
        R' ^ q * Real.exp (-(q * t)) * Real.exp (-(q : ℝ)) ^ j := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Real.exp_pos _).le]
    ring
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact mul_right_comm _ _ _

end GroupApproximation.Taut.Cusp.CuspFrame
