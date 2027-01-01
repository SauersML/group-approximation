/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.WalkExpect
public import FiniteRangeExclusion.Tasep.Hitting
public import FiniteRangeExclusion.Tasep.ContinuousMapping
public import FiniteRangeExclusion.Donsker.Brownian
public import FiniteRangeExclusion.Donsker.Equilibrium

/-!
# The walk expectation converges to a Brownian expectation

The mean of the value at the stopping level of the geometric walk converges to the mean of the
limit value at the hitting time of Brownian motion of diffusivity `2`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace FiniteRangeExclusion.Tasep

open Donsker

/-- Geometric steps indexed by `ℤ`. -/
noncomputable def stepsZ : Measure (ℤ → ℕ) := Measure.infinitePi fun _ => geo

instance : IsProbabilityMeasure stepsZ := by unfold stepsZ; infer_instance

/-- The centred step. -/
def xi (y : ℤ) (u : ℤ → ℕ) : ℝ := 1 - (u y : ℝ)

theorem hasSum_half_pow_mul (f : ℕ → ℝ) {s : ℝ}
    (h : HasSum (fun n : ℕ => f n * (1 / 2) ^ n) (2 * s)) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * f n) s := by
  have := h.mul_left (1 / 2)
  have e : (1 / 2 : ℝ) * (2 * s) = s := by ring
  rw [e] at this
  refine this.congr_fun fun n => ?_
  rw [pow_succ]
  ring

theorem hasSum_geo_one : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * 1) 1 := by
  refine hasSum_half_pow_mul _ ?_
  simpa only [one_mul, mul_one] using hasSum_geometric_two

theorem hasSum_geo_id : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * n) 1 := by
  refine hasSum_half_pow_mul _ ?_
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  norm_num at h ⊢
  exact h

theorem hasSum_geo_sq : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ 2) 3 := by
  refine hasSum_half_pow_mul _ ?_
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := ((h2.mul_left 2).sub (h1.mul_left 3)).sub (hasSum_geometric_two.mul_left 2)
  norm_num at h ⊢
  refine h.congr_fun fun n => ?_
  rw [Nat.cast_choose_two]
  push_cast
  ring

theorem integral_geo {f : ℕ → ℝ} (hf : Integrable f geo) {s : ℝ}
    (h : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * f n) s) : ∫ n, f n ∂geo = s := by
  rw [integral_countable' hf, ← h.tsum_eq]
  exact tsum_congr fun n => by rw [geo_real_singleton, smul_eq_mul]

theorem integrable_geo_pow (k : ℕ) : Integrable (fun n : ℕ => (1 - (n : ℝ)) ^ k) geo := by
  unfold geo
  rw [integrable_geometricMeasure_iff halfI_ne_zero]
  have h0 : (halfI : ℝ) = 1 / 2 := rfl
  rw [h0]
  have hs : Summable fun n : ℕ => (((n : ℝ) ^ k) * (1 / 2) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  have h1 : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * 2 ^ k * ((n : ℝ) ^ k + 1) := by
    refine ((hs.add summable_geometric_two).mul_left (2 ^ k)).congr fun n => ?_
    ring
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h1
  · norm_num
  have h2 : ‖(1 - (n : ℝ)) ^ k‖ ≤ 2 ^ k * ((n : ℝ) ^ k + 1) := by
    rw [norm_pow, Real.norm_eq_abs]
    have h3 : |1 - (n : ℝ)| ≤ 2 * max (n : ℝ) 1 := by
      rw [abs_le]
      have := le_max_left (n : ℝ) 1
      have := le_max_right (n : ℝ) 1
      constructor <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine (pow_le_pow_left₀ (abs_nonneg _) h3 k).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (n : ℝ) 1 with h | h
    · rw [max_eq_right h, one_pow]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right zero_le_one
  have h4 : (1 - (1 / 2 : ℝ)) ^ n * (1 / 2) ≤ (1 / 2) ^ n := by
    have e : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  refine (mul_le_mul h4 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem isStep_xi : IsStep stepsZ xi 2 := by
  have hm : ∀ y, Measurable (xi y) := fun y =>
    measurable_const.sub ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
      (measurable_pi_apply y))
  set f : ℕ → ℝ := fun n => 1 - (n : ℝ) with hf
  have hfm : Measurable f := measurable_from_nat
  have hmp : ∀ y : ℤ, MeasurePreserving (Function.eval y) stepsZ geo := fun y =>
    measurePreserving_eval_infinitePi (fun _ : ℤ => geo) y
  have hint : ∀ k : ℕ, ∫ u, xi 0 u ^ k ∂stepsZ = ∫ n, f n ^ k ∂geo := by
    intro k
    rw [← (hmp 0).map_eq, integral_map (hmp 0).measurable.aemeasurable
      (hfm.pow_const k).aestronglyMeasurable]
    rfl
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℤ => geo) (X := fun _ => f) fun _ => hfm
  · intro y
    refine ⟨(hm y).aemeasurable, (hm 0).aemeasurable, ?_⟩
    have e : ∀ z : ℤ, stepsZ.map (xi z) = geo.map f := by
      intro z
      rw [← (hmp z).map_eq, Measure.map_map hfm (hmp z).measurable]
      rfl
    rw [e, e]
  · have h4 : MemLp f 4 geo := by
      rw [← integrable_norm_rpow_iff hfm.aestronglyMeasurable (by norm_num) (by norm_num)]
      have e : (fun n => ‖f n‖ ^ (4 : ℝ≥0∞).toReal) = fun n => (1 - (n : ℝ)) ^ 4 := by
        funext n
        rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
          (show Even 4 by decide).pow_abs]
      rw [e]
      exact integrable_geo_pow 4
    exact h4.comp_measurePreserving (hmp 0)
  · have h := hint 1
    simp only [pow_one] at h
    rw [h]
    refine integral_geo (by simpa using integrable_geo_pow 1) ?_
    have h2 := hasSum_geo_one.sub hasSum_geo_id
    rw [sub_self] at h2
    exact h2.congr_fun fun n => by simp only [hf]; ring
  · rw [hint 2]
    refine integral_geo (integrable_geo_pow 2) ?_
    have h2 := (hasSum_geo_one.sub (hasSum_geo_id.mul_left 2)).add hasSum_geo_sq
    have e : (1 : ℝ) - 2 * 1 + 3 = 2 := by norm_num
    rw [e] at h2
    exact h2.congr_fun fun n => by simp only [hf]; ring

theorem measurePreserving_restrict_steps :
    MeasurePreserving (fun (u : ℤ → ℕ) (k : ℕ) => u k) stepsZ steps := by
  have hm : Measurable fun (u : ℤ → ℕ) (k : ℕ) => u k :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (k : ℤ)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  set e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩ with he
  have hpre : (fun (u : ℤ → ℕ) (k : ℕ) => u k) ⁻¹' Set.pi s t
      = Set.pi (s.map e) fun z => t z.toNat := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, mem_map]
    constructor
    · rintro h z ⟨k, hk, rfl⟩
      simpa [he] using h k hk
    · intro h k hk
      simpa [he] using h (e k) ⟨k, hk, rfl⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht), hpre, stepsZ,
    Measure.infinitePi_pi, prod_map]
  · simp [he]
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := mem_map.1 hz
    simpa [he] using ht k hk

theorem pos_eq_walk (w : ℤ) (u : ℤ → ℕ) (j : ℕ) :
    (pos w (fun k : ℕ => u k) j : ℝ) = w - 2 * j + walk (fun y => xi y u) j := by
  have h : ∀ j : ℕ, walk (fun y => xi y u) j = ∑ k ∈ range j, (1 - (u k : ℝ)) := by
    intro j
    induction j with
    | zero => simp [walk]
    | succ j ih =>
      rw [Nat.cast_add, Nat.cast_one, walk_add_one, ih, sum_range_succ]
      rfl
  rw [h, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  unfold pos
  push_cast
  ring

theorem linear_natCast (f : ℤ → ℝ) (j : ℕ) : linear f j = f j := by
  unfold linear
  have e : ⌊(j : ℝ)⌋ = (j : ℤ) := Int.floor_natCast j
  rw [e]
  push_cast
  ring

/-- The scaled path at a grid time. -/
theorem scaledWalk_grid (u : ℤ → ℕ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    scaledWalk xi 1 (δ⁻¹ ^ 2) u (j * δ ^ 2) = δ * walk (fun y => xi y u) j := by
  unfold scaledWalk
  have e1 : (√(δ⁻¹ ^ 2))⁻¹ = δ := by
    rw [Real.sqrt_sq (inv_nonneg.2 hδ.le), inv_inv]
  have e2 : 1 * δ⁻¹ ^ 2 * (j * δ ^ 2) = (j : ℝ) := by
    field_simp
  rw [e1, e2, linear_natCast]

/-- The value of the limit: the limit function at the hitting point of the path. -/
noncomputable def limitVal (h : ℝ → ℝ) (Bl : ℝ → ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ) : ℝ :=
  if hit (fun σ : ℝ≥0 => b σ - h σ) (-a) < ⊤ then
    Bl (hit (fun σ : ℝ≥0 => b σ - h σ) (-a)).toReal
      (a + b (hit (fun σ : ℝ≥0 => b σ - h σ) (-a)).toReal)
  else 0

/-- The scaling of the walk data. -/
structure WalkScaling {α : Type*} (l : Filter α) (δ : α → ℝ) (n : α → ℕ) (y : α → ℕ → ℤ)
    (w c : α → ℤ) (B : α → ℕ → ℤ → ℝ) (h : ℝ → ℝ) (Bl : ℝ → ℝ → ℝ) (a M : ℝ) : Prop where
  pos : ∀ i, 0 < δ i
  zero : Tendsto δ l (𝓝 0)
  levels : Tendsto (fun i => δ i ^ 2 * n i) l atTop
  start : Tendsto (fun i => δ i * (w i - c i)) l (𝓝 a)
  boundary : ∀ b : ℝ, ∀ e > 0, ∀ᶠ i in l, ∀ j : ℕ, δ i ^ 2 * j ≤ b →
    |δ i * (y i j + 2 * j - c i) - h (δ i ^ 2 * j)| < e
  bound : ∀ i j z, |B i j z| ≤ M
  near : ∀ σ z : ℝ, ∀ e > 0, ∃ r > 0, ∀ᶠ i in l, ∀ (j : ℕ) (v : ℤ), y i j < v →
    |δ i ^ 2 * j - σ| < r → |δ i * (v + 2 * j - c i) - z| < r → |B i j v - Bl σ z| ≤ e
  far : ∀ e > 0, ∃ L : ℝ, ∀ᶠ i in l, ∀ (j : ℕ) (v : ℤ), y i j < v →
    (0 < j → v < y i (j - 1)) → L ≤ δ i ^ 2 * j → |B i j v| ≤ e
  contH : Continuous h
  contB : Continuous fun q : ℝ × ℝ => Bl q.1 q.2
  boundB : ∀ σ z, |Bl σ z| ≤ M

end FiniteRangeExclusion.Tasep
