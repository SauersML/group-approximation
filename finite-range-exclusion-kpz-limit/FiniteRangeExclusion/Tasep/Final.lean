/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Tight
public import FiniteRangeExclusion.Tasep.Exists
public import FiniteRangeExclusion.Tasep.EveryStart

/-!
# TASEP converges to the KPZ fixed point

`tightAt_tasep`: from every converging sequence of fixed starts the rescaled height at one time
is tight. With the convergence at finitely many points this gives that the KPZ fixed point exists
(`kpzExists`) and that TASEP converges to it at finitely many times (`everyStartAt_tasep`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

open FiniteRangeExclusion FiniteRangeExclusion.Donsker

theorem interp_int (h : ℤ → ℝ) (x : ℤ) : interp h x = h x := by
  unfold interp
  rw [Int.floor_intCast]
  ring

theorem interp_bound {h : ℤ → ℝ} {M τ : ℝ} (M0 : 0 ≤ M) (τ0 : 0 < τ)
    (hb : ∀ n : ℤ, |h n| ≤ M * (τ + |(n : ℝ)| / τ) + 2) (z : ℝ) :
    |interp h z| ≤ M * (τ + (|z| + 1) / τ) + 2 := by
  have f1 := Int.floor_le z
  have f2 := Int.lt_floor_add_one z
  have at_ : ∀ n : ℤ, |(n : ℝ)| ≤ |z| + 1 → |h n| ≤ M * (τ + (|z| + 1) / τ) + 2 := by
    intro n hn
    refine (hb n).trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hn τ0.le)) M0) le_rfl)
  have z1 := le_abs_self z
  have z2 := neg_abs_le z
  have a := abs_le.1 (at_ ⌊z⌋ (abs_le.2 ⟨by linarith, by linarith⟩))
  have b := abs_le.1 (at_ (⌊z⌋ + 1) (abs_le.2
    ⟨by push_cast; linarith, by push_cast; linarith⟩))
  have t0 : 0 ≤ z - ⌊z⌋ := by linarith
  have t1 : 0 ≤ 1 - (z - ⌊z⌋) := by linarith
  have e : interp h z = (1 - (z - ⌊z⌋)) * h ⌊z⌋ + (z - ⌊z⌋) * h (⌊z⌋ + 1) := by
    unfold interp
    ring
  set B := M * (τ + (|z| + 1) / τ) + 2 with hB
  have l1 := mul_le_mul_of_nonneg_left a.1 t1
  have l2 := mul_le_mul_of_nonneg_left b.1 t0
  have u1 := mul_le_mul_of_nonneg_left a.2 t1
  have u2 := mul_le_mul_of_nonneg_left b.2 t0
  rw [e, abs_le]
  constructor <;> linarith

theorem interp_near {h : ℤ → ℝ} (hs : ∀ n : ℤ, |h (n + 1) - h n| ≤ 1) (z : ℝ) :
    |interp h z - h ⌊z⌋| ≤ 1 := by
  have f1 := Int.floor_le z
  have f2 := Int.lt_floor_add_one z
  have e : interp h z - h ⌊z⌋ = (z - ⌊z⌋) * (h (⌊z⌋ + 1) - h ⌊z⌋) := by
    unfold interp
    ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ z - ⌊z⌋)]
  exact mul_le_one₀ (by linarith) (abs_nonneg _) (hs _)

set_option maxHeartbeats 6000000 in
/-- **TASEP is tight at one time.** -/
theorem tightAt_tasep : TightAt Bridge.tasep := by
  intro η a ha A hA h₀ _ t ht
  have := isProbabilityMeasure_clockLaw ℤ
  set κ : ℝ := (2 * t) ^ (1 / 3 : ℝ) with hκ
  have κ0 : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  set q : ℝ → ℝ := fun T => (T / 2) ^ (1 / 3 : ℝ) with hq
  have qlim : Tendsto q atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_id.atTop_div_const (by norm_num))
  set τ : ℝ → ℝ := fun T => κ * q T with hτ
  have τlim : Tendsto τ atTop atTop := qlim.const_mul_atTop κ0
  set A1 : ℝ := max A 0 * (1 / κ + κ) with hA1
  have A10 : 0 ≤ A1 := mul_nonneg (le_max_right _ _) (by positivity)
  -- the scales
  have scales : ∀ T : ℝ, 0 < T → 0 < q T ∧ (T / 2) ^ (2 / 3 : ℝ) = q T ^ 2 ∧
      (T / 2) ^ (-(1 / 3 : ℝ)) = (q T)⁻¹ ∧ τ T ^ 3 = t * T / drift Bridge.tasep := by
    intro T T0
    have h2 : 0 ≤ T / 2 := by linarith
    refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_, ?_, ?_⟩
    · simp only [hq]
      rw [← Real.rpow_mul_natCast h2]
      norm_num
    · simp only [hq]
      rw [Real.rpow_neg h2]
    · have e : τ T = (t * T) ^ (1 / 3 : ℝ) := by
        simp only [hτ, hκ, hq]
        rw [← Real.mul_rpow (by positivity) h2]
        congr 1
        ring
      rw [e, ← Real.rpow_mul_natCast (mul_nonneg ht.le T0.le), Bridge.drift_tasep, div_one]
      norm_num
  -- the data
  have dat : ∀ᶠ T in atTop, ∀ x : ℤ,
      |(heightAt (a T) (η T, 0) x : ℝ)| ≤ A1 * (τ T + |(x : ℝ)| / τ T) := by
    filter_upwards [hA, eventually_gt_atTop (0 : ℝ)] with T h T0 x
    obtain ⟨q0, e2, e1, -⟩ := scales T T0
    have hx := h (x / (2 * q T ^ 2))
    have arg : 2 * ((x : ℝ) / (2 * q T ^ 2)) * q T ^ 2 = x := by
      field_simp
    unfold rescale at hx
    rw [e1, e2, arg, interp_int, sub_zero, abs_mul, abs_inv, abs_of_pos q0] at hx
    have eh : heightAt (a T) (η T, 0) x = heightOf (η T) (a T) x := by
      unfold heightAt
      simp
    rw [eh]
    rw [inv_mul_le_iff₀ q0] at hx
    refine hx.trans ?_
    have ax : |(x : ℝ) / (2 * q T ^ 2)| = |(x : ℝ)| / (2 * q T ^ 2) := by
      rw [abs_div, abs_of_pos (show 0 < 2 * q T ^ 2 by positivity)]
    have A' : A ≤ max A 0 := le_max_left _ _
    have Am : 0 ≤ max A 0 := le_max_right _ _
    have n1 : 0 ≤ 1 + |(x : ℝ) / (2 * q T ^ 2)| := by positivity
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right A' n1) q0.le).trans ?_
    have e : q T * (max A 0 * (1 + |(x : ℝ) / (2 * q T ^ 2)|))
        = max A 0 * (1 / κ) * τ T + max A 0 * (κ / 2) * (|(x : ℝ)| / τ T) := by
      rw [ax]
      simp only [hτ]
      have := q0.ne'
      have := κ0.ne'
      field_simp
    have τ0 : 0 < τ T := mul_pos κ0 q0
    have n2 : 0 ≤ |(x : ℝ)| / τ T := div_nonneg (abs_nonneg _) τ0.le
    have c1 : max A 0 * (1 / κ) ≤ A1 := by
      rw [hA1]
      exact mul_le_mul_of_nonneg_left (by linarith) Am
    have c2 : max A 0 * (κ / 2) ≤ A1 := by
      rw [hA1]
      refine mul_le_mul_of_nonneg_left ?_ Am
      have : 0 ≤ 1 / κ := by positivity
      linarith
    rw [e, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right c1 τ0.le) (mul_le_mul_of_nonneg_right c2 n2)
  -- the profile
  set H : ℝ → Marks ℤ → ℤ → ℤ := fun T ω x =>
    heightAt (a T) (full jumpOne (τ T ^ 3) ω (η T)) x with hH
  set h : ℝ → Marks ℤ → ℤ → ℝ := fun T ω x => (H T ω x : ℝ) - 2 * ⌊t * T / 4⌋ with hh
  have form : ∀ T : ℝ, 0 < T → ∀ (ω : Marks ℤ) (X : ℝ),
      prof T (restart Bridge.tasep T t ω (η T) (a T)) X
        = (q T)⁻¹ * interp (h T ω) (2 * X * q T ^ 2) := by
    intro T T0 ω X
    obtain ⟨-, e2, e1, e3⟩ := scales T T0
    change rescale T 0 _ X = _
    unfold rescale
    rw [e1, e2, sub_zero]
    congr 2
    funext x
    simp only [hh, hH, e3]
    have shift : ∀ (ζ : Config) (b n x : ℤ), heightOf ζ (b - 2 * n) x = heightOf ζ b x - 2 * n := by
      intro ζ b n x
      unfold heightOf
      split_ifs <;> ring
    have key : heightOf (restart Bridge.tasep T t ω (η T) (a T)).1
        (restart Bridge.tasep T t ω (η T) (a T)).2 x
        = heightAt (a T) (full jumpOne (t * T / drift Bridge.tasep) ω (η T)) x
          - 2 * ⌊t * T / 4⌋ := by
      unfold restart heightAt
      exact shift _ _ _ _
    rw [key]
    push_cast
    ring
  have steps : ∀ T ω (n : ℤ), |h T ω (n + 1) - h T ω n| ≤ 1 := by
    intro T ω n
    have e : h T ω (n + 1) - h T ω n
        = (stepOf ((full jumpOne (τ T ^ 3) ω (η T)).1 n) : ℝ) := by
      simp only [hh, hH]
      rw [heightAt_succ]
      push_cast
      ring
    rw [e]
    unfold stepOf
    split_ifs <;> norm_num
  have fl : ∀ T : ℝ, |(2 : ℝ) * ⌊t * T / 4⌋ - t * T / 2| ≤ 2 := by
    intro T
    have f1 := Int.floor_le (t * T / 4)
    have f2 := Int.lt_floor_add_one (t * T / 4)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have cube : ∀ T : ℝ, 0 < T → τ T ^ 3 = t * T := fun T T0 => by
    rw [(scales T T0).2.2.2, Bridge.drift_tasep, div_one]
  constructor
  · -- the modulus
    intro K e ε he hε
    set L : ℝ := (2 * |K| + 2) / κ ^ 2 with hL
    have L0 : 0 < L := div_pos (by positivity) (pow_pos κ0 2)
    set e1 : ℝ := e / (2 * κ) with he1
    have e10 : 0 < e1 := div_pos he (by positivity)
    obtain ⟨δ1, δ10, hmod⟩ := height_modulus A10 hε L0 e10
    set δ : ℝ := δ1 * κ ^ 2 / 4 with hδ
    have δ0 : 0 < δ := by positivity
    refine ⟨δ, δ0, ?_⟩
    filter_upwards [dat, τlim.eventually hmod, eventually_gt_atTop (0 : ℝ),
      qlim.eventually_ge_atTop 1, qlim.eventually_ge_atTop (4 / e),
      qlim.eventually_ge_atTop (2 / (δ1 * κ ^ 2))] with T d m T0 q1 qe qd
    obtain ⟨q0, -, -, -⟩ := scales T T0
    have τ0 : 0 < τ T := mul_pos κ0 q0
    have mm := m (η T) (a T) (ha T) d
    refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans (measure_mono fun ω hω => ?_) mm)
    intro good
    obtain ⟨-, X, hX, Y, hY, hXY, big⟩ := hω
    rw [form T T0, form T T0] at big
    set zx : ℝ := 2 * X * q T ^ 2 with hzx
    set zy : ℝ := 2 * Y * q T ^ 2 with hzy
    have q2 : 1 ≤ q T ^ 2 := one_le_pow₀ q1
    have τ2 : τ T ^ 2 = κ ^ 2 * q T ^ 2 := by
      simp only [hτ]
      ring
    have window : L * τ T ^ 2 = (2 * |K| + 2) * q T ^ 2 := by
      rw [τ2, hL]
      have := κ0.ne'
      field_simp
    have site : ∀ Z : ℝ, Z ∈ Icc (-K) K →
        |((⌊2 * Z * q T ^ 2⌋ : ℤ) : ℝ)| ≤ L * τ T ^ 2 := by
      intro Z hZ
      have f1 := Int.floor_le (2 * Z * q T ^ 2)
      have f2 := Int.lt_floor_add_one (2 * Z * q T ^ 2)
      have Za : |Z| ≤ |K| := by
        refine abs_le.2 ⟨?_, hZ.2.trans (le_abs_self _)⟩
        have := le_abs_self K
        linarith [hZ.1]
      have Zb := abs_le.1 Za
      have m1 := mul_le_mul_of_nonneg_right Zb.1 (sq_nonneg (q T))
      have m2 := mul_le_mul_of_nonneg_right Zb.2 (sq_nonneg (q T))
      rw [window, abs_le]
      constructor <;> linarith
    have near : |((⌊zx⌋ : ℤ) : ℝ) - ⌊zy⌋| ≤ δ1 * τ T ^ 2 := by
      have f1 := Int.floor_le zx
      have f2 := Int.lt_floor_add_one zx
      have f3 := Int.floor_le zy
      have f4 := Int.lt_floor_add_one zy
      have d1 : |zx - zy| ≤ 2 * δ * q T ^ 2 := by
        have e' : zx - zy = 2 * (X - Y) * q T ^ 2 := by
          rw [hzx, hzy]
          ring
        rw [e', abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg (q T))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXY two_pos.le)
          (sq_nonneg _)
      have one : 1 ≤ δ1 * κ ^ 2 * q T ^ 2 / 2 := by
        rw [div_le_iff₀ (mul_pos δ10 (pow_pos κ0 2))] at qd
        have := mul_le_mul_of_nonneg_left (show q T ≤ q T ^ 2 by nlinarith)
          (mul_nonneg δ10.le (sq_nonneg κ))
        linarith
      have e' : 2 * δ * q T ^ 2 = δ1 * κ ^ 2 * q T ^ 2 / 2 := by
        rw [hδ]
        ring
      have d2 := abs_le.1 d1
      rw [τ2, abs_le]
      constructor <;> linarith
    have main := good ⌊zx⌋ ⌊zy⌋ (site X hX) (site Y hY) near
    have eh : h T ω ⌊zy⌋ - h T ω ⌊zx⌋
        = (H T ω ⌊zy⌋ : ℝ) - H T ω ⌊zx⌋ := by
      simp only [hh]
      ring
    have n1 := abs_le.1 (interp_near (steps T ω) zx)
    have n2 := abs_le.1 (interp_near (steps T ω) zy)
    have m' := abs_le.1 (show |h T ω ⌊zy⌋ - h T ω ⌊zx⌋| ≤ e1 * τ T by rw [eh]; exact main)
    have diff : |interp (h T ω) zx - interp (h T ω) zy| ≤ e1 * τ T + 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul, abs_inv, abs_of_pos q0, lt_inv_mul_iff₀ q0] at big
    have e' : e1 * τ T = q T * (e / 2) := by
      simp only [he1, hτ]
      have := κ0.ne'
      field_simp
    have two : 2 ≤ q T * (e / 2) := by
      rw [div_le_iff₀ he] at qe
      linarith
    linarith
  · -- the linear bound
    intro ε hε
    obtain ⟨M, M0, hlin⟩ := height_linear A10 hε
    set M' : ℝ := M * (κ + 2 / κ) + 2 with hM'
    refine ⟨M', ?_⟩
    filter_upwards [dat, τlim.eventually hlin, eventually_gt_atTop (0 : ℝ),
      qlim.eventually_ge_atTop 1] with T d m T0 q1
    obtain ⟨q0, -, -, -⟩ := scales T T0
    have τ0 : 0 < τ T := mul_pos κ0 q0
    have mm := m (η T) (a T) (ha T) d
    refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans (measure_mono fun ω hω => ?_) mm)
    intro good
    refine hω fun X => ?_
    rw [form T T0]
    have hb : ∀ n : ℤ, |h T ω n| ≤ M * (τ T + |(n : ℝ)| / τ T) + 2 := by
      intro n
      have g := abs_le.1 (good n)
      rw [cube T T0] at g
      have f := abs_le.1 (fl T)
      have c := cube T T0
      have g' : |(H T ω n : ℝ) - t * T / 2| ≤ M * (τ T + |(n : ℝ)| / τ T) := by
        simp only [hH]
        rw [cube T T0]
        exact abs_le.2 g
      have g'' := abs_le.1 g'
      simp only [hh]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have main := interp_bound M0 τ0 hb (2 * X * q T ^ 2)
    rw [abs_mul, abs_inv, abs_of_pos q0, inv_mul_le_iff₀ q0]
    refine main.trans ?_
    have az : |2 * X * q T ^ 2| = 2 * |X| * q T ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg (q T))]
    have e' : M * (τ T + (2 * |X| * q T ^ 2 + 1) / τ T)
        = q T * (M * κ + 2 * M / κ * |X|) + M / κ * (1 / q T) := by
      simp only [hτ]
      have := κ0.ne'
      have := q0.ne'
      field_simp
      ring
    have small : M / κ * (1 / q T) ≤ q T * (M / κ) := by
      have a1 : 1 / q T ≤ q T := by
        rw [div_le_iff₀ q0]
        nlinarith
      rw [mul_comm (q T)]
      exact mul_le_mul_of_nonneg_left a1 (div_nonneg M0 κ0.le)
    have total : M * κ + 2 * M / κ * |X| + M / κ + 2 ≤ M' * (1 + |X|) := by
      have X0 := abs_nonneg X
      have m1 : 0 ≤ M * κ := mul_nonneg M0 κ0.le
      have m2 : 0 ≤ M / κ := div_nonneg M0 κ0.le
      have e3 : M' = M * κ + 2 * (M / κ) + 2 := by
        rw [hM']
        ring
      have e4 : 2 * M / κ = 2 * (M / κ) := by ring
      rw [e3, e4]
      have := mul_nonneg m1 X0
      linarith
    have := mul_le_mul_of_nonneg_left total q0.le
    rw [az, e']
    linarith

/-- **The KPZ fixed point exists.** -/
theorem kpzExists : KPZExists := kpzExists_of_tightAt tightAt_tasep

/-- **TASEP converges to the KPZ fixed point**, from every converging sequence of starts. -/
theorem everyStartAt_tasep : EveryStartAt Bridge.tasep :=
  everyStartAt_of_one_time (by rw [Bridge.drift_tasep]; norm_num) everyStartN_one tightAt_tasep

end FiniteRangeExclusion.Tasep
