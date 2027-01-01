/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The functions of Schütz's formula

`F n t x` for `n ∈ ℤ`: `F 0 t` is the Poisson weight of mean `t`, `F (n+1) t x = ∑_{y ≥ x} F n t y`,
and `F n t x - F n t (x+1) = F (n-1) t x`. No contour integrals are used.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology Nat

namespace FiniteRangeExclusion.Tasep

/-- The Poisson weight. -/
noncomputable def pois (t : ℝ) (x : ℤ) : ℝ :=
  if 0 ≤ x then Real.exp (-t) * t ^ x.toNat / x.toNat ! else 0

/-- A bound for `pois` on `|t| ≤ T`. -/
noncomputable def dom (T : ℝ) (x : ℤ) : ℝ :=
  if 0 ≤ x then Real.exp T * T ^ x.toNat / x.toNat ! else 0

noncomputable def tail (f : ℤ → ℝ) (x : ℤ) : ℝ := ∑' k : ℕ, f (x + k)

def diff (f : ℤ → ℝ) (x : ℤ) : ℝ := f x - f (x + 1)

def add2 (f : ℤ → ℝ) (x : ℤ) : ℝ := f x + f (x + 1)

theorem tail_apply (f : ℤ → ℝ) (x : ℤ) : tail f x = ∑' k : ℕ, f (x + k) := rfl

theorem diff_apply (f : ℤ → ℝ) (x : ℤ) : diff f x = f x - f (x + 1) := rfl

/-- Decay to the right faster than every geometric sequence. -/
def Decays (f : ℤ → ℝ) : Prop :=
  ∀ (x : ℤ) (c : ℝ), 0 ≤ c → Summable fun k : ℕ => c ^ k * |f (x + k)|

theorem Decays.summable_abs {f : ℤ → ℝ} (h : Decays f) (x : ℤ) :
    Summable fun k : ℕ => |f (x + k)| := by
  simpa using h x 1 zero_le_one

theorem Decays.summable {f : ℤ → ℝ} (h : Decays f) (x : ℤ) : Summable fun k : ℕ => f (x + k) :=
  (h.summable_abs x).of_abs

theorem decays_dom {T : ℝ} (hT : 0 ≤ T) : Decays (dom T) := by
  intro x c hc
  have hdom : ∀ y, 0 ≤ dom T y := by
    intro y
    unfold dom
    split_ifs
    · positivity
    · exact le_rfl
  set N : ℕ := (-x).toNat with hN
  set m : ℕ := (x + N).toNat with hm
  have hxN : x + N = m := by omega
  refine (summable_nat_add_iff N).1 ?_
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hc _) (abs_nonneg _))
    (fun k => ?_) ((Real.summable_pow_div_factorial (c * T)).mul_left (c ^ N * Real.exp T * T ^ m))
  have e : x + ((k + N : ℕ) : ℤ) = ((m + k : ℕ) : ℤ) := by push_cast; omega
  rw [abs_of_nonneg (hdom _), e, dom, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  have hf : (k ! : ℝ) ≤ (m + k)! := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_left k m)
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  calc c ^ (k + N) * (Real.exp T * T ^ (m + k) / (m + k)!)
      ≤ c ^ (k + N) * (Real.exp T * T ^ (m + k) / k !) := by gcongr
    _ = c ^ N * Real.exp T * T ^ m * ((c * T) ^ k / k !) := by
        rw [pow_add, pow_add, mul_pow]
        ring

theorem Decays.tail {f : ℤ → ℝ} (h : Decays f) : Decays (tail f) := by
  intro x c hc
  set d : ℝ := max 1 c with hd
  have hd1 : 1 ≤ d := le_max_left _ _
  have hd0 : 0 ≤ d := zero_le_one.trans hd1
  have hs := h x (4 * d) (by positivity)
  set M : ℝ := ∑' m : ℕ, (4 * d) ^ m * |f (x + m)| with hM
  have hM0 : 0 ≤ M := tsum_nonneg fun m => by positivity
  have hterm : ∀ k j : ℕ,
      c ^ k * |f (x + k + j)| ≤ M * (1 / 4) ^ k * (1 / 4) ^ j := by
    intro k j
    have h1 : (4 * d) ^ (k + j) * |f (x + (k + j : ℕ))| ≤ M :=
      hs.le_tsum (k + j) fun i _ => by positivity
    have e : x + ((k + j : ℕ) : ℤ) = x + k + j := by push_cast; ring
    rw [e] at h1
    have h2 : c ^ k ≤ d ^ (k + j) :=
      (pow_le_pow_left₀ hc (le_max_right _ _) k).trans (pow_le_pow_right₀ hd1 (Nat.le_add_right _ _))
    have h3 : M * (1 / 4) ^ k * (1 / 4) ^ j = M / 4 ^ (k + j) := by
      rw [mul_assoc, ← pow_add, one_div_pow, mul_one_div]
    rw [h3, le_div_iff₀ (by positivity)]
    calc c ^ k * |f (x + k + j)| * 4 ^ (k + j)
        ≤ d ^ (k + j) * |f (x + k + j)| * 4 ^ (k + j) := by gcongr
      _ = (4 * d) ^ (k + j) * |f (x + k + j)| := by rw [mul_pow]; ring
      _ ≤ M := h1
  have hgeo : Summable fun j : ℕ => (1 / 4 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hc _) (abs_nonneg _))
    (fun k => ?_) ((hgeo.mul_left M).mul_right (∑' j : ℕ, (1 / 4 : ℝ) ^ j))
  have h1 : |FiniteRangeExclusion.Tasep.tail f (x + k)| ≤ ∑' j : ℕ, |f (x + k + j)| := by
    rw [tail_apply]
    have := norm_tsum_le_tsum_norm (f := fun j : ℕ => f (x + k + j))
      (by simpa only [Real.norm_eq_abs] using h.summable_abs (x + k))
    simpa only [Real.norm_eq_abs] using this
  refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hc k)).trans ?_
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ((h.summable_abs (x + k)).mul_left _).tsum_le_tsum (hterm k) (hgeo.mul_left _)

theorem Decays.comp_add_one {f : ℤ → ℝ} (h : Decays f) : Decays fun x => f (x + 1) := by
  intro x c hc
  refine (h (x + 1) c hc).congr fun k => ?_
  rw [add_right_comm]

theorem Decays.add2 {f : ℤ → ℝ} (h : Decays f) : Decays (add2 f) := by
  intro x c hc
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hc _) (abs_nonneg _))
    (fun k => ?_) ((h x c hc).add (h.comp_add_one x c hc))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hc _)

/-- A family `g t` with a decaying bound `b T` on `|t| ≤ T` and with the derivative of the
Poisson weights. -/
structure Good (g b : ℝ → ℤ → ℝ) : Prop where
  bound : ∀ T t : ℝ, |t| ≤ T → ∀ x, |g t x| ≤ b T x
  decays : ∀ T, 0 ≤ T → Decays (b T)
  deriv : ∀ (t : ℝ) (x : ℤ), HasDerivAt (fun s => g s x) (g t (x - 1) - g t x) t

theorem good_pois : Good pois dom := by
  refine ⟨fun T t ht x => ?_, fun T hT => decays_dom hT, fun t x => ?_⟩
  · unfold pois dom
    split_ifs with h
    · rw [abs_div, abs_mul, abs_pow, Real.abs_exp, Nat.abs_cast]
      have hT : 0 ≤ T := (abs_nonneg _).trans ht
      gcongr
      exact (neg_le_abs t).trans ht
    · simp
  · rcases lt_trichotomy x 0 with h | rfl | h
    · have h1 : ¬ 0 ≤ x := not_le.2 h
      have h2 : ¬ 0 ≤ x - 1 := by omega
      simp only [pois, if_neg h1, if_neg h2, sub_zero]
      exact hasDerivAt_const _ _
    · have h2 : ¬ (0 : ℤ) ≤ 0 - 1 := by omega
      simp only [pois, le_refl, if_true, if_neg h2, Int.toNat_zero, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_sub]
      simpa using (hasDerivAt_neg t).exp
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = (m + 1 : ℕ) := ⟨x.toNat - 1, by omega⟩
      have e : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      simp only [pois, e, Int.natCast_nonneg, if_true, Int.toNat_natCast]
      have hd := ((hasDerivAt_neg t).exp.mul (hasDerivAt_pow (m + 1) t)).div_const
        (((m + 1)! : ℕ) : ℝ)
      refine hd.congr_deriv ?_
      have hm : ((m ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

theorem Good.diff {g b : ℝ → ℤ → ℝ} (h : Good g b) :
    Good (fun t => diff (g t)) (fun T => FiniteRangeExclusion.Tasep.add2 (b T)) := by
  refine ⟨fun T t ht x => ?_, fun T hT => (h.decays T hT).add2, fun t x => ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (h.bound T t ht _) (h.bound T t ht _))
  · have := (h.deriv t x).sub (h.deriv t (x + 1))
    refine this.congr_deriv ?_
    unfold FiniteRangeExclusion.Tasep.diff
    rw [add_sub_cancel_right, sub_add_cancel]

theorem Good.tail {g b : ℝ → ℤ → ℝ} (h : Good g b) :
    Good (fun t => tail (g t)) (fun T => FiniteRangeExclusion.Tasep.tail (b T)) := by
  have hb0 : ∀ T t : ℝ, |t| ≤ T → ∀ x, 0 ≤ b T x := fun T t ht x =>
    (abs_nonneg _).trans (h.bound T t ht x)
  have hg : ∀ (t : ℝ) (x : ℤ), Summable fun k : ℕ => g t (x + k) := by
    intro t x
    refine (Summable.of_abs ?_)
    exact Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => h.bound |t| t le_rfl _)
      ((h.decays |t| (abs_nonneg t)).summable x)
  refine ⟨fun T t ht x => ?_, fun T hT => (h.decays T hT).tail, fun t x => ?_⟩
  · have hT : 0 ≤ T := (abs_nonneg _).trans ht
    change |∑' k : ℕ, g t (x + k)| ≤ ∑' k : ℕ, b T (x + k)
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded ((h.decays T hT).summable x).hasSum
      fun k => (Real.norm_eq_abs _).le.trans (h.bound T t ht _)
  · set T : ℝ := |t| + 1 with hT
    have hT0 : 0 ≤ T := by positivity
    have hu := ((h.decays T hT0).summable (x - 1)).add ((h.decays T hT0).summable x)
    have htI : t ∈ Set.Ioo (-T) T := by
      have h1 := le_abs_self t
      have h2 := neg_le_abs t
      exact ⟨by linarith, by linarith⟩
    have key := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-T) T) (y₀ := t) (y := t)
      (g := fun (k : ℕ) (s : ℝ) => g s (x + k))
      (g' := fun (k : ℕ) (s : ℝ) => g s (x - 1 + k) - g s (x + k)) hu isOpen_Ioo
      isPreconnected_Ioo
      (fun k s _ => by
        have e : x + (k : ℤ) - 1 = x - 1 + k := by ring
        simpa only [e] using h.deriv s (x + k))
      (fun k s hs => by
        have hs' : |s| ≤ T := (abs_lt.2 hs).le
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (h.bound T s hs' _) (h.bound T s hs' _)))
      htI (hg t x) htI
    refine key.congr_deriv ?_
    exact (hg t (x - 1)).tsum_sub (hg t x)

/-- The functions of Schütz's formula. -/
noncomputable def F (n : ℤ) (t : ℝ) : ℤ → ℝ :=
  match n with
  | Int.ofNat m => tail^[m] (pois t)
  | Int.negSucc m => diff^[m + 1] (pois t)

noncomputable def B (n : ℤ) (T : ℝ) : ℤ → ℝ :=
  match n with
  | Int.ofNat m => tail^[m] (dom T)
  | Int.negSucc m => add2^[m + 1] (dom T)

theorem good_tail_iterate (m : ℕ) :
    Good (fun t => tail^[m] (pois t)) (fun T => tail^[m] (dom T)) := by
  induction m with
  | zero => exact good_pois
  | succ m ih =>
    simp only [Function.iterate_succ', Function.comp_apply]
    exact ih.tail

theorem good_diff_iterate (m : ℕ) :
    Good (fun t => diff^[m] (pois t)) (fun T => add2^[m] (dom T)) := by
  induction m with
  | zero => exact good_pois
  | succ m ih =>
    simp only [Function.iterate_succ', Function.comp_apply]
    exact ih.diff

theorem good_F (n : ℤ) : Good (F n) (B n) := by
  cases n with
  | ofNat m => exact good_tail_iterate m
  | negSucc m => exact good_diff_iterate (m + 1)

theorem hasDerivAt_F (n : ℤ) (t : ℝ) (x : ℤ) :
    HasDerivAt (fun s => F n s x) (F n t (x - 1) - F n t x) t :=
  (good_F n).deriv t x

theorem summable_F (n : ℤ) (t : ℝ) (x : ℤ) : Summable fun k : ℕ => F n t (x + k) :=
  Summable.of_abs <| Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun _ => (good_F n).bound |t| t le_rfl _) (((good_F n).decays |t| (abs_nonneg t)).summable x)

theorem F_sub_F (n : ℤ) (t : ℝ) (x : ℤ) : F n t x - F n t (x + 1) = F (n - 1) t x := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m =>
      have e : (Int.ofNat (m + 1)) - 1 = Int.ofNat m := by
        simp only [Int.ofNat_eq_natCast]
        push_cast
        ring
      rw [e]
      have hs : Summable fun k : ℕ => F (Int.ofNat m) t (x + k) := summable_F _ t x
      change tail^[m + 1] (pois t) x - tail^[m + 1] (pois t) (x + 1) = tail^[m] (pois t) x
      change Summable fun k : ℕ => tail^[m] (pois t) (x + k) at hs
      simp only [Function.iterate_succ', Function.comp_apply]
      rw [tail_apply, tail_apply, hs.tsum_eq_zero_add]
      have : ∀ k : ℕ, x + ((k + 1 : ℕ) : ℤ) = x + 1 + k := fun k => by push_cast; ring
      simp only [this, Nat.cast_zero, add_zero, add_sub_cancel_right]
  | negSucc m =>
    have e : Int.negSucc m - 1 = Int.negSucc (m + 1) := by
      simp only [Int.negSucc_eq]
      push_cast
      ring
    rw [e]
    change diff^[m + 1] (pois t) x - diff^[m + 1] (pois t) (x + 1) = diff^[m + 2] (pois t) x
    rw [Function.iterate_succ' diff (m + 1)]
    rfl

theorem diff_iterate_eq_zero (t : ℝ) (m : ℕ) (x : ℤ) (h : x + m < 0) : diff^[m] (pois t) x = 0 := by
  induction m generalizing x with
  | zero =>
    have : ¬ 0 ≤ x := by omega
    simp [pois, this]
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    rw [diff_apply, ih x (by omega), ih (x + 1) (by omega), sub_zero]

theorem F_eq_zero_of_lt {n : ℤ} (hn : n ≤ 0) (t : ℝ) {x : ℤ} (hx : x < n) : F n t x = 0 := by
  cases n with
  | ofNat m =>
    have hm : m = 0 := by simp only [Int.ofNat_eq_natCast] at hn; omega
    subst hm
    have : ¬ 0 ≤ x := by simp only [Int.ofNat_eq_natCast] at hx; omega
    change pois t x = 0
    simp [pois, this]
  | negSucc m =>
    exact diff_iterate_eq_zero t (m + 1) x (by rw [Int.negSucc_eq] at hx; omega)

theorem pois_zero_of_ne {x : ℤ} (hx : x ≠ 0) : pois 0 x = 0 := by
  unfold pois
  split_ifs with h
  · have : x.toNat ≠ 0 := by omega
    simp [zero_pow this]
  · rfl

theorem F_zero_of_pos (n : ℤ) {x : ℤ} (hx : 0 < x) : F n 0 x = 0 := by
  have htail : ∀ (m : ℕ) (x : ℤ), 0 < x → tail^[m] (pois 0) x = 0 := by
    intro m
    induction m with
    | zero => exact fun x hx => pois_zero_of_ne hx.ne'
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ', Function.comp_apply]
      have : ∀ k : ℕ, tail^[m] (pois 0) (x + k) = 0 := fun k => ih _ (by omega)
      rw [tail_apply]
      simp only [this, tsum_zero]
  have hdiff : ∀ (m : ℕ) (x : ℤ), 0 < x → diff^[m] (pois 0) x = 0 := by
    intro m
    induction m with
    | zero => exact fun x hx => pois_zero_of_ne hx.ne'
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ', Function.comp_apply]
      rw [diff_apply, ih x hx, ih (x + 1) (by omega), sub_zero]
  cases n with
  | ofNat m => exact htail m x hx
  | negSucc m => exact hdiff (m + 1) x hx

theorem F_zero_zero : F 0 0 0 = 1 := by
  change pois 0 0 = 1
  simp [pois]

end FiniteRangeExclusion.Tasep
