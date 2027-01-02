/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Scale

/-!
# The lower tail of the last passage value from the boundary near one point

`weight_lower_tail_window`: for any boundary path which, near the column `i0`, stays at most `D`
above the line `i / w + j / (1 - w) = const` through `(i0, j0)`, the zero-boundary value at
`(i0 + k₁, j0 + k₂)` is rarely smaller than `k₁ / w + k₂ / (1 - w)` by more than the errors.
Nothing is assumed about the path elsewhere.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

/-- The line `i / w + j / (1 - w) = C` up to the column `P`, horizontal afterwards. -/
noncomputable def linePath (w C : ℝ) (P i : ℕ) : ℕ := ⌊(C - (min i P : ℕ) / w) * (1 - w)⌋₊

theorem antitone_linePath {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (C : ℝ) (P : ℕ) :
    Antitone (linePath w C P) := fun i j h => by
  refine Nat.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (sub_nonneg.2 hw1))
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right P h) hw

theorem lppB_zero_nonneg {b : ℕ → ℕ} (hb : Antitone b) {ω : ℕ → ℕ → ℝ} (hω : ∀ a c, 0 ≤ ω a c) :
    ∀ i j, 0 ≤ lppB b (fun _ _ => 0) ω i j := by
  intro i
  induction i with
  | zero => intro j; rw [lppB_zero]
  | succ i ih =>
    intro j
    induction j with
    | zero => rw [lppB_bottom]
    | succ j ih' =>
      rw [lppB]
      split_ifs
      · exact le_rfl
      · exact add_nonneg ((ih (j + 1)).trans (le_max_left _ _)) (hω i j)

/-- **A smaller region has a smaller value.** -/
theorem lppB_shift_le {b b' : ℕ → ℕ} (hb : Antitone b) {ω : ℕ → ℕ → ℝ}
    (hω : ∀ a c, 0 ≤ ω a c) (i1 j1 : ℕ) {M : ℕ} (le : ∀ i ≤ M, b (i1 + i) ≤ j1 + b' i) :
    ∀ i ≤ M, ∀ j, lppB b' (fun _ _ => 0) (fun a c => ω (i1 + a) (j1 + c)) i j
      ≤ lppB b (fun _ _ => 0) ω (i1 + i) (j1 + j) := by
  intro i
  induction i with
  | zero =>
    intro _ j
    rw [lppB_zero]
    exact lppB_zero_nonneg hb hω _ _
  | succ i ih =>
    intro hi j
    induction j with
    | zero =>
      rw [lppB_bottom]
      exact lppB_zero_nonneg hb hω _ _
    | succ j ih' =>
      rw [lppB]
      split_ifs with c
      · exact lppB_zero_nonneg hb hω _ _
      have c' : ¬ j1 + j + 1 ≤ b (i1 + i) := by
        have := le i (by omega)
        omega
      have e : lppB b (fun _ _ => 0) ω (i1 + (i + 1)) (j1 + (j + 1))
          = max (lppB b (fun _ _ => 0) ω (i1 + i) (j1 + j + 1))
              (lppB b (fun _ _ => 0) ω (i1 + i + 1) (j1 + j)) + ω (i1 + i) (j1 + j) := by
        rw [show i1 + (i + 1) = (i1 + i) + 1 from rfl, show j1 + (j + 1) = (j1 + j) + 1 from rfl,
          lppB, if_neg c']
      rw [e]
      exact add_le_add (max_le_max (ih (by omega) (j + 1)) ih') le_rfl

set_option maxHeartbeats 1600000 in
/-- The lower tail from a line. -/
theorem weight_lower_tail_line {M N h : ℕ} {T e s x θ w D : ℝ} (hT : 16 ≤ T) (hs : 0 ≤ s)
    (he : 1 / T ≤ e) (he8 : e ≤ 1 / 8) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 8) (hx : 0 ≤ x)
    (hw1 : 31 / 64 ≤ w) (hw2 : w ≤ 33 / 64) (hbox : (M : ℝ) + N ≤ T ^ 3) (D0 : 0 ≤ D)
    (hD : D ≤ h) (h16 : 16 ≤ h) (hM : 3 * h ≤ M) (hN : 5 * h ≤ N)
    (gain : e * |((M : ℝ) - 2 * h) / w ^ 2 - (N - 2 * h) / (1 - w) ^ 2|
        + 64 * e ^ 2 * (M + N) + 2 * (s * T) + 30 * (1 / T) * h + 2 * x ≤ 2 * e * h) :
    weightLaw M N {ω | lppB (linePath w (2 * h / (1 - w) + 2 * h / w + D) (3 * h))
          (fun _ _ => 0) (wext ω) M N
        < ((M : ℝ) - 2 * h) / w + (N - 2 * h) / (1 - w) - D - 3 - s * T - 40 * (1 / T) * h
          - 2 * x}
      ≤ ENNReal.ofReal (Real.exp (-s) + 2 * Real.exp (22 - s)
          + 18 * Real.exp (-(θ * x) / 2 + 16 * (3 * h : ℕ) * θ ^ 2)) := by
  have w0 : 0 < w := by linarith
  have v0 : 0 < 1 - w := by linarith
  have hr : (16 : ℝ) ≤ h := by exact_mod_cast h16
  have e0 : 0 ≤ e := le_trans (by positivity) he
  set C : ℝ := 2 * h / (1 - w) + 2 * h / w + D with hC
  -- numerical bounds
  have r1 : 60 / 64 ≤ (1 - w) / w := by
    rw [le_div_iff₀ w0]
    linarith
  have r2 : (1 - w) / w ≤ 69 / 64 := by
    rw [div_le_iff₀ w0]
    linarith
  have r3 : w / (1 - w) ≤ 69 / 64 := by
    rw [div_le_iff₀ v0]
    linarith
  have r4 : 60 / 64 ≤ w / (1 - w) := by
    rw [le_div_iff₀ v0]
    linarith
  have h0' : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have C1 : C * (1 - w) = 2 * h + 2 * h * ((1 - w) / w) + D * (1 - w) := by
    rw [hC]
    field_simp
  have Cw : C * w = 2 * h * (w / (1 - w)) + 2 * h + D * w := by
    rw [hC]
    field_simp
  have Dv : D * (1 - w) ≤ h * (33 / 64) :=
    mul_le_mul hD (by linarith) v0.le h0'
  have Dv0 : 0 ≤ D * (1 - w) := mul_nonneg D0 v0.le
  have Dw0 : 0 ≤ D * w := mul_nonneg D0 w0.le
  have m1 := mul_le_mul_of_nonneg_left r1 h0'
  have m2 := mul_le_mul_of_nonneg_left r2 h0'
  have m4 := mul_le_mul_of_nonneg_left r4 h0'
  have Cup : C + 3 ≤ 10 * h := by
    have a : 2 * (h : ℝ) / (1 - w) ≤ 2 * h * (64 / 31) := by
      rw [div_le_iff₀ v0]
      have := mul_le_mul_of_nonneg_left (show 31 / 64 ≤ 1 - w by linarith)
        (show (0 : ℝ) ≤ 2 * h * (64 / 31) by positivity)
      linarith
    have b : 2 * (h : ℝ) / w ≤ 2 * h * (64 / 31) := by
      rw [div_le_iff₀ w0]
      have := mul_le_mul_of_nonneg_left hw1 (show (0 : ℝ) ≤ 2 * h * (64 / 31) by positivity)
      linarith
    rw [hC]
    linarith
  have C0 : 0 ≤ C + 3 := by
    have : 0 ≤ C := by
      rw [hC]
      have := div_nonneg (show (0 : ℝ) ≤ 2 * h by positivity) v0.le
      have := div_nonneg (show (0 : ℝ) ≤ 2 * h by positivity) w0.le
      linarith
    linarith
  have hb := antitone_linePath w0.le (by linarith : w ≤ 1) C (3 * h)
  have val : ∀ i : ℕ, i ≤ 3 * h → ((linePath w C (3 * h) i : ℕ) : ℝ) ≤ (C - i / w) * (1 - w) := by
    intro i hi
    unfold linePath
    rw [min_eq_left hi]
    refine Nat.floor_le (mul_nonneg (sub_nonneg.2 ?_) v0.le)
    rw [div_le_iff₀ w0]
    have : (i : ℝ) ≤ 3 * h := by exact_mod_cast hi
    linarith
  have val' : ∀ i : ℕ, i ≤ 3 * h → ((linePath w C (3 * h) i : ℕ) : ℝ)
      ≤ C * (1 - w) - i * ((1 - w) / w) := fun i hi => by
    refine (val i hi).trans_eq ?_
    ring
  have hbn : ∀ i, linePath w C (3 * h) i ≤ N := fun i => by
    refine (hb (Nat.zero_le i)).trans ?_
    have a := val' 0 (Nat.zero_le _)
    rw [Nat.cast_zero, zero_mul, sub_zero, C1] at a
    have : ((linePath w C (3 * h) 0 : ℕ) : ℝ) ≤ ((5 * h : ℕ) : ℝ) := by
      push_cast
      linarith
    exact (Nat.cast_le.1 this).trans hN
  have far0 : 3 * h ≤ linePath w C (3 * h) 0 := by
    unfold linePath
    refine Nat.le_floor ?_
    rw [Nat.zero_min, Nat.cast_zero, zero_div, sub_zero, C1]
    push_cast
    linarith
  set Δ : ℝ := ((M : ℝ) - 2 * h) / w ^ 2 - (N - 2 * h) / (1 - w) ^ 2 with hΔ
  have i1 : 2 ≤ 1 / w ^ 2 := by
    rw [le_div_iff₀ (pow_pos w0 2)]
    nlinarith
  have i2 : 2 ≤ 1 / (1 - w) ^ 2 := by
    rw [le_div_iff₀ (pow_pos v0 2)]
    nlinarith
  have j1 := mul_le_mul_of_nonneg_left i1 (mul_nonneg e0 h0')
  have j2 := mul_le_mul_of_nonneg_left i2 (mul_nonneg e0 h0')
  have eM : (M : ℝ) / w ^ 2 - N / (1 - w) ^ 2
      = Δ + 2 * h * (1 / w ^ 2) - 2 * h * (1 / (1 - w) ^ 2) := by
    rw [hΔ]
    ring
  have eP : ((3 * h : ℕ) : ℝ) / w ^ 2 = 3 * h * (1 / w ^ 2) := by
    push_cast
    ring
  have eP' : ((3 * h : ℕ) : ℝ) / (1 - w) ^ 2 = 3 * h * (1 / (1 - w) ^ 2) := by
    push_cast
    ring
  have eQ : ((2 * h : ℕ) : ℝ) / w ^ 2 = 2 * h * (1 / w ^ 2) := by
    push_cast
    ring
  have eQ' : ((2 * h : ℕ) : ℝ) / (1 - w) ^ 2 = 2 * h * (1 / (1 - w) ^ 2) := by
    push_cast
    ring
  have ePQ : ((3 * h : ℕ) : ℝ) + ((2 * h : ℕ) : ℝ) = 5 * h := by
    push_cast
    ring
  have d1 := mul_le_mul_of_nonneg_left (le_abs_self Δ) e0
  have d2 := mul_le_mul_of_nonneg_left (neg_le_abs Δ) e0
  have main := weight_lower_tail_scaled (m := M) (n := N) (b := linePath w C (3 * h)) hb hbn
    (T := T) (e := e) (s := s) (x := x) (θ := θ) (C := C + 3) (w₀ := w) (P := 3 * h)
    (Q₁ := 2 * h) (Q₂ := 2 * h) hT hs he he8 hθ hθ1 hx C0 (by linarith) (by linarith) hbox
    (by omega) (by omega) hM (by omega) ?_ ?_ ?_ ?_ ?_
  · refine le_trans (measure_mono fun ω hω => ?_) main
    refine lt_of_lt_of_le hω ?_
    have a : (M : ℝ) / w + N / (1 - w) = (M - 2 * h) / w + (N - 2 * h) / (1 - w)
        + (2 * h / (1 - w) + 2 * h / w) := by ring
    have b : 4 * (1 / T) * (C + 3) ≤ 40 * (1 / T) * h := by
      have := mul_le_mul_of_nonneg_left Cup (show 0 ≤ 4 * (1 / T) by positivity)
      linarith
    have c : 2 * (h : ℝ) / (1 - w) + 2 * h / w = C - D := by
      rw [hC]
      ring
    linarith
  · intro i j _ _ hp iP jP
    rcases Nat.eq_zero_or_pos i with rfl | ipos
    · have := hp.1
      omega
    have le := (hp.2.resolve_left ipos.ne')
    have v := val (i - 1) (by omega)
    have jr : (j : ℝ) ≤ (C - ((i - 1 : ℕ) : ℝ) / w) * (1 - w) := le_trans (by exact_mod_cast le) v
    rw [← div_le_iff₀ v0] at jr
    have ci : ((i - 1 : ℕ) : ℝ) = i - 1 := by
      rw [Nat.cast_sub ipos]
      simp
    rw [ci] at jr
    have e1 : (i : ℝ) / w = (i - 1) / w + 1 / w := by ring
    have e2 : 1 / w ≤ 3 := by
      rw [div_le_iff₀ w0]
      linarith
    linarith
  · intro i j _ _ hp iP
    have ipos : 0 < i := by omega
    have le := (hp.2.resolve_left ipos.ne').trans
      (hb (show 3 * h - 1 ≤ i - 1 by omega))
    have v := val' (3 * h - 1) (by omega)
    have c : ((3 * h - 1 : ℕ) : ℝ) = 3 * h - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [c, C1] at v
    have : (j : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by
      refine le_trans (by exact_mod_cast le) (v.trans ?_)
      push_cast
      linarith
    exact_mod_cast this
  · intro i j _ _ hp jP
    by_contra con
    have ipos : 0 < i := by omega
    have le := (hp.2.resolve_left ipos.ne').trans (hb (show 2 * h ≤ i - 1 by omega))
    have v := val' (2 * h) (by omega)
    rw [C1] at v
    have : (j : ℝ) < ((3 * h : ℕ) : ℝ) := by
      refine lt_of_le_of_lt (by exact_mod_cast le) (lt_of_le_of_lt v ?_)
      push_cast
      linarith
    have : j < 3 * h := by exact_mod_cast this
    omega
  · rw [eM, eP, eQ', ePQ]
    linarith
  · rw [show (N : ℝ) / (1 - w) ^ 2 - M / w ^ 2 = -(M / w ^ 2 - N / (1 - w) ^ 2) by ring, eM,
      eP', eQ, ePQ]
    linarith

set_option maxHeartbeats 1600000 in
/-- **The lower tail from the boundary near one point.** -/
theorem weight_lower_tail_window {b : ℕ → ℕ} (hb : Antitone b) {i0 j0 k₁ k₂ h : ℕ}
    {T e s x θ w D : ℝ} (hT : 16 ≤ T) (hs : 0 ≤ s) (he : 1 / T ≤ e) (he8 : e ≤ 1 / 8)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 8) (hx : 0 ≤ x) (hw1 : 31 / 64 ≤ w) (hw2 : w ≤ 33 / 64)
    (hbox : ((k₁ : ℝ) + 2 * h) + (k₂ + 2 * h) ≤ T ^ 3) (D0 : 0 ≤ D) (hD : D ≤ h) (h16 : 16 ≤ h)
    (hi0 : 2 * h ≤ i0) (hj0 : 2 * h ≤ j0) (hk1 : h ≤ k₁) (hk2 : 3 * h ≤ k₂)
    (path : ∀ i, i0 - 2 * h ≤ i → i ≤ i0 + h →
      (i : ℝ) / w + (b i : ℝ) / (1 - w) ≤ i0 / w + j0 / (1 - w) + D)
    (gain : e * |(k₁ : ℝ) / w ^ 2 - k₂ / (1 - w) ^ 2|
        + 64 * e ^ 2 * ((k₁ + 2 * h) + (k₂ + 2 * h)) + 2 * (s * T) + 30 * (1 / T) * h + 2 * x
      ≤ 2 * e * h) :
    weightLaw (i0 + k₁) (j0 + k₂)
        {ω | lppB b (fun _ _ => 0) (wext ω) (i0 + k₁) (j0 + k₂)
          < k₁ / w + k₂ / (1 - w) - D - 3 - s * T - 40 * (1 / T) * h - 2 * x}
      ≤ ENNReal.ofReal (Real.exp (-s) + 2 * Real.exp (22 - s)
          + 18 * Real.exp (-(θ * x) / 2 + 16 * (3 * h : ℕ) * θ ^ 2)) := by
  have w0 : 0 < w := by linarith
  have v0 : 0 < 1 - w := by linarith
  set C : ℝ := 2 * h / (1 - w) + 2 * h / w + D with hC
  set M := k₁ + 2 * h with hM
  set N := k₂ + 2 * h with hN
  set i1 := i0 - 2 * h with hi1
  set j1 := j0 - 2 * h with hj1
  have em : i1 + M = i0 + k₁ := by omega
  have en : j1 + N = j0 + k₂ := by omega
  set ι : Fin M × Fin N → Fin (i0 + k₁) × Fin (j0 + k₂) :=
    fun c => (⟨i1 + c.1, by omega⟩, ⟨j1 + c.2, by omega⟩) with hι
  have inj : Function.Injective ι := by
    intro a c h
    simp only [hι, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have mp := measurePreserving_restrict_weights ι inj
  have eM : (M : ℝ) - 2 * h = k₁ := by simp [hM]
  have eN : (N : ℝ) - 2 * h = k₂ := by simp [hN]
  have eM' : (M : ℝ) = k₁ + 2 * h := by simp [hM]
  have eN' : (N : ℝ) = k₂ + 2 * h := by simp [hN]
  have main := weight_lower_tail_line (M := M) (N := N) (h := h) (T := T) (e := e)
    (s := s) (x := x) (θ := θ) (w := w) (D := D) hT hs he he8 hθ hθ1 hx hw1 hw2
    (by rw [eM', eN']; exact hbox) D0 hD h16 (by omega) (by omega)
    (by rw [eM, eN, eM', eN']; exact gain)
  rw [eM, eN, ← hC] at main
  set V : ℝ := k₁ / w + k₂ / (1 - w) - D - 3 - s * T - 40 * (1 / T) * h - 2 * x with hV
  set E : Set (LWeights M N) :=
    {ω | lppB (linePath w C (3 * h)) (fun _ _ => 0) (wext ω) M N < V} with hE
  have Em : MeasurableSet E := by
    have : Measurable fun ω : LWeights M N =>
        lppB (linePath w C (3 * h)) (fun _ _ => 0) (wext ω) M N := by
      have e : (fun ω : LWeights M N =>
          lppB (linePath w C (3 * h)) (fun _ _ => 0) (wext ω) M N)
          = fun ω => lppValue (linePath w C (3 * h)) (0, 0) ω M N := by
        funext ω
        rw [lppValue_eq_lppB]
        have z : sval ((0, 0) : LState M N) = fun _ _ => 0 := by
          funext i j
          simp [sval, extZero]
        rw [z]
      rw [e]
      exact (measurable_lppValue _ M N).comp (measurable_id.prodMk measurable_const)
    exact measurableSet_lt this measurable_const
  have sub : ∀ᵐ ω ∂(weightLaw (i0 + k₁) (j0 + k₂)),
      ω ∈ {ω | lppB b (fun _ _ => 0) (wext ω) (i0 + k₁) (j0 + k₂) < V}
        → ω ∈ (fun ω c => ω (ι c)) ⁻¹' E := by
    have nn : ∀ᵐ ω ∂(weightLaw (i0 + k₁) (j0 + k₂)), ∀ c, 0 ≤ ω c := by
      unfold weightLaw
      exact ae_nonneg_pi one_pos _
    filter_upwards [nn] with ω hω h1
    have wn : ∀ a c, 0 ≤ wext ω a c := by
      intro a c
      unfold wext
      split_ifs
      exacts [hω _, le_rfl]
    have le : ∀ i ≤ M, b (i1 + i) ≤ j1 + linePath w C (3 * h) i := by
      intro i _
      have key : ∀ i ≤ 3 * h, b (i1 + i) ≤ j1 + linePath w C (3 * h) i := by
        intro i hi
        have p := path (i1 + i) (by omega) (by omega)
        have c1 : ((i1 + i : ℕ) : ℝ) = i0 - 2 * h + i := by
          rw [Nat.cast_add, hi1, Nat.cast_sub hi0]
          push_cast
          ring
        have c2 : ((j1 : ℕ) : ℝ) = j0 - 2 * h := by
          rw [hj1, Nat.cast_sub hj0]
          push_cast
          ring
        rcases le_total (b (i1 + i)) j1 with c | c
        · omega
        have : b (i1 + i) - j1 ≤ linePath w C (3 * h) i := by
          unfold linePath
          rw [min_eq_left hi]
          refine Nat.le_floor ?_
          rw [Nat.cast_sub c, c2, ← div_le_iff₀ v0]
          rw [c1] at p
          have id : ((b (i1 + i) : ℝ) - (j0 - 2 * h)) / (1 - w)
              = b (i1 + i) / (1 - w) - j0 / (1 - w) + 2 * h / (1 - w) := by ring
          have id2 : (i0 - 2 * h + i : ℝ) / w = i0 / w - 2 * h / w + i / w := by ring
          rw [id, hC]
          linarith
        omega
      rcases le_total i (3 * h) with c | c
      · exact key i c
      · have a := key (3 * h) le_rfl
        have b' := hb (show i1 + 3 * h ≤ i1 + i by omega)
        have e : linePath w C (3 * h) i = linePath w C (3 * h) (3 * h) := by
          unfold linePath
          rw [min_eq_right c, min_self]
        omega
    have mono := lppB_shift_le hb wn i1 j1 le M le_rfl N
    rw [em, en] at mono
    have same : lppB (linePath w C (3 * h)) (fun _ _ => 0) (wext fun c => ω (ι c)) M N
        = lppB (linePath w C (3 * h)) (fun _ _ => 0)
          (fun a c => wext ω (i1 + a) (j1 + c)) M N := by
      refine lppB_congr _ (fun _ _ _ _ => rfl) (fun i j hi hj => ?_) M N le_rfl le_rfl
      have a : i1 + i < i0 + k₁ := by omega
      have c : j1 + j < j0 + k₂ := by omega
      unfold wext
      rw [dif_pos ⟨hi, hj⟩, dif_pos ⟨a, c⟩]
    change lppB _ (fun _ _ => 0) (wext fun c => ω (ι c)) M N < V
    rw [same]
    exact lt_of_le_of_lt mono h1
  refine (measure_mono_ae sub).trans ?_
  rw [mp.measure_preimage Em.nullMeasurableSet]
  exact main

end FiniteRangeExclusion.Tasep
