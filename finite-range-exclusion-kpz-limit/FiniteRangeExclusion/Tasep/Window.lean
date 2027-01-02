/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Scale

/-!
# The lower tail of the last passage value from the boundary near one point

`weight_lower_tail_window`: for any boundary path which, near the column `i0`, stays at most `D`
above the antidiagonal through `(i0, j0)`, the zero-boundary value at `(i0 + k₁, j0 + k₂)` is rarely
smaller than `2 (k₁ + k₂)` by more than the errors. Nothing is assumed about the path elsewhere.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

/-- The antidiagonal `i + j = C` up to the column `P`, horizontal afterwards. -/
def antiPath (C P i : ℕ) : ℕ := C - min i P

theorem antitone_antiPath (C P : ℕ) : Antitone (antiPath C P) := fun i j h => by
  unfold antiPath
  omega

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

/-- The lower tail from the antidiagonal. -/
theorem weight_lower_tail_anti {M N h D : ℕ} {T e s x θ : ℝ} (hT : 16 ≤ T) (hs : 0 ≤ s)
    (he : 1 / T ≤ e) (he8 : e ≤ 1 / 8) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 8) (hx : 0 ≤ x)
    (hbox : (M : ℝ) + N ≤ T ^ 3) (hD : D + 1 ≤ 2 * h) (hM : 3 * h ≤ M) (hN : 4 * h + D ≤ N)
    (gain : 4 * e * |(M : ℝ) - N| + 11 * e ^ 2 * (M + N) + 2 * (s * T)
      ≤ 4 * e * (2 * h - D - 1) - 4 * (1 / T) * (4 * h + D + 1) - 2 * x) :
    weightLaw M N {ω | lppB (antiPath (4 * h + D) (3 * h)) (fun _ _ => 0) (wext ω) M N
        < 2 * ((M : ℝ) + N) - s * T - (2 * (1 + 2 * (1 / T)) * (4 * h + D + 1) + 2 * x)}
      ≤ ENNReal.ofReal (Real.exp (-s) + 2 * Real.exp (22 - s)
          + 18 * Real.exp (-(θ * x) / 2 + 16 * (3 * h : ℕ) * θ ^ 2)) := by
  have hb := antitone_antiPath (4 * h + D) (3 * h)
  have hbn : ∀ i, antiPath (4 * h + D) (3 * h) i ≤ N := fun i => by
    unfold antiPath
    omega
  have e1 : ((3 * h : ℕ) : ℝ) - ((h + D + 1 : ℕ) : ℝ) = 2 * h - D - 1 := by
    push_cast
    ring
  have e2 : ((3 * h : ℕ) : ℝ) + ((h + D + 1 : ℕ) : ℝ) = 4 * h + D + 1 := by
    push_cast
    ring
  have C0 : (0 : ℝ) ≤ 4 * h + D + 1 := by positivity
  refine weight_lower_tail_scaled (m := M) (n := N) (b := antiPath (4 * h + D) (3 * h)) hb hbn
    (T := T) (e := e) (s := s) (x := x) (θ := θ) (C := 4 * h + D + 1) (P := 3 * h)
    (Q := h + D + 1) hT hs he he8 hθ hθ1 hx C0 hbox (by omega) hM (by omega) ?_ ?_ ?_
    (by rw [e1, e2]; exact gain)
  · intro i j _ _ hp hi hj
    have : i + j ≤ 4 * h + D + 1 := by
      have := hp.2
      unfold antiPath at this
      omega
    exact_mod_cast this
  · intro i j _ _ hp hi
    have := hp.2
    unfold antiPath at this
    omega
  · intro i j _ _ hp hj
    have := hp.2
    unfold antiPath at this
    omega

/-- **The lower tail from the boundary near one point.** -/
theorem weight_lower_tail_window {b : ℕ → ℕ} (hb : Antitone b) {i0 j0 k₁ k₂ h D : ℕ}
    {T e s x θ : ℝ} (hT : 16 ≤ T) (hs : 0 ≤ s) (he : 1 / T ≤ e) (he8 : e ≤ 1 / 8) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 8) (hx : 0 ≤ x) (hbox : ((k₁ : ℝ) + 2 * h) + (k₂ + 2 * h) ≤ T ^ 3)
    (hD : D + 1 ≤ 2 * h) (hi0 : 2 * h ≤ i0) (hj0 : 2 * h ≤ j0) (hk1 : h ≤ k₁)
    (hk2 : 2 * h + D ≤ k₂)
    (path : ∀ i, i0 - 2 * h ≤ i → i ≤ i0 + h → i + b i ≤ i0 + j0 + D)
    (gain : 4 * e * |(k₁ : ℝ) - k₂| + 11 * e ^ 2 * ((k₁ + 2 * h) + (k₂ + 2 * h))
        + 2 * (s * T)
      ≤ 4 * e * (2 * h - D - 1) - 4 * (1 / T) * (4 * h + D + 1) - 2 * x) :
    weightLaw (i0 + k₁) (j0 + k₂)
        {ω | lppB b (fun _ _ => 0) (wext ω) (i0 + k₁) (j0 + k₂)
          < 2 * ((k₁ : ℝ) + k₂) - 2 * D - 2 - s * T - 4 * (1 / T) * (4 * h + D + 1) - 2 * x}
      ≤ ENNReal.ofReal (Real.exp (-s) + 2 * Real.exp (22 - s)
          + 18 * Real.exp (-(θ * x) / 2 + 16 * (3 * h : ℕ) * θ ^ 2)) := by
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
  have eM : (M : ℝ) = k₁ + 2 * h := by simp [hM]
  have eN : (N : ℝ) = k₂ + 2 * h := by simp [hN]
  have gain' : 4 * e * |(M : ℝ) - N| + 11 * e ^ 2 * (M + N) + 2 * (s * T)
      ≤ 4 * e * (2 * h - D - 1) - 4 * (1 / T) * (4 * h + D + 1) - 2 * x := by
    rw [eM, eN, show ((k₁ : ℝ) + 2 * h) - (k₂ + 2 * h) = k₁ - k₂ by ring]
    exact gain
  have main := weight_lower_tail_anti (M := M) (N := N) (h := h) (D := D) (T := T) (e := e)
    (s := s) (x := x) (θ := θ) hT hs he he8 hθ hθ1 hx (by rw [eM, eN]; exact hbox) hD (by omega)
    (by omega) gain'
  set V : ℝ := 2 * ((k₁ : ℝ) + k₂) - 2 * D - 2 - s * T - 4 * (1 / T) * (4 * h + D + 1) - 2 * x
    with hV
  have eV : 2 * ((M : ℝ) + N) - s * T - (2 * (1 + 2 * (1 / T)) * (4 * h + D + 1) + 2 * x)
      = V := by
    rw [eM, eN, hV]
    ring
  rw [eV] at main
  set E : Set (LWeights M N) :=
    {ω | lppB (antiPath (4 * h + D) (3 * h)) (fun _ _ => 0) (wext ω) M N < V} with hE
  have Em : MeasurableSet E := by
    have : Measurable fun ω : LWeights M N =>
        lppB (antiPath (4 * h + D) (3 * h)) (fun _ _ => 0) (wext ω) M N := by
      have e : (fun ω : LWeights M N =>
          lppB (antiPath (4 * h + D) (3 * h)) (fun _ _ => 0) (wext ω) M N)
          = fun ω => lppValue (antiPath (4 * h + D) (3 * h)) (0, 0) ω M N := by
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
    have le : ∀ i ≤ M, b (i1 + i) ≤ j1 + antiPath (4 * h + D) (3 * h) i := by
      intro i _
      have key : ∀ i ≤ 3 * h, b (i1 + i) + (i1 + i) ≤ i0 + j0 + D := by
        intro i hi
        have := path (i1 + i) (by omega) (by omega)
        omega
      unfold antiPath
      rcases le_total i (3 * h) with c | c
      · have := key i c
        omega
      · have := key (3 * h) le_rfl
        have := hb (show i1 + 3 * h ≤ i1 + i by omega)
        omega
    have mono := lppB_shift_le hb wn i1 j1 le M le_rfl N
    rw [em, en] at mono
    have same : lppB (antiPath (4 * h + D) (3 * h)) (fun _ _ => 0) (wext fun c => ω (ι c)) M N
        = lppB (antiPath (4 * h + D) (3 * h)) (fun _ _ => 0)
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
