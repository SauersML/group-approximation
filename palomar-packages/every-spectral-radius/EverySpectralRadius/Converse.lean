/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Door
public import EverySpectralRadius.FreeProduct
public import Mathlib

/-!
# The return series of a free product, seen from its factors

`gf L w = ∑ k, L.prob k 1 * w ^ k`. If the return series of a walk on a free product converges at
`z > 0`, then there are points `w i ≥ α i * z` at which the return series of the factors converge,
and the values satisfy two equations (`converse`). This follows from the recursions of `TwoDoors` and
from the inequalities between partial sums in `Door.lean`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology

namespace EverySpectralRadius

/-- The generating series of the return probabilities. -/
noncomputable def gf {G : Type*} [Group G] (L : Law G) (w : ℝ) : ℝ := ∑' k, L.prob k 1 * w ^ k

section Numbers

variable {f : ℕ → ℝ} {z : ℝ}

theorem tendsto_partialEval (h : Summable fun n => f n * z ^ n) :
    Tendsto (fun M => partialEval f M z) atTop (𝓝 (∑' n, f n * z ^ n)) :=
  h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem partialEval_le_tsum (hf : ∀ n, 0 ≤ f n) (hz : 0 ≤ z) (h : Summable fun n => f n * z ^ n)
    (M : ℕ) : partialEval f M z ≤ ∑' n, f n * z ^ n :=
  h.sum_le_tsum _ fun n _ => mul_nonneg (hf n) (pow_nonneg hz n)

variable {p : ℕ → ℝ} {α : Bool → ℝ} {B u : Bool → ℕ → ℝ} {H : Bool → ℕ → ℕ → ℝ}

/-- The values of the return series of the free product and of the two factors. -/
theorem converse_numbers (D : TwoDoors p α B u H) (hz : 0 < z)
    (hP : Summable fun n => p n * z ^ n) :
    ∃ w : Bool → ℝ, (∀ i, α i * z ≤ w i) ∧ (∀ i, Summable fun k => B i k * w i ^ k) ∧
      (∀ i, w i * ∑' k, B i k * w i ^ k = α i * (z * ∑' n, p n * z ^ n)) ∧
      ∑' n, p n * z ^ n =
        ∑' k, B false k * w false ^ k + ∑' k, B true k * w true ^ k - 1 := by
  obtain ⟨P, hPe⟩ : ∃ P, P = ∑' n, p n * z ^ n := ⟨_, rfl⟩
  have hp0 : ∀ n, 0 ≤ p n * z ^ n := fun n => mul_nonneg (D.p_nonneg n) (pow_nonneg hz.le n)
  have hpz : ∀ M, partialEval p M z ≤ P := by
    intro M; rw [hPe]; exact partialEval_le_tsum D.p_nonneg hz.le hP M
  have hu : ∀ i, Summable fun n => u i n * z ^ n := fun i =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (D.u_nonneg i n) (pow_nonneg hz.le n))
      (fun n => mul_le_mul_of_nonneg_right (D.u_le i n) (pow_nonneg hz.le n)) hP
  obtain ⟨U, hU⟩ : ∃ U : Bool → ℝ, ∀ i, U i = ∑' n, u i n * z ^ n := ⟨_, fun _ => rfl⟩
  have hUM : ∀ i M, partialEval (u i) M z ≤ U i := by
    intro i M; rw [hU]; exact partialEval_le_tsum (D.u_nonneg i) hz.le (hu i) M
  have hUt : ∀ i, Tendsto (fun M => partialEval (u i) M z) atTop (𝓝 (U i)) := by
    intro i; rw [hU]; exact tendsto_partialEval (hu i)
  have hU1 : ∀ i, 1 ≤ U i := fun i =>
    ((D.u_zero i).symm.le.trans (first_le_partialEval (D.u_nonneg i) 0 hz.le)).trans (hUM i 0)
  have hαz : ∀ i, 0 < α i * z := fun i => mul_pos (D.α_pos i) hz
  have hw0 : ∀ i, 0 ≤ α i * z * U i := fun i =>
    mul_nonneg (hαz i).le (zero_le_one.trans (hU1 i))
  have hterm : ∀ i k, 0 ≤ B i k * (α i * z * U i) ^ k := fun i k =>
    mul_nonneg (D.B_nonneg i k) (pow_nonneg (hw0 i) k)
  have hg : ∀ i k K, Tendsto (fun M => geomTail (B i) k K (α i * z) (partialEval (u i) M z)) atTop
      (𝓝 (geomTail (B i) k K (α i * z) (U i))) := by
    intro i k K
    have hc : Continuous fun a : ℝ => geomTail (B i) k K (α i * z) a := by
      unfold geomTail
      fun_prop
    exact (hc.tendsto (U i)).comp (hUt i)
  have hm : ∀ i k K M, geomTail (B i) k K (α i * z) (partialEval (u i) M z) ≤
      geomTail (B i) k K (α i * z) (U i) := by
    intro i k K M
    have h0 := mul_nonneg (hαz i).le (partialEval_nonneg (D.u_nonneg i) M hz.le)
    unfold geomTail
    refine mul_le_mul (hUM i M) (sum_le_sum fun j _ => ?_) (sum_nonneg fun j _ => ?_)
      (zero_le_one.trans (hU1 i))
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_left (hUM i M) (hαz i).le) j) (D.B_nonneg i _)
    · exact mul_nonneg (D.B_nonneg i _) (pow_nonneg h0 j)
  have hH0 : ∀ i, H i 0 = p := fun i => funext (D.H_zero i)
  have hg0 : ∀ i K, geomTail (B i) 0 K (α i * z) (U i) =
      U i * ∑ j ∈ range K, B i j * (α i * z * U i) ^ j := by
    intro i K; simp only [geomTail, zero_add]
  have low0 : ∀ i K, U i * ∑ j ∈ range K, B i j * (α i * z * U i) ^ j ≤ P := by
    intro i K
    rw [← hg0]
    refine le_of_tendsto' (hg i 0 K) fun M => ?_
    obtain ⟨L, hL⟩ := D.le_H i hz.le M K 0
    rw [hH0] at hL
    exact hL.trans (hpz L)
  have hsB : ∀ i, Summable fun k => B i k * (α i * z * U i) ^ k := fun i =>
    summable_of_sum_range_le (c := P) (hterm i) fun K =>
      (le_mul_of_one_le_left (sum_nonneg fun k _ => hterm i k) (hU1 i)).trans (low0 i K)
  obtain ⟨Y, hY⟩ : ∃ Y : Bool → ℝ, ∀ i, Y i = ∑' k, B i k * (α i * z * U i) ^ k :=
    ⟨_, fun _ => rfl⟩
  have hYK : ∀ i K, ∑ j ∈ range K, B i j * (α i * z * U i) ^ j ≤ Y i := by
    intro i K; rw [hY]; exact (hsB i).sum_le_tsum _ fun k _ => hterm i k
  have hrange : ∀ K, ∑ n ∈ range K, p n * z ^ n ≤ partialEval p K z := fun K =>
    sum_range_le_of_le (g := fun n => p n * z ^ n) hp0 (Nat.le_succ K)
  have hPU : ∀ i, P = U i * Y i := by
    intro i
    have hpos : 0 < U i := one_pos.trans_le (hU1 i)
    apply le_antisymm
    · rw [hPe]
      refine Real.tsum_le_of_sum_range_le hp0 fun K => (hrange K).trans ?_
      have h1 := (D.H_le i hz.le (le_refl z) K K le_rfl 0).1
      rw [hH0] at h1
      refine (h1.trans (hm i 0 (K + 1) K)).trans ?_
      rw [hg0]
      exact mul_le_mul_of_nonneg_left (hYK i (K + 1)) hpos.le
    · have h1 : Y i ≤ P / U i := by
        rw [hY]
        exact Real.tsum_le_of_sum_range_le (hterm i) fun K => (le_div_iff₀' hpos).2 (low0 i K)
      exact (le_div_iff₀' hpos).1 h1
  have hone : ∀ i K, α i * z * geomTail (B i) 1 K (α i * z) (U i) =
      ∑ j ∈ range (K + 1), B i j * (α i * z * U i) ^ j - 1 := by
    intro i K
    rw [mul_geomTail, sum_range_succ', pow_zero, mul_one, D.B_zero, add_sub_cancel_right]
    exact sum_congr rfl fun j _ => by rw [add_comm 1 j]
  have hstep : ∀ M, partialEval p (M + 1) z = 1 + (α false * z * partialEval (H false 1) M z +
      α true * z * partialEval (H true 1) M z) := by
    intro M
    rw [partialEval_succ, D.p_zero]
    unfold partialEval
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [D.p_succ]; ring
  have hsum : P = Y false + Y true - 1 := by
    apply le_antisymm
    · rw [hPe]
      refine Real.tsum_le_of_sum_range_le hp0 fun K => ?_
      have h1 : ∀ i, α i * z * partialEval (H i 1) K z ≤ Y i - 1 := by
        intro i
        have h2 := (D.H_le i hz.le (le_refl z) K K le_rfl 1).1.trans (hm i 1 (K + 1) K)
        have h3 := mul_le_mul_of_nonneg_left h2 (hαz i).le
        rw [hone] at h3
        linarith [hYK i (K + 1 + 1)]
      have h4 := (hrange K).trans (partialEval_le D.p_nonneg (Nat.le_succ K) hz.le)
      rw [Nat.succ_eq_add_one, hstep] at h4
      linarith [h1 false, h1 true]
    · have h1 : ∀ K, 1 + (α false * z * geomTail (B false) 1 K (α false * z) (U false) +
          α true * z * geomTail (B true) 1 K (α true * z) (U true)) ≤ P := by
        intro K
        refine le_of_tendsto' ((((hg false 1 K).const_mul (α false * z)).add
          ((hg true 1 K).const_mul (α true * z))).const_add 1) fun M => ?_
        obtain ⟨L₁, h2⟩ := D.le_H false hz.le M K 1
        obtain ⟨L₂, h3⟩ := D.le_H true hz.le M K 1
        have h4 := h2.trans (partialEval_le (D.H_nonneg false 1) (le_max_left L₁ L₂) hz.le)
        have h5 := h3.trans (partialEval_le (D.H_nonneg true 1) (le_max_right L₁ L₂) hz.le)
        have h6 := hpz (max L₁ L₂ + 1)
        rw [hstep] at h6
        linarith [mul_le_mul_of_nonneg_left h4 (hαz false).le,
          mul_le_mul_of_nonneg_left h5 (hαz true).le]
      have h2 : ∀ i, Tendsto (fun K => ∑ j ∈ range (K + 1), B i j * (α i * z * U i) ^ j) atTop
          (𝓝 (Y i)) := by
        intro i
        rw [hY]
        exact (hsB i).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have h3 := le_of_tendsto' ((h2 false).add (h2 true)) (b := P + 1) fun K => by
        have h4 := h1 K
        rw [hone, hone] at h4
        linarith
      linarith
  have h3 : ∀ i, α i * z * U i * ∑' k, B i k * (α i * z * U i) ^ k =
      α i * (z * ∑' n, p n * z ^ n) := by
    intro i
    rw [← hY, ← hPe, hPU i]; ring
  refine ⟨fun i => α i * z * U i, fun i => le_mul_of_one_le_right (hαz i).le (hU1 i), hsB, h3, ?_⟩
  rw [← hPe, hsum, hY, hY]

end Numbers

section Walks

open FreeProduct

variable {M : Bool → Type*} [∀ i, Group (M i)]

theorem one_le_gf {G : Type*} [Group G] (L : Law G) {w : ℝ} (hw : 0 ≤ w)
    (h : Summable fun k => L.prob k 1 * w ^ k) : 1 ≤ gf L w := by
  have h1 := h.sum_le_tsum (range 1) fun k _ => mul_nonneg (L.prob_nonneg k 1) (pow_nonneg hw k)
  rwa [sum_range_one, L.prob_zero, dirac_one, pow_zero, mul_one] at h1

/-- If the return series of the walk on the free product converges at `z`, then those of the factors
converge at certain points `w i`, and the values are connected by two equations. -/
theorem converse (L : ∀ i, Law (M i)) (α : Bool → ℝ) (hα : ∀ i, 0 < α i)
    (hs : α false + α true = 1) {z : ℝ} (hz : 0 < z)
    (hP : Summable fun n => (mix L α hα hs).prob n 1 * z ^ n) :
    ∃ w : Bool → ℝ, (∀ i, α i * z ≤ w i) ∧
      (∀ i, Summable fun k => (L i).prob k 1 * w i ^ k) ∧
      (∀ i, w i * gf (L i) (w i) = α i * (z * gf (mix L α hα hs) z)) ∧
      gf (mix L α hα hs) z = gf (L false) (w false) + gf (L true) (w true) - 1 :=
  converse_numbers (twoDoors L α hα hs) hz hP

end Walks

end EverySpectralRadius
