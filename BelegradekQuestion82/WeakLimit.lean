/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Weak limits and averages in a Hilbert space

Two tools for bounded sequences in a Hilbert space `V`:

* `WeakLim`: the weak limit along a fixed non-principal ultrafilter on `ℕ`. Every bounded sequence
  has one (`exists_weakLim`), it does not depend on the sequence up to an error that tends to zero
  in norm, and it commutes with isometries.
* `avg`: the average of `f 0, …, f N` for `f : ℤ → V`. A shift of `f` changes it by at most
  `C / (N + 1)`, where `C` depends only on the shift and on a bound for `f` (`avg_shift`).
-/

@[expose] public section

set_option autoImplicit false

namespace BelegradekQuestion82

open Filter Topology

section Weak

variable (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- `v` is the weak limit of the sequence `s` along the hyperfilter on `ℕ`. -/
def WeakLim (s : ℕ → V) (v : V) : Prop :=
  ∀ u : V, Tendsto (fun N => inner 𝕜 (s N) u) (hyperfilter ℕ : Filter ℕ) (𝓝 (inner 𝕜 v u))

/-- Every bounded sequence in a Hilbert space has a weak limit, with the same bound. -/
theorem exists_weakLim [CompleteSpace V] {s : ℕ → V} {B : ℝ} (h : ∀ N, ‖s N‖ ≤ B) :
    ∃ v : V, ‖v‖ ≤ B ∧ WeakLim 𝕜 s v := by
  have hK := WeakDual.isCompact_closedBall (𝕜 := 𝕜) (0 : StrongDual 𝕜 V) B
  let j : ℕ → WeakDual 𝕜 V := fun N =>
    StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 V (s N))
  have hj : ∀ N, j N ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 V) B := by
    intro N
    change InnerProductSpace.toDual 𝕜 V (s N) ∈ Metric.closedBall (0 : StrongDual 𝕜 V) B
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact h N
  have hmap : (((hyperfilter ℕ).map j : Ultrafilter (WeakDual 𝕜 V)) : Filter (WeakDual 𝕜 V)) ≤
      𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 V) B) := by
    rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
    exact Filter.univ_mem' hj
  obtain ⟨φ, hφ, hlim⟩ := hK.ultrafilter_le_nhds _ hmap
  have hlim' : Tendsto j (hyperfilter ℕ : Filter ℕ) (𝓝 φ) := hlim
  refine ⟨(InnerProductSpace.toDual 𝕜 V).symm (WeakDual.toStrongDual φ), ?_, fun u => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 hφ
  · rw [InnerProductSpace.toDual_symm_apply]
    exact ((WeakDual.continuous_eval continuous_id u).tendsto φ).comp hlim'

variable {𝕜}

namespace WeakLim

theorem unique {s : ℕ → V} {v w : V} (hv : WeakLim 𝕜 s v) (hw : WeakLim 𝕜 s w) : v = w :=
  ext_inner_right 𝕜 fun u => tendsto_nhds_unique (hv u) (hw u)

theorem add {s t : ℕ → V} {v w : V} (hv : WeakLim 𝕜 s v) (hw : WeakLim 𝕜 t w) :
    WeakLim 𝕜 (fun N => s N + t N) (v + w) := fun u => by
  simpa only [inner_add_left] using (hv u).add (hw u)

theorem sub {s t : ℕ → V} {v w : V} (hv : WeakLim 𝕜 s v) (hw : WeakLim 𝕜 t w) :
    WeakLim 𝕜 (fun N => s N - t N) (v - w) := fun u => by
  simpa only [inner_sub_left] using (hv u).sub (hw u)

theorem neg {s : ℕ → V} {v : V} (hv : WeakLim 𝕜 s v) : WeakLim 𝕜 (fun N => -s N) (-v) := fun u => by
  simpa only [inner_neg_left] using (hv u).neg

theorem map {s : ℕ → V} {v : V} (hv : WeakLim 𝕜 s v) (T : V ≃ₗᵢ[𝕜] V) :
    WeakLim 𝕜 (fun N => T (s N)) (T v) := fun u => by
  simpa only [LinearIsometryEquiv.inner_map_eq_flip] using hv (T.symm u)

theorem congr {s t : ℕ → V} {v : V} (hs : WeakLim 𝕜 s v) (h : ∀ N, s N = t N) :
    WeakLim 𝕜 t v := by
  rwa [← funext h]

theorem of_tendsto {s : ℕ → V} {v : V} (h : Tendsto s atTop (𝓝 v)) : WeakLim 𝕜 s v := fun _ =>
  (h.mono_left Nat.hyperfilter_le_atTop).inner tendsto_const_nhds

theorem const (v : V) : WeakLim 𝕜 (fun _ => v) v := of_tendsto tendsto_const_nhds

theorem congr_sub {s t : ℕ → V} {v : V} (hs : WeakLim 𝕜 s v)
    (h : Tendsto (fun N => t N - s N) atTop (𝓝 0)) : WeakLim 𝕜 t v := by
  simpa only [add_sub_cancel, add_zero] using hs.add (of_tendsto h)

end WeakLim

end Weak

section Average

variable (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The average of `f 0, …, f N`. -/
noncomputable def avg (N : ℕ) (f : ℤ → V) : V :=
  ((N + 1 : ℕ) : 𝕜)⁻¹ • ∑ i ∈ Finset.range (N + 1), f (i : ℤ)

variable {𝕜}

theorem avg_const (N : ℕ) (v : V) : avg 𝕜 N (fun _ => v) = v := by
  have h : ((N + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
  rw [avg, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ h, one_smul]

theorem avg_add (N : ℕ) (f g : ℤ → V) :
    avg 𝕜 N (fun i => f i + g i) = avg 𝕜 N f + avg 𝕜 N g := by
  simp only [avg, Finset.sum_add_distrib, smul_add]

theorem avg_sub (N : ℕ) (f g : ℤ → V) :
    avg 𝕜 N (fun i => f i - g i) = avg 𝕜 N f - avg 𝕜 N g := by
  simp only [avg, Finset.sum_sub_distrib, smul_sub]

theorem avg_neg (N : ℕ) (f : ℤ → V) : avg 𝕜 N (fun i => -f i) = -avg 𝕜 N f := by
  simp only [avg, Finset.sum_neg_distrib, smul_neg]

theorem avg_map (N : ℕ) (f : ℤ → V) (T : V ≃ₗᵢ[𝕜] V) :
    avg 𝕜 N (fun i => T (f i)) = T (avg 𝕜 N f) := by
  simp only [avg, map_smul, map_sum]

theorem avg_comm (N : ℕ) (f : ℤ → ℤ → V) :
    avg 𝕜 N (fun i => avg 𝕜 N fun j => f i j) = avg 𝕜 N (fun j => avg 𝕜 N fun i => f i j) := by
  simp only [avg, ← Finset.smul_sum]
  rw [Finset.sum_comm]

theorem norm_avg_le {f : ℤ → V} {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) (N : ℕ) : ‖avg 𝕜 N f‖ ≤ B := by
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos N)
  have hsum : ‖∑ i ∈ Finset.range (N + 1), f (i : ℤ)‖ ≤ ((N + 1 : ℕ) : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (N + 1), ‖f (i : ℤ)‖ ≤ ∑ _i ∈ Finset.range (N + 1), B :=
          Finset.sum_le_sum fun i _ => h i
      _ = ((N + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [avg, norm_smul, norm_inv, RCLike.norm_natCast]
  calc ((N + 1 : ℕ) : ℝ)⁻¹ * ‖∑ i ∈ Finset.range (N + 1), f (i : ℤ)‖
      ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem avg_shift_one {f : ℤ → V} {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) (N : ℕ) :
    ‖avg 𝕜 N (fun i => f (i + 1)) - avg 𝕜 N f‖ ≤ (B + B) / ((N + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos N)
  have hsum : ∑ i ∈ Finset.range (N + 1), (f ((i : ℤ) + 1) - f (i : ℤ)) =
      f ((N + 1 : ℕ) : ℤ) - f 0 := by
    have h1 := Finset.sum_range_sub (fun n : ℕ => f (n : ℤ)) (N + 1)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using h1
  rw [avg, avg, ← smul_sub, ← Finset.sum_sub_distrib, hsum, norm_smul, norm_inv,
    RCLike.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (h _) (h _)))
    (inv_nonneg.2 hpos.le)

/-- A shift by `m` changes the averages of a function bounded by `B` by at most `C / (N + 1)`, where
`C` depends only on `B` and `m`. -/
theorem avg_shift (𝕜 : Type*) (V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (B : ℝ) (m : ℤ) : ∃ C : ℝ, ∀ f : ℤ → V, (∀ i, ‖f i‖ ≤ B) → ∀ N : ℕ,
      ‖avg 𝕜 N (fun i => f (i + m)) - avg 𝕜 N f‖ ≤ C / ((N + 1 : ℕ) : ℝ) := by
  induction m using Int.induction_on with
  | zero => exact ⟨0, fun f _ N => by simp only [add_zero, sub_self, norm_zero, zero_div, le_refl]⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(B + B) + C, fun f hf N => ?_⟩
    have h1 := avg_shift_one (𝕜 := 𝕜) (f := fun i => f (i + k)) (fun i => hf _) N
    have h2 := hC f hf N
    have e : (fun i : ℤ => f (i + ((k : ℤ) + 1))) = fun i : ℤ => f (i + 1 + k) := by
      funext i
      congr 1
      ring
    rw [e, add_div]
    refine le_trans ?_ (add_le_add h1 h2)
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1
    abel
  | pred k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(B + B) + C, fun f hf N => ?_⟩
    have h1 := avg_shift_one (𝕜 := 𝕜) (f := fun i => f (i + (-(k : ℤ) - 1))) (fun i => hf _) N
    have h2 := hC f hf N
    have e : (fun i : ℤ => f (i + 1 + (-(k : ℤ) - 1))) = fun i : ℤ => f (i + -(k : ℤ)) := by
      funext i
      congr 1
      ring
    rw [e, norm_sub_rev] at h1
    rw [add_div]
    refine le_trans ?_ (add_le_add h1 h2)
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1
    abel

/-- `C / (N + 1)` tends to zero. -/
theorem tendsto_div_succ (C : ℝ) :
    Tendsto (fun N : ℕ => C / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
  exact h

end Average

end BelegradekQuestion82
