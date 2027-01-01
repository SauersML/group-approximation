/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Contraction
public import FiniteRangeExclusion.Growth.Analytic.Vitali
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# A complex neighbourhood of the path between two generators

Two operators `A`, `B` have energies of at least `ε D`, and the quadratic form of `B - A` is at most
`C D` in absolute value.  Then `(1 - k) A + k B` has nonpositive real part for all complex `k` at
distance less than `ε / C` from `[0, 1]` (`re_inner_mix_nonpos`): at the nearest point `κ` of the
interval the energy is at least `ε D`, and the step from `κ` to `k` costs at most `|k - κ| C D`.

So the correlations are analytic and bounded there, and by Vitali's theorem a limit for small `k` is
the limit for all `k` in `[0, 1]` (`tendsto_of_energyBounds`).
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology

namespace FiniteRangeExclusion.Growth.Analytic

/-- The strip is open. -/
theorem isOpen_strip (δ : ℝ) : IsOpen (strip δ) :=
  Metric.isOpen_thickening

/-- The strip is connected. -/
theorem isPreconnected_strip (δ : ℝ) : IsPreconnected (strip δ) := by
  have hlin : IsLinearMap ℝ Complex.ofReal :=
    ⟨Complex.ofReal_add, fun c x ↦ by simp⟩
  exact (((convex_Icc (0 : ℝ) 1).is_linear_image hlin).thickening δ).isPreconnected

/-- The strip contains the interval. -/
theorem ofReal_mem_strip {δ : ℝ} (hδ : 0 < δ) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    (k : ℂ) ∈ strip δ :=
  Metric.self_subset_thickening hδ _ (mem_image_of_mem _ hk)

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- On the path from `A` to `B` the real part is nonpositive for all `k` in the strip. -/
theorem re_inner_mix_nonpos {A B : H →L[ℂ] H} {D : H → ℝ} {ε C : ℝ} (hC : 0 < C)
    (h : EnergyBounds A B D ε C) {k : ℂ} (hk : k ∈ strip (ε / C)) (G : H) :
    (inner ℂ G (mix A B k G)).re ≤ 0 := by
  obtain ⟨_, ⟨κ, hκ, rfl⟩, hd⟩ := Metric.mem_thickening_iff.1 hk
  have hD : 0 ≤ D G := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h.change G)) hC
  have hz : ‖k - κ‖ * C ≤ ε := by
    rw [← dist_eq_norm]
    exact ((lt_div_iff₀ hC).1 hd).le
  have e : mix A B k G = ((1 - κ : ℝ) : ℂ) • A G + (κ : ℂ) • B G + (k - κ) • (B G - A G) := by
    change (1 - k) • A G + k • B G = _
    push_cast
    module
  have h1 : (((1 - κ : ℝ) : ℂ) * inner ℂ G (A G)).re ≤ (1 - κ) * -(ε * D G) := by
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (h.start G) (sub_nonneg.2 hκ.2)
  have h2 : ((κ : ℂ) * inner ℂ G (B G)).re ≤ κ * -(ε * D G) := by
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (h.finish G) hκ.1
  have h3 : ((k - κ) * inner ℂ G (B G - A G)).re ≤ ε * D G := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (h.change G) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz hD
  rw [e, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    Complex.add_re, Complex.add_re]
  linarith

/-- Correlations are bounded in the strip. -/
theorem norm_correlation_le [CompleteSpace H] {A B : H →L[ℂ] H} {D : H → ℝ} {ε C : ℝ} (hC : 0 < C)
    (h : EnergyBounds A B D ε C) {s : List (ℝ × (H →L[ℂ] H))} (hs : ∀ p ∈ s, 0 ≤ p.1) (c : ℝ)
    (f g : H) {k : ℂ} (hk : k ∈ strip (ε / C)) :
    ‖(c : ℂ) * inner ℂ f (evolve (mix A B k) s g)‖ ≤
      |c| * (‖f‖ * ((s.map fun p ↦ ‖p.2‖).prod * ‖g‖)) := by
  have h1 : ‖evolve (mix A B k) s‖ ≤ (s.map fun p ↦ ‖p.2‖).prod :=
    norm_evolve_le (re_inner_mix_nonpos hC h hk) s hs
  have h2 : ‖evolve (mix A B k) s g‖ ≤ (s.map fun p ↦ ‖p.2‖).prod * ‖g‖ :=
    ((evolve (mix A B k) s).le_opNorm g).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

end Operators

/-- **A limit for small `k` is the limit for all `k` in `[0, 1]`**, for correlations at one or
several times. -/
theorem tendsto_of_energyBounds {τ ν : Type*} {lT : Filter τ} {lN : Filter ν} [lT.NeBot] [lN.NeBot]
    {H : ν → Type*} [∀ N, NormedAddCommGroup (H N)] [∀ N, InnerProductSpace ℂ (H N)]
    [∀ N, CompleteSpace (H N)] {A B : ∀ N, H N →L[ℂ] H N} {D : ∀ N, H N → ℝ} {ε C K k₁ : ℝ}
    {c : τ → ν → ℝ} {f g : τ → ∀ N, H N} {s : τ → ∀ N, List (ℝ × (H N →L[ℂ] H N))}
    {φ : τ → ℝ → ℂ} {a : ℂ} (hε : 0 < ε) (hC : 0 < C)
    (h : ∀ N, EnergyBounds (A N) (B N) (D N) ε C) (hs : ∀ T N, ∀ p ∈ s T N, 0 ≤ p.1)
    (hK : ∀ᶠ T in lT, ∀ᶠ N in lN,
      |c T N| * (‖f T N‖ * (((s T N).map fun p ↦ ‖p.2‖).prod * ‖g T N‖)) ≤ K)
    (hφ : ∀ᶠ T in lT, ∀ k ∈ Icc (0 : ℝ) 1,
      Tendsto (fun N ↦ (c T N : ℂ) * inner ℂ (f T N) (evolve (mix (A N) (B N) k) (s T N) (g T N)))
        lN (𝓝 (φ T k)))
    (hk₁ : 0 < k₁) (ha : ∀ k ∈ Icc (0 : ℝ) k₁, Tendsto (fun T ↦ φ T k) lT (𝓝 a)) :
    ∀ k ∈ Icc (0 : ℝ) 1, Tendsto (fun T ↦ φ T k) lT (𝓝 a) := by
  refine tendsto_of_small (isOpen_strip (ε / C)) (isPreconnected_strip (ε / C))
    (fun k hk ↦ ofReal_mem_strip (div_pos hε hC) hk)
    (F := fun T N k ↦ (c T N : ℂ) * inner ℂ (f T N) (evolve (mix (A N) (B N) k) (s T N) (g T N)))
    (C := K) ?_ hφ hk₁ ha
  filter_upwards [hK] with T hT
  filter_upwards [hT] with N hN
  have hd := differentiable_correlation (A N) (B N) (s T N) (c T N : ℂ) (f T N) (g T N)
  exact ⟨hd.differentiableOn, fun z hz ↦
    (norm_correlation_le hC (h N) (hs T N) (c T N) (f T N) (g T N) hz).trans hN⟩

end FiniteRangeExclusion.Growth.Analytic
