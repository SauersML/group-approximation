/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Laplace
public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Smear
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Property (T) of `Sp(n,1)`

Let `ρ` be a strongly continuous representation of `Sp(n,1)`, `2 ≤ n`, on a real Hilbert space by
isometries. If a certain compact set moves a vector `v` by at most `s`, there is a fixed vector at
distance at most `C s` from `v` (`exists_fixed`). The compact set and `C` do not depend on `ρ`.

Let `B` be the average over a function `β` of the norm of the first entry, with integral 1, and let
`S` be the average over the Laplacian of `β`. Both are self-adjoint. By the inequality with the gap,
the vector `B v` has a small inner product with the range of `S`, compared to the norm there. So its
part in the closure of the range is small. The rest `f₂` is killed by `S`, and then all derivatives
of `B f₂` are 0. So `B f₂` is fixed, and it is close to `v`.
-/

@[expose] public section

open MeasureTheory Topology
open scoped Quaternion ContDiff Matrix

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

universe w

variable {n : ℕ}

/-! ### The profile -/

theorem der_vanish {R : ℝ} {φ : Test n} (h : ∀ c, R < ‖c 0‖ → φ.1 c = 0) (L : Col n →L[ℝ] Col n)
    (c : Col n) (hc : R < ‖c 0‖) : (der L φ).1 c = 0 := by
  have ho : IsOpen {d : Col n | R < ‖d 0‖} := isOpen_lt continuous_const (continuous_apply 0).norm
  have h1 : φ.1 =ᶠ[𝓝 c] fun _ => (0 : ℝ) := by
    filter_upwards [ho.mem_nhds hc] with d hd
    exact h d hd
  rw [der_apply, h1.fderiv_eq]
  simp

theorem mv_eq_smul (i : Fin n) {y : ℍ[ℝ]} (hy : y ≠ 0) :
    ∃ u : V ℍ[ℝ] n, ‖u‖ = 1 ∧ mv i y = ‖y‖ • mvV u := by
  have h0 := norm_ne_zero_iff.2 hy
  refine ⟨PiLp.single 2 i (‖y‖⁻¹ • y), ?_, ?_⟩
  · rw [PiLp.norm_single, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · have h1 : mvV (PiLp.single 2 i (‖y‖⁻¹ • y)) = mv i (‖y‖⁻¹ • y) := by
      rw [mvV, Finset.sum_eq_single i]
      · rw [PiLp.single_eq_same]
      · intro j _ hj
        rw [PiLp.single_eq_of_ne _ hj, map_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [h1, map_smul, smul_smul, mul_inv_cancel₀ h0, one_smul]

theorem eq_sum_qu (y : ℍ[ℝ]) :
    y = y.re • qu 0 + y.imI • qu 1 + y.imJ • qu 2 + y.imK • qu 3 := by
  ext <;> simp

section Rep

variable [MeasurableSpace (hypGroup ℍ[ℝ] n)] [BorelSpace (hypGroup ℍ[ℝ] n)]
  (μ : Measure (hypGroup ℍ[ℝ] n)) [μ.IsHaarMeasure]

/-- There is a profile with values at least 0 whose integral over the group is 1. -/
theorem exists_profile : ∃ (b : ℝ → ℝ) (hb : IsProfile b), (∀ s, 0 ≤ b s) ∧
    ∫ g, fn (base (n := n) hb) g ∂μ = 1 := by
  let b₀ : ℝ → ℝ := fun s => Real.smoothTransition (3 - s)
  have hb₀ : IsProfile b₀ :=
    ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id), 3, fun s hs =>
      Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  have h0 : ∀ g, 0 ≤ fn (base (n := n) hb₀) g := fun g => Real.smoothTransition.nonneg _
  have h1 : fn (base (n := n) hb₀) 1 ≠ 0 := by
    have h2 : col (1 : hypGroup ℍ[ℝ] n) 0 = 1 := Matrix.one_apply_eq 0
    change Real.smoothTransition (3 - ‖col (1 : hypGroup ℍ[ℝ] n) 0‖ ^ 2) ≠ 0
    rw [h2, norm_one]
    exact (Real.smoothTransition.pos_of_pos (by norm_num)).ne'
  have h3 : 0 < ∫ g, fn (base (n := n) hb₀) g ∂μ :=
    (continuous_fn _).integral_pos_of_hasCompactSupport_nonneg_nonzero (hasCompactSupport_fn _)
      h0 h1
  set I := ∫ g, fn (base (n := n) hb₀) g ∂μ with hI
  have hb : IsProfile fun s => I⁻¹ * b₀ s :=
    ⟨contDiff_const.mul hb₀.smooth, 3, fun s hs => by
      change I⁻¹ * Real.smoothTransition (3 - s) = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]⟩
  refine ⟨_, hb, fun s => mul_nonneg (inv_nonneg.2 h3.le) (Real.smoothTransition.nonneg _), ?_⟩
  change ∫ g, I⁻¹ * fn (base (n := n) hb₀) g ∂μ = 1
  rw [integral_const_mul, ← hI, inv_mul_cancel₀ h3.ne']

variable {b : ℝ → ℝ} (hb : IsProfile b)

theorem fn_base_inv (g : hypGroup ℍ[ℝ] n) : fn (base hb) g⁻¹ = fn (base hb) g := by
  change b (‖g⁻¹.1.1 0 0‖ ^ 2) = b (‖g.1.1 0 0‖ ^ 2)
  rw [norm_inv_zero_zero]

theorem fn_lap_inv (g : hypGroup ℍ[ℝ] n) :
    fn (lap op (base hb)) g⁻¹ = fn (lap op (base hb)) g := by
  have h1 : ‖col g⁻¹ 0‖ = ‖col g 0‖ := norm_inv_zero_zero g
  rw [fn, fn, lap_base, lap_base, sum_col_sq, sum_col_sq, h1]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ρ : hypGroup ℍ[ℝ] n →* (H ≃ₗᵢ[ℝ] H)} (hρ : ∀ v, Continuous fun g => ρ g v)

/-- The operators of the part `𝔭` are skew for the inner products of averages. -/
theorem smear_skew (v w : H) (i : Fin n) (y : ℍ[ℝ]) (φ ψ : Test n) :
    inner ℝ (smear μ hρ v (op i y φ)) (smear μ hρ w ψ) =
      -inner ℝ (smear μ hρ v φ) (smear μ hρ w (op i y ψ)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · obtain ⟨u, hu, h1⟩ := mv_eq_smul i hy
    rw [op_apply, op_apply, h1]
    simp only [map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right, conj_trivial]
    rw [smear_skew_unit μ hρ hu, mul_neg]

/-- The sum of the squares of the first derivatives of the average over `β`. -/
def energy (v : H) : ℝ := ∑ j, ∑ r, ‖smear μ hρ v (op j (qu r) (base hb))‖ ^ 2

theorem energy_nonneg (v : H) : 0 ≤ energy μ hb hρ v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The inequality with the gap, for averages. -/
theorem energy_le (hn : 2 ≤ n) (w : H) :
    energy μ hb hρ w ≤ ‖smear μ hρ w (lap op (base hb))‖ ^ 2 := by
  have h1 := (isGapData hb (T := smear μ hρ w) (smear_skew μ hρ w w)).gap hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := energy_nonneg μ hb hρ w
  have h3 : 8 * (n : ℝ) * energy μ hb hρ w ≤ ‖smear μ hρ w (lap op (base hb))‖ ^ 2 := h1
  nlinarith [mul_nonneg (sub_nonneg.2 hn') h2]

theorem inner_lap (v w : H) :
    inner ℝ (smear μ hρ v (base hb)) (smear μ hρ w (lap op (base hb))) =
      -∑ j, ∑ r, inner ℝ (smear μ hρ v (op j (qu r) (base hb)))
        (smear μ hρ w (op j (qu r) (base hb))) := by
  rw [lap, map_sum, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smear_skew, neg_neg]

theorem abs_inner_lap_le (hn : 2 ≤ n) (v w : H) :
    |inner ℝ (smear μ hρ v (base hb)) (smear μ hρ w (lap op (base hb)))| ≤
      √(energy μ hb hρ v) * ‖smear μ hρ w (lap op (base hb))‖ := by
  have h1 : ∀ x : H, energy μ hb hρ x =
      ∑ a : Fin n × Fin 4, ‖smear μ hρ x (op a.1 (qu a.2) (base hb))‖ ^ 2 := fun x =>
    (Fintype.sum_prod_type fun a : Fin n × Fin 4 =>
      ‖smear μ hρ x (op a.1 (qu a.2) (base hb))‖ ^ 2).symm
  rw [inner_lap, abs_neg]
  calc |∑ j, ∑ r, inner ℝ (smear μ hρ v (op j (qu r) (base hb)))
        (smear μ hρ w (op j (qu r) (base hb)))|
      = |∑ a : Fin n × Fin 4, inner ℝ (smear μ hρ v (op a.1 (qu a.2) (base hb)))
        (smear μ hρ w (op a.1 (qu a.2) (base hb)))| := by rw [Fintype.sum_prod_type]
    _ ≤ ∑ a : Fin n × Fin 4, ‖smear μ hρ v (op a.1 (qu a.2) (base hb))‖ *
        ‖smear μ hρ w (op a.1 (qu a.2) (base hb))‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => abs_real_inner_le_norm _ _)
    _ ≤ √(energy μ hb hρ v) * √(energy μ hb hρ w) := by
      rw [h1 v, h1 w]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(energy μ hb hρ v) * ‖smear μ hρ w (lap op (base hb))‖ :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.2 ⟨norm_nonneg _, energy_le μ hb hρ hn w⟩) (Real.sqrt_nonneg _)

/-- If the average over the Laplacian of `β` kills `v`, the average of `v` over `β` is fixed. -/
theorem fixed_of_lap (hn : 1 ≤ n) (v : H) (h : smear μ hρ v (lap op (base hb)) = 0)
    (g : hypGroup ℍ[ℝ] n) : ρ g (smear μ hρ v (base hb)) = smear μ hρ v (base hb) := by
  have h1 : energy μ hb hρ v = 0 := by
    have h2 := inner_lap μ hb hρ v v
    rw [h, inner_zero_right] at h2
    simp only [real_inner_self_eq_norm_sq] at h2
    exact (neg_eq_zero.1 h2.symm)
  have h3 : ∀ j r, smear μ hρ v (op j (qu r) (base hb)) = 0 := fun j r => by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun r _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).1 h4 r (Finset.mem_univ r)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  have h6 : ∀ j y, smear μ hρ v (op j y (base hb)) = 0 := fun j y => by
    rw [eq_sum_qu y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h3, smul_zero,
      add_zero]
  obtain ⟨u, hu, t, k, hk, rfl⟩ := exists_rot_mul hn g
  have h7 : smear μ hρ v (der (mvV u) (base hb)) = 0 := by
    rw [mvV, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ => h6 j (u j)
  have hk' : k⁻¹ • (0 : Hyp ℍ[ℝ] n) = 0 := by
    rw [inv_smul_eq_iff, hk]
  have h8 : ρ k (smear μ hρ v (base hb)) = smear μ hρ v (base hb) := by
    rw [smear_apply, map_avg]
    congr 1
    funext x
    change b (‖col (k⁻¹ * x) 0‖ ^ 2) = b (‖col x 0‖ ^ 2)
    rw [norm_col_of_fix hk']
  rw [map_mul]
  change ρ (rot u hu t) (ρ k _) = _
  rw [h8, rot_smear μ hρ hu v (base hb) h7]

end Rep

/-! ### The fixed vector -/

/-- **Property (T) of `Sp(n,1)`, `2 ≤ n`.** There are a compact set `K` and a constant `C` such that
for every strongly continuous representation by isometries of a real Hilbert space, a vector that is
moved by at most `s` by the elements of `K` has a fixed vector at distance at most `C s`.

This is for a Haar measure that is also right invariant. Every Haar measure on this group is, by
`isMulRightInvariant_of_isUniformLattice`; the statement without a measure is `kazhdan_Sp_n_1`. -/
theorem exists_fixed (hn : 2 ≤ n) [MeasurableSpace (hypGroup ℍ[ℝ] n)]
    [BorelSpace (hypGroup ℍ[ℝ] n)] (μ : Measure (hypGroup ℍ[ℝ] n)) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] :
    ∃ (K : Set (hypGroup ℍ[ℝ] n)) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (ρ : hypGroup ℍ[ℝ] n →* (H ≃ₗᵢ[ℝ] H)) (_ : ∀ v, Continuous fun g => ρ g v) (v : H) (s : ℝ),
        0 ≤ s → (∀ g ∈ K, ‖ρ g v - v‖ ≤ s) → ∃ u : H, ‖u - v‖ ≤ C * s ∧ ∀ g, ρ g u = u := by
  obtain ⟨b, hb, hb0, hbI⟩ := exists_profile (n := n) μ
  obtain ⟨R, hR⟩ := (mem_test.1 (base (n := n) hb).2).2
  set N : ℝ := ∑ j : Fin n, ∑ r, (∫ g, |fn (op j (qu r) (base hb)) g| ∂μ) ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC := Real.sqrt_nonneg N
  refine ⟨{g | ‖g.1.1 0 0‖ ≤ R}, √N + 2, isCompact_setOf_norm_entry_le R, by linarith, ?_⟩
  intro H _ _ _ ρ hρ v ε hε0 hsmall
  -- the support of the functions lies in the compact set
  have hs : ∀ φ : Test n, (∀ c, R < ‖c 0‖ → φ.1 c = 0) → ∀ g, fn φ g ≠ 0 → ‖ρ g v - v‖ ≤ ε :=
    fun φ hφ g hg => hsmall g (by
      by_contra h
      have h' : ¬‖g.1.1 0 0‖ ≤ R := h
      exact hg (hφ _ (not_le.1 h')))
  have habs : ∫ g, |fn (base (n := n) hb) g| ∂μ = 1 := by
    exact (integral_congr_ae (Filter.Eventually.of_forall fun g => abs_of_nonneg (hb0 _))).trans hbI
  -- the average `B` over `β`
  let B : H →L[ℝ] H :=
    avgL μ ρ hρ (continuous_fn (base hb)) (hasCompactSupport_fn (base hb))
  have hB : ∀ x, ‖B x‖ ≤ ‖x‖ := fun x => by
    have h1 := norm_avg_le (μ := μ) (ρ := ρ) (continuous_fn (base hb))
      (hasCompactSupport_fn (base hb)) x
    rwa [habs, one_mul] at h1
  have hBv : ‖B v - v‖ ≤ ε := by
    have h1 := norm_avg_sub_le (μ := μ) hρ (continuous_fn (base hb))
      (hasCompactSupport_fn (base hb)) v (hs _ hR)
    rwa [habs, one_mul, hbI, one_smul] at h1
  -- the derivatives are small
  have hder : ∀ j r, ‖smear μ hρ v (op j (qu r) (base hb))‖ ≤
      (∫ g, |fn (op j (qu r) (base hb)) g| ∂μ) * ε := fun j r => by
    have h1 : ∫ g, fn (op j (qu r) (base hb)) g ∂μ = 0 := by
      have h2 : qu r ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_qu]; exact one_ne_zero)
      obtain ⟨u, hu, h3⟩ := mv_eq_smul j h2
      rw [op_apply, h3, norm_qu, one_smul]
      exact integral_fn_der μ hu _
    have h4 := norm_avg_sub_le (μ := μ) hρ (continuous_fn (op j (qu r) (base hb)))
      (hasCompactSupport_fn _) v (hs _ (der_vanish hR _))
    rwa [h1, zero_smul, sub_zero] at h4
  have hE : √(energy μ hb hρ v) ≤ √N * ε := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hC hε0, ?_⟩
    rw [mul_pow, Real.sq_sqrt hN0, hN, energy, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hder j r) 2
  -- the average `S` over the Laplacian of `β`
  let S : H →L[ℝ] H :=
    avgL μ ρ hρ (continuous_fn (lap op (base hb))) (hasCompactSupport_fn (lap op (base hb)))
  have hS : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y) := fun x y =>
    avg_adjoint (continuous_fn (base hb)) (hasCompactSupport_fn (base hb)) (fn_base_inv hb) hbI hρ
      (continuous_fn _) (hasCompactSupport_fn _) (fn_lap_inv hb) x y
  obtain ⟨f₂, hf₂, hnear⟩ := exists_near_ker S hS (B v) (mul_nonneg hC hε0) fun w =>
    (abs_inner_lap_le μ hb hρ hn v w).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  refine ⟨B f₂, ?_, fixed_of_lap μ hb hρ (by omega) f₂ hf₂⟩
  have h1 : B f₂ - v = (B (B v - v) - B (B v - f₂)) + (B v - v) := by
    rw [map_sub, map_sub]
    abel
  calc ‖B f₂ - v‖ = ‖(B (B v - v) - B (B v - f₂)) + (B v - v)‖ := by rw [h1]
    _ ≤ ‖B (B v - v)‖ + ‖B (B v - f₂)‖ + ‖B v - v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ε + √N * ε + ε :=
      add_le_add (add_le_add ((hB _).trans hBv) ((hB _).trans hnear)) hBv
    _ = (√N + 2) * ε := by ring

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
