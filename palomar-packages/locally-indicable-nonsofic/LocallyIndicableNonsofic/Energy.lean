/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Mix

/-!
# Energies and good lists

For a finite family `u` of unitaries, `energy u Z` is the root of the sum of the squared displacements `|uₛ Z uₛ* - Z|²`.
It is subadditive on products of bounded lists and averages in squares over mixtures, so no estimate sees the number of entries.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace LocallyIndicableNonsofic

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {σ ι κ : Type*} [Fintype σ] [Fintype ι] [Fintype κ]

/-- Squared energy of a list. -/
def esq (u : σ → UMat d) (Z : ι → Mat d) : ℝ := ∑ s, lsq (lconj (u s) Z - Z)
/-- Energy of a list. -/
def energy (u : σ → UMat d) (Z : ι → Mat d) : ℝ := √(esq u Z)
/-- The list of all displacements. -/
def edisp (u : σ → UMat d) (Z : ι → Mat d) : σ × ι → Mat d := lcat fun s => lconj (u s) Z - Z

/-- Symmetric full lists of energy at most `α`. -/
def Good (u : σ → UMat d) (α : ℝ) (Z : ι → Mat d) : Prop := LSym Z ∧ Full Z ∧ energy u Z ≤ α

theorem esq_eq (u : σ → UMat d) (Z : ι → Mat d) : esq u Z = lsq (edisp u Z) := (lsq_lcat _).symm
theorem energy_eq (u : σ → UMat d) (Z : ι → Mat d) : energy u Z = lnorm (edisp u Z) := by
  rw [energy, esq_eq, lnorm]
theorem esq_nonneg (u : σ → UMat d) (Z : ι → Mat d) : 0 ≤ esq u Z := Finset.sum_nonneg fun _ _ => lsq_nonneg _
theorem energy_nonneg (u : σ → UMat d) (Z : ι → Mat d) : 0 ≤ energy u Z := Real.sqrt_nonneg _
theorem energy_sq (u : σ → UMat d) (Z : ι → Mat d) : energy u Z ^ 2 = esq u Z := Real.sq_sqrt (esq_nonneg u Z)

theorem edisp_sub (u : σ → UMat d) (X Y : ι → Mat d) : edisp u X - edisp u Y = edisp u (X - Y) := by
  ext p : 1; simp only [edisp, lcat, Pi.sub_apply, lconj_sub]; abel

theorem lnorm_disp_le (u : UMat d) (X : ι → Mat d) : lnorm (lconj u X - X) ≤ 2 * lnorm X := by
  have := lnorm_add_le (lconj u X) (-X)
  rw [lnorm_neg, lnorm_lconj, ← sub_eq_add_neg] at this; linarith

/-- Energy is Lipschitz, with a constant depending only on the number of generators. -/
theorem energy_le_add (u : σ → UMat d) (X Y : ι → Mat d) :
    energy u X ≤ energy u Y + 2 * Fintype.card σ * lnorm (X - Y) := by
  have h1 : energy u X ≤ energy u Y + energy u (X - Y) := by
    simp only [energy_eq, ← edisp_sub]; exact lnorm_le_add _ _
  have h2 : energy u (X - Y) ≤ 2 * Fintype.card σ * lnorm (X - Y) := by
    refine Real.sqrt_le_iff.2 ⟨by have := lnorm_nonneg (X - Y); positivity, ?_⟩
    have : esq u (X - Y) ≤ Fintype.card σ * (2 * lnorm (X - Y)) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
      rw [← lnorm_sq]; exact pow_le_pow_left₀ (lnorm_nonneg _) (lnorm_disp_le _ _) 2
    refine this.trans ?_
    have hc : (Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    calc (Fintype.card σ : ℝ) * (2 * lnorm (X - Y)) ^ 2 ≤ (Fintype.card σ : ℝ) ^ 2 * (2 * lnorm (X - Y)) ^ 2 := by gcongr
      _ = (2 * Fintype.card σ * lnorm (X - Y)) ^ 2 := by ring
  linarith

/-! ## Mixtures -/

theorem esq_rsmul (u : σ → UMat d) (c : ℝ) (Z : ι → Mat d) : esq u (c • Z) = c ^ 2 * esq u Z := by
  simp only [esq, Finset.mul_sum, lconj_rsmul, ← smul_sub, lsq_rsmul]
theorem esq_lcat (u : σ → UMat d) (X : κ → ι → Mat d) : esq u (lcat X) = ∑ k, esq u (X k) := by
  simp only [esq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← lsq_lcat]; rfl
theorem energy_lavg_le (u : σ → UMat d) {X : κ → ι → Mat d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ k, energy u (X k) ≤ r) :
    energy u (lavg X) ≤ r := by
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [lavg, esq_rsmul, inv_sqrt_card_sq, esq_lcat]
  have h1 : ∑ k, esq u (X k) ≤ Fintype.card κ * r ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    rw [← energy_sq]; exact pow_le_pow_left₀ (energy_nonneg _ _) (h k) 2
  calc _ ≤ (Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ * r ^ 2) := by gcongr
    _ = ((Fintype.card κ : ℝ)⁻¹ * Fintype.card κ) * r ^ 2 := by ring
    _ ≤ 1 * r ^ 2 := by gcongr; exact inv_mul_le_one
    _ = r ^ 2 := one_mul _

/-! ## Good lists -/

theorem esq_congr (u : σ → UMat d) {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : esq u X = esq u Y := by
  refine Finset.sum_congr rfl fun s _ => lsq_congr ?_
  exact cov_map_congr (conjLin (u s) - LinearMap.id) h
theorem LSym.congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) (hX : LSym X) : LSym Y := by
  ext p q; rw [cov_ladj, ← h, ← cov_ladj, hX]
theorem Good.congr {u : σ → UMat d} {α : ℝ} {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) (hX : Good u α X) :
    Good u α Y :=
  ⟨hX.1.congr h, ⟨by rw [← gramR_congr h, hX.2.1.1], by rw [← gramL_congr h, hX.2.1.2]⟩,
    by rw [energy, ← esq_congr u h]; exact hX.2.2⟩
theorem Good.one (u : σ → UMat d) {α : ℝ} (hα : 0 ≤ α) : Good u α (fun _ : Unit => (1 : Mat d)) := by
  refine ⟨LSym.herm conjTranspose_one, by simpa using Full.unit (1 : UMat d), ?_⟩
  have : esq u (fun _ : Unit => (1 : Mat d)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have : lconj (u s) (fun _ : Unit => (1 : Mat d)) - (fun _ => 1) = 0 := by
      ext i : 1; simp [lconj, coe_mul_conjTranspose]
    rw [this, ← lnorm_sq, lnorm_zero]; norm_num
  rw [energy, this, Real.sqrt_zero]; exact hα

end

end LocallyIndicableNonsofic
