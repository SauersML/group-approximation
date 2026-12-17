/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.MarkovChain.Monotone

/-!
# Attractive weights: correlations, comparison, and the Ising model

* `mean_mul_mean_le`: under a law with the lattice condition of Fortuin, Kasteleyn and Ginibre,
  increasing functions are positively correlated.  Mathlib has the inequality for nonnegative
  functions (`fkg`); here the functions are arbitrary.
* `mean_le_mean_of_lattice`: Holley's comparison of two laws, for arbitrary increasing functions.
* `pairWeight a b J h`: the weight of the Ising model on a finite graph with the edges
  `(a e, b e)`, the couplings `J e` and the fields `h v`.  If the couplings are nonnegative and the
  fields increase, the lattice condition holds (`pairWeight_lattice`).  A boundary condition is a
  field at the sites next to the boundary.
* `mean_pairWeight_mono`, `rule_pairWeight_le`: so the equilibrium and the heat bath dynamics are
  increasing in the fields.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteMarkov

/-! ## Correlation inequalities -/

section Lattice

variable {L : Type*} [DistribLattice L] [Fintype L]

omit [DistribLattice L] in
theorem mean_sub_const {μ : L → ℝ} (hμ : IsProbability μ) (f : L → ℝ) (c : ℝ) :
    mean μ (fun x ↦ f x - c) = mean μ f - c := by
  simp only [mean, mul_sub, sum_sub_distrib, ← sum_mul, hμ.sum_eq_one, one_mul]

/-- **Increasing functions are positively correlated**, if the law satisfies the lattice
condition. -/
theorem mean_mul_mean_le [OrderBot L] {μ : L → ℝ} (hμ : IsProbability μ)
    (hlat : ∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)) {f g : L → ℝ} (hf : Monotone f)
    (hg : Monotone g) : mean μ f * mean μ g ≤ mean μ fun x ↦ f x * g x := by
  have h := fkg (μ := μ) (f := fun x ↦ f x - f ⊥) (g := fun x ↦ g x - g ⊥) hμ.nonneg
    (fun x ↦ sub_nonneg.2 (hf bot_le)) (fun x ↦ sub_nonneg.2 (hg bot_le))
    (fun x y hxy ↦ sub_le_sub_right (hf hxy) _) (fun x y hxy ↦ sub_le_sub_right (hg hxy) _) hlat
  have h1 : ∑ x, μ x * (f x - f ⊥) = mean μ f - f ⊥ := mean_sub_const hμ f _
  have h2 : ∑ x, μ x * (g x - g ⊥) = mean μ g - g ⊥ := mean_sub_const hμ g _
  have h3 : ∑ x, μ x * ((f x - f ⊥) * (g x - g ⊥)) =
      (mean μ fun x ↦ f x * g x) - g ⊥ * mean μ f - f ⊥ * mean μ g + f ⊥ * g ⊥ * ∑ x, μ x := by
    simp only [mean, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2, h3, hμ.sum_eq_one] at h
  linarith

/-- **Holley's comparison** of two laws. -/
theorem mean_le_mean_of_lattice [OrderBot L] {μ ν : L → ℝ} (hμ : IsProbability μ)
    (hν : IsProbability ν) (hlat : ∀ x y, μ x * ν y ≤ μ (x ⊓ y) * ν (x ⊔ y)) {f : L → ℝ}
    (hf : Monotone f) : mean μ f ≤ mean ν f := by
  have h := holley (μ := fun x ↦ f x - f ⊥) (f := μ) (g := ν)
    (fun x ↦ sub_nonneg.2 (hf bot_le)) hμ.nonneg hν.nonneg
    (fun x y hxy ↦ sub_le_sub_right (hf hxy) _) (hμ.sum_eq_one.trans hν.sum_eq_one.symm) hlat
  have h1 := mean_sub_const hμ f (f ⊥)
  have h2 := mean_sub_const hν f (f ⊥)
  have h3 : ∑ x, (f x - f ⊥) * μ x = mean μ fun x ↦ f x - f ⊥ :=
    sum_congr rfl fun x _ ↦ mul_comm _ _
  have h4 : ∑ x, (f x - f ⊥) * ν x = mean ν fun x ↦ f x - f ⊥ :=
    sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [h3, h4, h1, h2] at h
  linarith

end Lattice

/-! ## Normalized weights -/

/-- The probability proportional to the weight `w`. -/
noncomputable def normalized {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (x : Ω) : ℝ :=
  w x / ∑ y, w y

theorem isProbability_normalized {Ω : Type*} [Fintype Ω] [Nonempty Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 < w x) : IsProbability (normalized w) where
  nonneg x := div_nonneg (hw x).le (sum_nonneg fun y _ ↦ (hw y).le)
  sum_eq_one := by
    have h : 0 < ∑ y, w y := sum_pos (fun y _ ↦ hw y) univ_nonempty
    simp only [normalized]
    rw [← sum_div, div_self h.ne']

theorem normalized_lattice {L : Type*} [Lattice L] [Fintype L] {w w' : L → ℝ}
    (hw : ∀ x, 0 < w x) (hw' : ∀ x, 0 < w' x)
    (h : ∀ x y, w x * w' y ≤ w (x ⊓ y) * w' (x ⊔ y)) (x y : L) :
    normalized w x * normalized w' y ≤ normalized w (x ⊓ y) * normalized w' (x ⊔ y) := by
  have h1 : 0 ≤ ∑ z, w z := sum_nonneg fun z _ ↦ (hw z).le
  have h2 : 0 ≤ ∑ z, w' z := sum_nonneg fun z _ ↦ (hw' z).le
  simp only [normalized]
  rw [div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (h x y) (mul_nonneg h1 h2)

/-! ## The Ising model on a finite graph -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The weight of the Ising model: each edge `e` with equal spins at its ends `a e` and `b e` counts
`J e`, and each site `v` with the spin `true` counts `h v`. -/
noncomputable def pairWeight (a b : E → V) (J : E → ℝ) (h : V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (∑ e, J e * (if σ (a e) = σ (b e) then 1 else 0) + ∑ v, h v * spinAt v σ)

omit [DecidableEq V] in
theorem pairWeight_pos (a b : E → V) (J : E → ℝ) (h : V → ℝ) (σ : V → Bool) :
    0 < pairWeight a b J h σ :=
  Real.exp_pos _

/-- Among four spins, taking minimum and maximum does not decrease the number of equal pairs. -/
theorem equal_pairs_le : ∀ p q r s : Bool,
    (if p = q then 1 else 0) + (if r = s then 1 else 0) ≤
      (if (p ⊓ r) = (q ⊓ s) then 1 else 0) + if (p ⊔ r) = (q ⊔ s) then 1 else 0 := by
  decide

theorem field_pairs_le {x y : ℝ} (hxy : x ≤ y) (p r : Bool) :
    x * (if p then 1 else 0) + y * (if r then 1 else 0) ≤
      x * (if (p ⊓ r) then 1 else 0) + y * if (p ⊔ r) then 1 else 0 := by
  have h1 : (if (p ⊓ r) then (1 : ℝ) else 0) = if p then (if r then 1 else 0) else 0 := by
    cases p <;> cases r <;> rfl
  have h2 : (if (p ⊔ r) then (1 : ℝ) else 0) = if p then 1 else if r then 1 else 0 := by
    cases p <;> cases r <;> rfl
  rw [h1, h2]
  split_ifs <;> linarith

omit [DecidableEq V] in
/-- **The lattice condition for the Ising model** with nonnegative couplings, for two fields. -/
theorem pairWeight_lattice (a b : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) {h h' : V → ℝ}
    (hh : ∀ v, h v ≤ h' v) (σ τ : V → Bool) :
    pairWeight a b J h σ * pairWeight a b J h' τ ≤
      pairWeight a b J h (σ ⊓ τ) * pairWeight a b J h' (σ ⊔ τ) := by
  have h1 : ∑ e, J e * (if σ (a e) = σ (b e) then (1 : ℝ) else 0) +
      ∑ e, J e * (if τ (a e) = τ (b e) then (1 : ℝ) else 0) ≤
      ∑ e, J e * (if (σ ⊓ τ) (a e) = (σ ⊓ τ) (b e) then (1 : ℝ) else 0) +
      ∑ e, J e * (if (σ ⊔ τ) (a e) = (σ ⊔ τ) (b e) then (1 : ℝ) else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hJ e)
    have h2 := equal_pairs_le (σ (a e)) (σ (b e)) (τ (a e)) (τ (b e))
    simp only [Pi.inf_apply, Pi.sup_apply]
    exact_mod_cast h2
  have h3 : ∑ v, h v * spinAt v σ + ∑ v, h' v * spinAt v τ ≤
      ∑ v, h v * spinAt v (σ ⊓ τ) + ∑ v, h' v * spinAt v (σ ⊔ τ) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun v _ ↦ field_pairs_le (hh v) (σ v) (τ v)
  unfold pairWeight
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The mean of an increasing function in the Ising model increases with the fields. -/
theorem mean_pairWeight_mono (a b : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) {h h' : V → ℝ}
    (hh : ∀ v, h v ≤ h' v) {f : (V → Bool) → ℝ} (hf : Monotone f) :
    mean (normalized (pairWeight a b J h)) f ≤ mean (normalized (pairWeight a b J h')) f :=
  mean_le_mean_of_lattice (isProbability_normalized (pairWeight_pos a b J h))
    (isProbability_normalized (pairWeight_pos a b J h'))
    (normalized_lattice (pairWeight_pos a b J h) (pairWeight_pos a b J h')
      (pairWeight_lattice a b hJ hh)) hf

/-- The heat bath rule of the Ising model increases with the spins and with the fields. -/
theorem rule_pairWeight_le (a b : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) {h h' : V → ℝ}
    (hh : ∀ v, h v ≤ h' v) {σ τ : V → Bool} (hστ : σ ≤ τ) (v : V) :
    rule (pairWeight a b J h) σ v ≤ rule (pairWeight a b J h') τ v :=
  rule_le (pairWeight_pos a b J h) (pairWeight_pos a b J h') (pairWeight_lattice a b hJ hh) hστ v

end FiniteMarkov
