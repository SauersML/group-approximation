/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Spins
public import ColdIsingPlusStart.Ising.Torus.Defs

/-!
# The weight on the torus as the weight of an Ising model on a graph

* `pairs b`: the weight of `FiniteMarkov.pairWeight`, with the bonds of the torus as edges, the same
  coupling `b` at each edge, and no field.
* `pairs_eq`: it is the weight of `Torus.weight` times a number that does not depend on the
  configuration.  So the equilibrium (`gibbs_eq`) and the dynamics (`glauber_eq`) are the same.
* `rule_weight_le`: a spin is more often plus if there are more plus spins around it.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Torus

noncomputable section

variable {d n : ℕ} [NeZero n]

/-- The weight as that of an Ising model on a graph, without a field. -/
def pairs (b : ℝ) : Config d n → ℝ :=
  pairWeight (E := Bond d n) Prod.fst tip (fun _ ↦ b) fun _ ↦ 0

theorem pairs_pos (b : ℝ) (σ : Config d n) : 0 < pairs b σ :=
  pairWeight_pos _ _ _ _ σ

theorem weight_pos (b : ℝ) (σ : Config d n) : 0 < weight b σ :=
  Real.exp_pos _

/-- The two weights are proportional. -/
theorem pairs_eq (b : ℝ) (σ : Config d n) :
    pairs b σ = Real.exp (b * Fintype.card (Bond d n)) * weight b σ := by
  have h : pairs b σ = Real.exp (∑ e : Bond d n, b * (if σ e.1 = σ (tip e) then 1 else 0) +
      ∑ v : Site d n, 0 * spinAt v σ) := rfl
  have h1 : ∀ e : Bond d n, b * (if σ e.1 = σ (tip e) then (1 : ℝ) else 0) =
      b * (1 - if σ e.1 ≠ σ (tip e) then 1 else 0) := by
    intro e
    by_cases h' : σ e.1 = σ (tip e)
    · rw [ite_eq_left h', ite_eq_right fun h2 : σ e.1 ≠ σ (tip e) ↦ h2 h', sub_zero]
    · rw [ite_eq_right h', ite_eq_left (show σ e.1 ≠ σ (tip e) from h'), sub_self]
  have h2 : ∑ e : Bond d n, (if σ e.1 ≠ σ (tip e) then (1 : ℝ) else 0) = (unequal σ).card :=
    sum_boole _ _
  have h3 : ∑ v : Site d n, 0 * spinAt v σ = 0 := sum_eq_zero fun v _ ↦ zero_mul _
  unfold weight
  rw [h, h3, sum_congr rfl fun e _ ↦ h1 e, ← mul_sum, sum_sub_distrib, h2, sum_const, card_univ,
    nsmul_eq_mul, ← Real.exp_add]
  congr 1
  ring

theorem gibbs_eq (b : ℝ) : gibbs (d := d) (n := n) b = normalized (pairs b) :=
  (Spins.normalized_const_mul (Real.exp_pos _) (pairs_eq b)).symm

theorem rule_pairs (b : ℝ) : rule (pairs (d := d) (n := n) b) = rule (weight b) :=
  Spins.rule_const_mul (Real.exp_pos _) (pairs_eq b)

theorem glauber_eq (b : ℝ) : glauber (d := d) (n := n) b = heatBath (rule (pairs b)) :=
  congrArg heatBath (rule_pairs b).symm

/-- A spin is more often plus if there are more plus spins around it. -/
theorem rule_weight_le {b : ℝ} (hb : 0 ≤ b) {σ τ : Config d n} (h : σ ≤ τ) (v : Site d n) :
    rule (weight b) σ v ≤ rule (weight b) τ v := by
  rw [← rule_pairs]
  exact rule_pairWeight_le Prod.fst tip (fun _ ↦ hb) (fun _ ↦ le_rfl) h v

/-- The lattice condition for the equilibrium. -/
theorem gibbs_lattice {b : ℝ} (hb : 0 ≤ b) (σ τ : Config d n) :
    gibbs b σ * gibbs b τ ≤ gibbs b (σ ⊓ τ) * gibbs b (σ ⊔ τ) := by
  rw [gibbs_eq]
  exact normalized_lattice (pairs_pos b) (pairs_pos b)
    (pairWeight_lattice Prod.fst tip (fun _ ↦ hb) fun _ ↦ le_rfl) σ τ

theorem isProbability_gibbs (b : ℝ) : IsProbability (gibbs (d := d) (n := n) b) :=
  isProbability_normalized (weight_pos b)

theorem isGenerator_glauber (b : ℝ) : IsGenerator (glauber (d := d) (n := n) b) :=
  isGenerator_heatBath fun σ v ↦ rule_mem (weight_pos b) σ v

/-- The dynamics is reversible for the equilibrium. -/
theorem reversible_gibbs (b : ℝ) :
    Reversible (gibbs (d := d) (n := n) b) (glauber b) := by
  intro σ τ
  have h : weight b σ * glauber b σ τ = weight b τ * glauber b τ σ :=
    reversible_heatBath (weight_pos b) σ τ
  have h1 : ∀ ρ : Config d n, gibbs b ρ = weight b ρ / ∑ ρ', weight b ρ' := fun _ ↦ rfl
  rw [h1, h1, div_mul_eq_mul_div, div_mul_eq_mul_div, h]

end

end ColdIsing.Torus
