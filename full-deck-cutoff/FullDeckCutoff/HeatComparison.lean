/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import FullDeckCutoff.GoldenThompson
public import FullDeckCutoff.LowLayers
public import FullDeckCutoff.Octopus

/-!
# The deck whose rates are the heat kernel of one card

The inequality of Hermon, Kozma and Salez: for all symmetric rates `w` and all `s ≥ 0`, the energy of the deck with the
rates `cardHeat w s` is at most `s` times the energy of the deck with the rates `w`. It follows from the octopus
inequality: one step replaces a symmetric stochastic matrix `P` by `P * P` and at most doubles the energy, and
`cardHeat w s` is the power `2 ^ m` of `cardHeat w (s / 2 ^ m)`.

The proof follows `HeatKernelComparison.lean` of google-deepmind/formal-papers (Copyright (c) 2026 The PaperLib
contributors, Apache 2.0), written for functions of the deck.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology
open Matrix
open Equiv (Perm swap)
open scoped InnerProductSpace

namespace FullDeckCutoff

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### The octopus inequality for functions of the deck -/

/-- The energy of one pair of places. -/
def pairEnergy (f : Perm V → ℝ) (x y : V) : ℝ := ∑ σ, f σ * (f σ - f (σ * swap x y))

lemma pairEnergy_self (f : Perm V → ℝ) (x : V) : pairEnergy f x x = 0 := by
  rw [pairEnergy]
  exact Finset.sum_eq_zero fun σ _ => by rw [mul_swap_self, sub_self, mul_zero]

lemma pairEnergy_comm (f : Perm V → ℝ) (x y : V) : pairEnergy f x y = pairEnergy f y x := by
  simp only [pairEnergy, Equiv.swap_comm x y]

lemma deckLap_energy_eq (w : V → V → ℝ) (f : Perm V → ℝ) :
    f ⬝ᵥ (deckLap w *ᵥ f) = (1 / 2) * ∑ x, ∑ y, w x y * pairEnergy f x y := by
  rw [deckLap_energy]
  have h : ∀ x y, w x y * pairEnergy f x y =
      (1 / 2) * (w x y * ∑ σ, (f σ - f (σ * swap x y)) ^ 2) := by
    intro x y
    rw [pairEnergy, sum_mul_sub_swap]; ring
  simp only [h, ← Finset.mul_sum]
  ring

/-- The symmetric group acts on the functions of the deck by moving the cards. -/
def moveCards : Perm V →* (EuclideanSpace ℝ (Perm V) →ₗ[ℝ] EuclideanSpace ℝ (Perm V)) where
  toFun π :=
    { toFun := fun f => WithLp.toLp 2 fun σ => f (σ * π)
      map_add' := fun f g => by ext σ; simp
      map_smul' := fun r f => by ext σ; simp }
  map_one' := by ext f σ; simp
  map_mul' := fun π ρ => by ext f σ; simp [mul_assoc]

lemma moveCards_apply (π : Perm V) (f : EuclideanSpace ℝ (Perm V)) (σ : Perm V) :
    moveCards π f σ = f (σ * π) := rfl

lemma inner_eq_sum (f g : EuclideanSpace ℝ (Perm V)) : ⟪f, g⟫_ℝ = ∑ σ, f σ * g σ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun σ _ => by simp [mul_comm]

lemma moveCards_inner (π : Perm V) (f g : EuclideanSpace ℝ (Perm V)) :
    ⟪moveCards π f, moveCards π g⟫_ℝ = ⟪f, g⟫_ℝ := by
  rw [inner_eq_sum, inner_eq_sum]
  exact Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => rfl

lemma inner_one_sub_moveCards (f : Perm V → ℝ) (x y : V) :
    ⟪(WithLp.toLp 2 f : EuclideanSpace ℝ (Perm V)), (1 - moveCards (swap x y)) (WithLp.toLp 2 f)⟫_ℝ =
      pairEnergy f x y := by
  rw [inner_eq_sum]
  exact Finset.sum_congr rfl fun σ _ => rfl

/-- The octopus inequality for a function of the deck. -/
lemma octopus_pairEnergy (f : Perm V → ℝ) (k : V) {c : V → ℝ} (hc : ∀ x, x ≠ k → 0 ≤ c x) :
    ∑ x ∈ Finset.univ.erase k, ∑ y ∈ Finset.univ.erase k, c x * c y * pairEnergy f x y ≤
      2 * (∑ x ∈ Finset.univ.erase k, c x) * ∑ x ∈ Finset.univ.erase k, c x * pairEnergy f k x := by
  have h := OctopusInequality.octopus_sum_erase (moveCards (V := V)) moveCards_inner k hc (WithLp.toLp 2 f)
  simpa only [inner_one_sub_moveCards] using h

/-! ### One step of squaring -/

/-- For a symmetric stochastic matrix `P` the energy with the rates `P * P` is at most twice the energy with the rates
`P`. -/
lemma sum_sq_pairEnergy_le (f : Perm V → ℝ) {P : Matrix V V ℝ} (hPs : ∀ x y, P x y = P y x)
    (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1) :
    ∑ x, ∑ y, (P * P) x y * pairEnergy f x y ≤ 2 * ∑ x, ∑ y, P x y * pairEnergy f x y := by
  -- the pairs of jumps that start at the same place `k`
  have hstep : ∀ k, ∑ x, ∑ y, P k x * P k y * pairEnergy f x y ≤ 2 * ∑ x, P k x * pairEnergy f k x := by
    intro k
    set S : ℝ := ∑ x ∈ Finset.univ.erase k, P k x * pairEnergy f k x with hS
    have hstar : ∑ x, P k x * pairEnergy f k x = S := by
      rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), pairEnergy_self, mul_zero, zero_add]
    have hrow : ∑ x ∈ Finset.univ.erase k, P k x = 1 - P k k := by
      have h1 := hP1 k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h1
      linarith
    have hsplit : ∑ x, ∑ y, P k x * P k y * pairEnergy f x y =
        (∑ x ∈ Finset.univ.erase k, ∑ y ∈ Finset.univ.erase k, P k x * P k y * pairEnergy f x y) +
          2 * P k k * S := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have h1 : ∑ y, P k k * P k y * pairEnergy f k y = P k k * S := by
        rw [← hstar, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      have h2 : ∑ x ∈ Finset.univ.erase k, ∑ y, P k x * P k y * pairEnergy f x y =
          P k k * S +
            ∑ x ∈ Finset.univ.erase k, ∑ y ∈ Finset.univ.erase k, P k x * P k y * pairEnergy f x y := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), pairEnergy_comm f x k]
        ring
      rw [h1, h2]; ring
    have hoct := octopus_pairEnergy f k (c := fun x => P k x) fun x _ => hP0 k x
    rw [hrow, ← hS] at hoct
    rw [hsplit, hstar]
    linarith
  have hleft : ∑ x, ∑ y, (P * P) x y * pairEnergy f x y =
      ∑ k, ∑ x, ∑ y, P k x * P k y * pairEnergy f x y := by
    have h1 : ∀ x y, (P * P) x y * pairEnergy f x y = ∑ k, P k x * P k y * pairEnergy f x y := by
      intro x y
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [hPs x k]
    simp only [h1]
    calc _ = ∑ x, ∑ k, ∑ y, P k x * P k y * pairEnergy f x y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hleft, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hstep k

/-! ### The heat kernel -/

lemma cardHeat_zero (w : V → V → ℝ) : cardHeat w 0 = 1 := by
  rw [cardHeat, neg_zero, zero_smul, NormedSpace.exp_zero]

/-- `m` steps of squaring. -/
lemma sum_cardHeat_pairEnergy_le {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    (hw0 : ∀ x y, 0 ≤ w x y) {t : ℝ} (ht : 0 ≤ t) (f : Perm V → ℝ) (m : ℕ) :
    ∑ x, ∑ y, cardHeat w (2 ^ m * t) x y * pairEnergy f x y ≤
      2 ^ m * ∑ x, ∑ y, cardHeat w t x y * pairEnergy f x y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : cardHeat w (2 ^ (m + 1) * t) = cardHeat w (2 ^ m * t) * cardHeat w (2 ^ m * t) := by
      rw [← cardHeat_add]; congr 1; ring
    have h2 := sum_sq_pairEnergy_le f (P := cardHeat w (2 ^ m * t))
      (fun x y => (cardHeat_isSymm hw _).apply y x) (cardHeat_nonneg hw0 (by positivity))
      (sum_cardHeat w _)
    rw [h1]
    refine h2.trans ?_
    rw [pow_succ']
    linarith

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
/-- The derivative of one entry of `exp (r A)` at `r = 0`. -/
lemma hasDerivAt_exp_smul_entry (A : Matrix V V ℝ) (x y : V) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A) x y) (A x y) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A)) A 0 := hasDerivAt_exp_smul_zero A
  let L : Matrix V V ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt 0 h1

/-- For small times the heat kernel is given by the rates. -/
lemma tendsto_mul_cardHeat (w : V → V → ℝ) (t : ℝ) {x y : V} (hxy : x ≠ y) :
    Tendsto (fun m : ℕ => (2 : ℝ) ^ m * cardHeat w (t / 2 ^ m) x y) atTop (𝓝 (t * w x y)) := by
  have hderiv : HasDerivAt (fun r : ℝ => cardHeat w (r * t) x y) (t * w x y) 0 := by
    have h1 := hasDerivAt_exp_smul_entry (-t • lapMatrix w) x y
    have h2 : (-t • lapMatrix w) x y = t * w x y := by
      simp only [lapMatrix, Matrix.smul_apply, Matrix.of_apply, if_neg hxy, zero_sub, smul_eq_mul,
        neg_mul_neg]
    rw [h2] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    change NormedSpace.exp (-(r * t) • lapMatrix w) x y = NormedSpace.exp (r • -t • lapMatrix w) x y
    rw [smul_smul, mul_neg]
  have h0 : cardHeat w (0 * t) x y = 0 := by
    rw [zero_mul, cardHeat_zero, Matrix.one_apply_ne hxy]
  have hseq : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h1 := hderiv.tendsto_slope_zero_right.comp hseq
  refine h1.congr fun m => ?_
  simp only [Function.comp_apply, zero_add, inv_inv, smul_eq_mul]
  rw [h0, sub_zero, inv_mul_eq_div]

/-- **The inequality of Hermon, Kozma and Salez.** -/
theorem heatComparison {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (hw0 : ∀ x y, 0 ≤ w x y) :
    HeatComparison w := by
  intro t ht f
  rw [deckLap_energy_eq, deckLap_energy_eq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hbound : ∀ m : ℕ, ∑ x, ∑ y, cardHeat w t x y * pairEnergy f x y ≤
      ∑ x, ∑ y, (2 : ℝ) ^ m * cardHeat w (t / 2 ^ m) x y * pairEnergy f x y := by
    intro m
    have h1 := sum_cardHeat_pairEnergy_le hw hw0 (by positivity : 0 ≤ t / 2 ^ m) f m
    have h2 : (2 : ℝ) ^ m * (t / 2 ^ m) = t := by field_simp
    rw [h2] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [Finset.mul_sum, mul_assoc]
  have hlim : Tendsto (fun m : ℕ => ∑ x, ∑ y, (2 : ℝ) ^ m * cardHeat w (t / 2 ^ m) x y * pairEnergy f x y)
      atTop (𝓝 (t * ∑ x, ∑ y, w x y * pairEnergy f x y)) := by
    have h1 : t * ∑ x, ∑ y, w x y * pairEnergy f x y =
        ∑ x, ∑ y, t * w x y * pairEnergy f x y := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [h1]
    refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_
    rcases eq_or_ne x y with rfl | hxy
    · simp only [pairEnergy_self, mul_zero]; exact tendsto_const_nhds
    · exact (tendsto_mul_cardHeat w t hxy).mul_const _
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

end

end FullDeckCutoff
