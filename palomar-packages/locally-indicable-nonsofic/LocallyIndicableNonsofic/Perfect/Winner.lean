/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Perfect.Painting
public import LocallyIndicableNonsofic.PickSide
public import Mathlib

/-!
# Nobody wins on one side

In one of the two directions of the swap there is a quiet list against which no quiet list scores more than `1/2`.  A list is
quiet if it is full and symmetric and has energy at most `α`.

* `exists_quiet_side`: for one of the two directions `e` there is a quiet list `X` with `m_X(σᵉ Z) ≤ 1/2` for all
  quiet lists `Z`.  It may depend on the matrices which direction this is.  The minimax theorem is in `PickSide.lean`;
* `Rooms.exists_winner_view`: the view `V(X)` in this direction is quiet, so `m_X(σᵉ V(X)) ≤ 1/2`;
* `Rooms.contradiction`: so good rooms cannot exist.  This is the end of the proof, for one matrix size.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace LocallyIndicableNonsofic.Perfect

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-- **Nobody wins on one side.** -/
theorem exists_quiet_side {S : Type} [Fintype S] {d : ℕ} (g : S → UMat d) {α : ℝ} (hα : 0 ≤ α) (u : UMat d) :
    ∃ e : Bool, ∃ (ι : Type) (_ : Fintype ι) (x : ι → Mat d) (a : ι → ℝ), IsOrth x a ∧ Good g α x ∧
      ∀ {μ : Type} [Fintype μ] (D : μ → Mat d), Good g α D → sc x a (cov (lconj (side u e) D)) ≤ d / 2 := by
  obtain ⟨e, ι, _, v, a, hv, hG, hwin⟩ :=
    pick_side (fun b t => if b = true then g t else u * g t * u⁻¹) hα
  have h1 : (fun t => if true = true then g t else u * g t * u⁻¹) = g := funext fun t => ite_eq_left rfl
  have h2 : (fun t => if false = true then g t else u * g t * u⁻¹) = fun t => u * g t * u⁻¹ :=
    funext fun t => ite_eq_right Bool.false_ne_true
  cases e
  · -- the list is quiet for the programs on the other side
    have hG' : Good (fun t => u * g t * u⁻¹) α v := by rw [← h2]; exact hG
    have hwin' : ∀ {μ : Type} [Fintype μ] (D : μ → Mat d), Good g α D → sc v a (cov D) ≤ d / 2 :=
      fun {μ} _ D hD => hwin D (by
        show Good (fun t => if true = true then g t else u * g t * u⁻¹) α D
        rw [h1]; exact hD)
    refine ⟨false, ι, inferInstance, lconj u⁻¹ v, a, hv.lconj _, ⟨hG'.1.lconj _, hG'.2.1.lconj _, ?_⟩,
      fun {μ} _ D hD => ?_⟩
    · rw [energy_carry]
      have e1 : (fun t => (u⁻¹)⁻¹ * g t * u⁻¹) = fun t => u * g t * u⁻¹ := funext fun t => by rw [inv_inv]
      rw [e1]
      exact hG'.2.2
    · obtain ⟨τ, _, w, c, hw, hwD⟩ := exists_orth hD.1 hD.2.1
      rw [side_false, ← cov_lconj_congr u⁻¹ hwD, sc_lconj hv hw u⁻¹, hwD]
      exact hwin' D hD
  · have hG' : Good g α v := by rw [← h1]; exact hG
    refine ⟨true, ι, inferInstance, v, a, hv, hG', fun {μ} _ D hD => ?_⟩
    rw [side_true]
    refine hwin (lconj u D) ?_
    show Good (fun t => if false = true then g t else u * g t * u⁻¹) α (lconj u D)
    rw [h2]
    refine ⟨hD.1.lconj u, hD.2.1.lconj u, ?_⟩
    rw [energy_carry]
    have e1 : (fun t => u⁻¹ * (u * g t * u⁻¹) * u) = g := funext fun t => by group
    rw [e1]
    exact hD.2.2

namespace Rooms

variable {S : Type} [Fintype S] {d n N : ℕ} {K C ε : ℝ} {ω : ℂ} (R : Rooms S d n N K C ε ω)

/-- A quiet list that `σᵉ V(X)` does not beat. -/
theorem exists_winner_view {η α : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hn : 2 ≤ n) (hN : 0 < N)
    (hε : 0 ≤ ε) (hα : 0 ≤ α) (hKn : 100 * K ≤ n * η)
    (hnum : 100 * ε / (n * η) + 2 * (450 + 5 * Fintype.card S) * ε ^ 2 ≤ α ^ 2) :
    ∃ (e : Bool) (ι : Type) (_ : Fintype ι) (x : ι → Mat d) (a : ι → ℝ), IsOrth x a ∧ energy R.g x ≤ α ∧
      sc x a (cov (lconj (side R.u e) (R.view η x e))) ≤ d / 2 := by
  obtain ⟨e, ι, _, x, a, hx, hG, hwin⟩ := exists_quiet_side R.g hα R.u
  refine ⟨e, ι, inferInstance, x, a, hx, hG.2.2, hwin _ ⟨R.lsym_view e h0 h1 hx.full hx.symm,
    R.full_view e h0 h1 hn hN hx.full hx.symm, ?_⟩⟩
  refine Real.sqrt_le_iff.2 ⟨hα, (R.esq_view_le e h0 h1 hn hx.full hx.symm hε).trans ?_⟩
  have h2 : esq R.g x ≤ α ^ 2 := by
    rw [← energy_sq]; exact pow_le_pow_left₀ (energy_nonneg _ _) hG.2.2 2
  have h3 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h4 : 0 < n * η := mul_pos h3 h0
  have h5 : 50 * (K * esq R.g x + ε) / (n * η) = 100 * K / (n * η) * (esq R.g x / 2) + 100 * ε / (n * η) / 2 := by
    ring
  have h6 : 100 * K / (n * η) * (esq R.g x / 2) ≤ 1 * (esq R.g x / 2) :=
    mul_le_mul_of_nonneg_right ((div_le_one h4).2 hKn) (div_nonneg (esq_nonneg _ _) zero_le_two)
  rw [h5]
  linarith

include R in
/-- **Good rooms do not exist.**  The sum of the losses is smaller than `1/8`. -/
theorem contradiction {η α : ℝ} (h0 : 0 < η) (hη : η ≤ 1 / 4) (hn : 2 ≤ n) (hN : 0 < N) (hd : d ≠ 0)
    (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hα : 0 ≤ α) (hKn : 100 * K ≤ n * η)
    (hnum : 100 * ε / (n * η) + 2 * (450 + 5 * Fintype.card S) * ε ^ 2 ≤ α ^ 2)
    (hq : C * α + ε ≤ η) (hδ : 7 * N * η / ‖1 - ω‖ ≤ 1)
    (hloss : 12 / (N * ‖1 - ω‖ ^ 2) + 7 * (7 * N * η / ‖1 - ω‖) + 12 * (√(2 / n) + 2 * √η) < 1 / 8) : False := by
  obtain ⟨e, ι, _, x, a, hx, hE, hle⟩ := R.exists_winner_view h0 (by linarith) hn hN hε hα hKn hnum
  have hq' : C * energy R.g x + ε ≤ η := by linarith [mul_le_mul_of_nonneg_left hE hC]
  obtain ⟨ν, _, v, b, hv, hw, hsc⟩ := R.painting_end h0 hη hn hN hd hx hq' e hle
  have hεη : ε ≤ η := by linarith [mul_nonneg hC hα]
  have h1 := notice_both hN hv hω hω1 hw (fun k => (R.self k).trans hεη)
    (fun k l hl => (R.other k l hl).trans hεη) hδ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have h2 := h1.trans hsc
  have h3 := mul_lt_mul_of_pos_left hloss hd0
  linarith

end Rooms

end

end LocallyIndicableNonsofic.Perfect
