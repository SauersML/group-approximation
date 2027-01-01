/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.BoxTest
public import FiniteRangeExclusion.Growth.Rings.Moves

/-!
# Corners in a box: what the energy costs

The growth rule multiplies the weights by `exp (cornerRate * t)`, so the mass of a function that has
been moved for the time `t`, with the growth of the weights up to its own time, is at most the mass
of the function itself (`cost_semi_le`, and `cost_back_le` for the reversed rule).  For a product of
functions with values in `[0, 1]` the finite sides add up (`side_mul_le`).  The variance of such a
function is at most its finite side (`variance_le_cost`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth

namespace Corner

/-! ### The finite side of a function -/

/-- The values lie in `[0, 1]`. -/
def InUnit (F : Front → ℝ) : Prop :=
  ∀ h, 0 ≤ F h ∧ F h ≤ 1

theorem InUnit.mul {F G : Front → ℝ} (hF : InUnit F) (hG : InUnit G) :
    InUnit fun h ↦ F h * G h := fun h ↦
  ⟨mul_nonneg (hF h).1 (hG h).1, mul_le_one₀ (hF h).2 (hG h).1 (hG h).2⟩

theorem inUnit_side {F : Front → ℝ} (hF : InUnit F) (a b : ℝ) : InUnit (side a b F) := by
  intro h
  have h1 := hF h
  rw [side]
  split_ifs
  · exact h1
  · constructor <;> linarith [h1.1, h1.2]

theorem side_mul_le (a b : ℝ) {F G : Front → ℝ} (hF : InUnit F) (hG : InUnit G) (h : Front) :
    side a b (fun g ↦ F g * G g) h ≤ side a b F h + side a b G h := by
  have h1 := hF h
  have h2 := hG h
  have h3 := mul_nonneg h1.1 h2.1
  have h4 := mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h2.2)
  have h5 := mul_le_mul_of_nonneg_left h2.2 h1.1
  rw [side, side, side]
  split_ifs
  · linarith [h2.1]
  · linarith

theorem variance_le_side (a b : ℝ) {F : Front → ℝ} (hF : InUnit F) (h : Front) :
    F h * (1 - F h) ≤ side a b F h := by
  have h1 := hF h
  have h2 := mul_nonneg h1.1 h1.1
  have h3 := mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h1.2)
  rw [side]
  split_ifs
  · linarith
  · linarith

/-! ### The moved functions -/

section Moved

variable {I : Type*} [Fintype I] {R : Rings Front I}

theorem InUnit.semi {F : Front → ℝ} (hF : InUnit F) (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) :
    InUnit (R.semi t F) :=
  Rings.semi_mem hR ht hF

omit [Fintype I] in
theorem InUnit.tame {F : Front → ℝ} (hF : InUnit F) : R.Tame F :=
  Rings.tame_of_bounded (M := 1) fun h ↦ abs_le.2 ⟨by linarith [(hF h).1], (hF h).2⟩

/-- The rule moves the finite side with the function. -/
theorem side_semi (a b t : ℝ) {F : Front → ℝ} (hF : InUnit F) (h : Front) :
    side a b (R.semi t F) h = R.semi t (side a b F) h := by
  by_cases hab : b < a
  · have e : side a b F = F := funext fun g ↦ if_pos hab
    rw [e, side, if_pos hab]
  · have e : side a b F = fun g ↦ 1 - F g := funext fun g ↦ if_neg hab
    have h1 := (R.hasSum_weight t).sub ((InUnit.tame (R := R) hF).summable t h).hasSum
    rw [e, side, if_neg hab]
    refine h1.tsum_eq.symm.trans (tsum_congr fun l ↦ ?_)
    change R.weight t l - R.weight t l * F (R.run h l) = R.weight t l * (1 - F (R.run h l))
    ring

end Moved

/-! ### Costs -/

/-- The mass of the finite side of `F`, with the growth of the weights up to the time `s`. -/
noncomputable def cost (N : ℕ) (a b s : ℝ) (F : Front → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (cornerRate a b * s)) * boxMass N a b (side a b F)

theorem cost_mul_le (N : ℕ) (a b s : ℝ) {F G : Front → ℝ} (hF : InUnit F) (hG : InUnit G) :
    cost N a b s (fun h ↦ F h * G h) ≤ cost N a b s F + cost N a b s G := by
  rw [cost, cost, cost, ← mul_add]
  exact mul_le_mul' le_rfl
    ((boxMass_mono (side_mul_le a b hF hG)).trans (boxMass_add_le N a b _ _))

theorem variance_le_cost (N : ℕ) (a b s : ℝ) {F : Front → ℝ} (hF : InUnit F) :
    ENNReal.ofReal (Real.exp (cornerRate a b * s)) * boxMass N a b (fun h ↦ F h * (1 - F h)) ≤
      cost N a b s F :=
  mul_le_mul' le_rfl (boxMass_mono (variance_le_side a b hF))

/-- **The rule multiplies the weights.** -/
theorem mass_semi_le (adj : AdjointRule) {N m : ℕ} {a b p q k t : ℝ} (hN : 0 < N) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 ≤ t) {F : Front → ℝ} (hF : InUnit F) :
    boxMass N a b ((boxRule N m a b p q k).semi t F) ≤
      ENNReal.ofReal (Real.exp ((p - q) * cornerRate a b * t)) * boxMass N a b F := by
  have pos : 0 < Real.exp ((p - q) * cornerRate a b * t) := Real.exp_pos _
  by_cases hf : boxMass N a b F = ∞
  · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 pos).ne']
    exact le_top
  have w0 : ∀ h, 0 ≤ boxWeight N a b h := boxWeight_nonneg N a b
  have hF0 : ∀ h, 0 ≤ boxWeight N a b h * F h := fun h ↦ mul_nonneg (w0 h) (hF h).1
  have hV : InUnit ((boxRule N m a b p q k).semi t F) := hF.semi (boxRule_nonneg hp hq hk) ht
  have s0 : Summable fun h ↦ boxWeight N a b h * F h := summable_of_mass hF0 hf
  have s1 : Summable fun h ↦ boxWeight N a b h * |F h| :=
    s0.congr fun h ↦ by rw [abs_of_nonneg (hF h).1]
  obtain ⟨s2, e⟩ := adj N m a b p q k t 1 (fun _ ↦ 1) F hN hp hq hk ht
    (fun _ ↦ by simp) s1
  have s3 : Summable fun h ↦ boxWeight N a b h * (boxRule N m a b p q k).semi t F h :=
    s2.congr fun h ↦ by rw [abs_of_nonneg (hV h).1]
  have e1 : ∑' h, boxWeight N a b h * (boxRule N m a b p q k).semi t F h =
      Real.exp ((p - q) * cornerRate a b * t) * ∑' h, boxWeight N a b h * F h := by
    simpa only [Rings.semi_const, one_mul] using e
  refine le_of_eq ?_
  rw [boxMass, boxMass, ← ENNReal.ofReal_tsum_of_nonneg (fun h ↦ mul_nonneg (w0 h) (hV h).1) s3,
    ← ENNReal.ofReal_tsum_of_nonneg hF0 s0, e1, ENNReal.ofReal_mul pos.le]

theorem cost_move_le (adj : AdjointRule) {N m : ℕ} {a b p q k t s s' : ℝ} (hN : 0 < N)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 ≤ t) (hs : s + (p - q) * t = s')
    {F : Front → ℝ} (hF : InUnit F) :
    cost N a b s ((boxRule N m a b p q k).semi t F) ≤ cost N a b s' F := by
  have e : side a b ((boxRule N m a b p q k).semi t F) =
      (boxRule N m a b p q k).semi t (side a b F) := funext (side_semi a b t hF)
  have e1 : Real.exp (cornerRate a b * s) * Real.exp ((p - q) * cornerRate a b * t) =
      Real.exp (cornerRate a b * s') := by
    rw [← Real.exp_add, ← hs]
    congr 1
    ring
  rw [cost, cost, e, ← e1, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  exact mul_le_mul' le_rfl (mass_semi_le adj hN hp hq hk ht (inUnit_side hF a b))

variable {N m : ℕ} {a b c k t : ℝ}

/-- Forwards: the function at the beginning of an interval costs at most as much as the one at its
end. -/
theorem cost_semi_le (adj : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (s : ℝ) {F : Front → ℝ} (hF : InUnit F) :
    cost N a b s ((grow N m a b c k).semi t F) ≤ cost N a b (s + t) F :=
  cost_move_le adj hN (add_nonneg zero_le_one hc) hc hk ht (by ring) hF

/-- Backwards: the function at the end of an interval costs at most as much as the one at its
beginning. -/
theorem cost_back_le (adj : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (s : ℝ) {F : Front → ℝ} (hF : InUnit F) :
    cost N a b (s + t) ((growBack N m a b c k).semi t F) ≤ cost N a b s F :=
  cost_move_le adj hN hc (add_nonneg zero_le_one hc) hk ht (by ring) hF

end Corner

end FiniteRangeExclusion.Growth
