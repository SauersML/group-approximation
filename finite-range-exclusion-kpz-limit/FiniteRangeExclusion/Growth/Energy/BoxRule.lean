/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Rings.BoxAdjoint
public import FiniteRangeExclusion.Growth.Rings.Rising
public import FiniteRangeExclusion.Growth.Energy.Cost

/-!
# The growth rule in a box satisfies the hypotheses of the energy bound

For the rule `boxRule N m a b p q k` and the weights `boxWeight N a b`:

* `growsAt_boxRule`: the weights grow at the rate `(p - q) * cornerRate a b`.
* `hasFlips_boxRule`: the flips at the inner sites; a local minimum rises at rate `p`, a local maximum
  falls at rate `q`.  All other clocks only add to the energy.
* `lifts_boxRule`: raising all heights by 2 multiplies the weights by `exp (-2 * (a - b))`.
* `isReverse_boxRule`: the rule with the time reversed has the rates `q` and `p`.
* `countable_boxWeight`, `finite_starts`: only countably many fronts have a weight, and only finitely
  many of them have the height `0` at the site `0`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth

/-! ### Flips -/

namespace Front

theorem flip_eq_self {h : Front} {y : ℤ} (h1 : ¬ h.Valley y) (h2 : ¬ h.Peak y) :
    h.flip y = h := by
  refine ext_iff'.2 fun z ↦ ?_
  by_cases hz : z = y
  · subst hz
    rw [flip_self]
    have e1 := h.step z
    have e2 := h.step_left z
    unfold Valley at h1
    unfold Peak at h2
    omega
  · exact flip_of_ne hz h

theorem flip_flip (y : ℤ) (h : Front) : (h.flip y).flip y = h := by
  refine ext_iff'.2 fun z ↦ ?_
  by_cases hz : z = y
  · subst hz
    rw [flip_self z (h.flip z), flip_of_ne (by omega : z + 1 ≠ z),
      flip_of_ne (by omega : z - 1 ≠ z), flip_self z h]
    ring
  · rw [flip_of_ne hz, flip_of_ne hz]

theorem valley_flip {h : Front} {y : ℤ} : (h.flip y).Valley y ↔ h.Peak y := by
  have e1 := h.step y
  have e2 := h.step_left y
  unfold Valley Peak
  rw [flip_self, flip_of_ne (by omega : y + 1 ≠ y), flip_of_ne (by omega : y - 1 ≠ y)]
  constructor
  · intro e
    omega
  · intro e
    omega

theorem not_peak_of_valley {h : Front} {y : ℤ} (hv : h.Valley y) : ¬ h.Peak y := by
  intro hp
  have e1 := hv.1
  have e2 := hp.1
  omega

end Front

variable {N m : ℕ} {a b p q k : ℝ}

theorem boxWeight_flip (N : ℕ) (a b : ℝ) (y : Inner N) (h : Front) :
    boxWeight N a b (h.flip y) = boxWeight N a b h := by
  have hy := mem_Ioo.1 y.2
  exact Front.boxWeight_congr (fun x hx ↦ Front.flip_of_ne (by omega) h)
    fun x hx ↦ Front.flip_of_ne (by omega) h

/-- **The flips of the rule in the box.** -/
theorem hasFlips_boxRule (N m : ℕ) (a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) :
    Energy.HasFlips (boxRule N m a b p q k) (boxWeight N a b)
      (fun (y : Inner N) h ↦ h.flip y) (fun y h ↦ h.Valley y) p q where
  up_nonneg := hp
  down_nonneg := hq
  flip_flip y h := h.flip_flip y
  weight y h := boxWeight_flip N a b y h
  low_flip y h hv := fun hv' ↦ Front.not_peak_of_valley hv (Front.valley_flip.1 hv')
  eq_self y h h1 h2 := Front.flip_eq_self h1 fun h3 ↦ h2 (Front.valley_flip.2 h3)
  le_rings G h := by
    obtain ⟨f, hf⟩ : ∃ f : BoxClock N m → ℝ, ∀ i, f i = (boxRule N m a b p q k).rate i *
        (G ((boxRule N m a b p q k).move i h) - G h) ^ 2 := ⟨_, fun _ ↦ rfl⟩
    have f0 : ∀ i, 0 ≤ f i := by
      intro i
      rw [hf]
      exact mul_nonneg (boxRule_nonneg hp hq hk i) (sq_nonneg _)
    have e1 : ∀ y : Inner N, f (Sum.inl (Sum.inl y)) = p * (G (h.up y) - G h) ^ 2 := fun y ↦ hf _
    have e2 : ∀ y : Inner N, f (Sum.inl (Sum.inr y)) = q * (G (h.down y) - G h) ^ 2 := fun y ↦ hf _
    calc _ = ∑ y : Inner N, f (Sum.inl (Sum.inl y)) + ∑ y : Inner N, f (Sum.inl (Sum.inr y)) := by
          rw [mul_sum, mul_sum]
          congr 1
          · refine sum_congr rfl fun y _ ↦ ?_
            rw [e1]
            by_cases hv : h.Valley y
            · have e : h.up y = h.flip y := if_pos hv
              rw [if_pos hv, e]
            · have e : h.up y = h := if_neg hv
              rw [if_neg hv, e, sub_self]
              ring
          · refine sum_congr rfl fun y _ ↦ ?_
            rw [e2]
            by_cases hv : h.Peak y
            · have e : h.down y = h.flip y := if_pos hv
              rw [if_pos (Front.valley_flip.2 hv), e]
            · have e : h.down y = h := if_neg hv
              rw [if_neg fun h1 ↦ hv (Front.valley_flip.1 h1), e, sub_self]
              ring
      _ ≤ ∑ i, f i := by
          have h5 : 0 ≤ ∑ w : Place N m × Equiv.Perm (Fin (m + 1)), f (Sum.inr (Sum.inr w)) :=
            sum_nonneg fun w _ ↦ f0 _
          rw [sum_boxClock]
          linarith [f0 (Sum.inr (Sum.inl (Sum.inl true))), f0 (Sum.inr (Sum.inl (Sum.inl false))),
            f0 (Sum.inr (Sum.inl (Sum.inr true))), f0 (Sum.inr (Sum.inl (Sum.inr false)))]
      _ = _ := sum_congr rfl fun i _ ↦ hf i

/-! ### Fronts with a weight -/

/-- A tidy front is known when its heights in the box are known. -/
theorem tidy_injOn (N : ℕ) :
    Set.InjOn (fun (h : Front) (x : Icc (-(N : ℤ)) N) ↦ h x) {h | Tidy N h} := by
  intro h hh g hg e
  have e1 : ∀ x : ℤ, -(N : ℤ) ≤ x → x ≤ N → h x = g x := fun x h1 h2 ↦
    congrFun e ⟨x, mem_Icc.2 ⟨h1, h2⟩⟩
  have h1 := Front.tidy_iff.1 hh
  have h2 := Front.tidy_iff.1 hg
  refine Front.ext_iff'.2 fun x ↦ ?_
  rcases lt_or_ge x (-(N : ℤ)) with h3 | h3
  · rw [h1.1 x h3.le, h2.1 x h3.le, e1 (-N) le_rfl (by omega)]
  · rcases le_or_gt x N with h4 | h4
    · exact e1 x h3 h4
    · rw [h1.2 x h4.le, h2.2 x h4.le, e1 N (by omega) le_rfl]

theorem support_boxWeight (N : ℕ) (a b : ℝ) :
    Function.support (boxWeight N a b) ⊆ {h | Tidy N h} := by
  intro h hh
  by_contra h2
  exact hh (Front.boxWeight_of_not_tidy h2 a b)

/-- Only countably many fronts have a weight. -/
theorem countable_boxWeight (N : ℕ) (a b : ℝ) : (Function.support (boxWeight N a b)).Countable :=
  Set.Countable.mono (support_boxWeight N a b)
    ((Set.mapsTo_univ _ _).countable_of_injOn (tidy_injOn N) (Set.to_countable _))

/-- Only finitely many of them have the height `0` at the site `0`. -/
theorem finite_starts (N : ℕ) : {h : Front | Tidy N h ∧ h 0 = 0}.Finite := by
  refine Set.Finite.of_injOn (t := Set.Icc (fun _ ↦ -(N : ℤ)) fun _ ↦ (N : ℤ)) ?_
    ((tidy_injOn N).mono fun h hh ↦ hh.1) (Set.finite_Icc _ _)
  intro h hh
  have h1 : ∀ x : Icc (-(N : ℤ)) N, -(N : ℤ) ≤ h x ∧ h x ≤ N := by
    intro x
    have h2 := mem_Icc.1 x.2
    have h3 := h.height_bound x
    have h4 : |(x : ℤ)| ≤ N := abs_le.2 h2
    have h5 : h 0 = 0 := hh.2
    omega
  exact ⟨fun x ↦ (h1 x).1, fun x ↦ (h1 x).2⟩

/-- There is a front with a positive weight: the alternating one. -/
theorem exists_boxWeight_pos (N : ℕ) (a b : ℝ) : ∃ h : Front, 0 < boxWeight N a b h := by
  have h1 : Even (Front.zigzag 0) := by
    rw [Front.zigzag_eq]
    exact ⟨0, rfl⟩
  have h2 : ∀ x, Front.zigzag (x + 1) = Front.zigzag x + 1 ∨
      Front.zigzag (x + 1) = Front.zigzag x - 1 := by
    intro x
    rw [Front.zigzag_eq, Front.zigzag_eq]
    omega
  obtain ⟨h, hh⟩ : ∃ h : Front, ∀ x, h x = Front.zigzag x := ⟨⟨Front.zigzag, h1, h2⟩, fun _ ↦ rfl⟩
  have ht : Tidy N h := by
    intro x _
    rw [hh, hh, Front.zigzag_eq, Front.zigzag_eq]
    split_ifs with e
    · have e' := Int.even_iff.1 e
      omega
    · have e' := Int.odd_iff.1 (Int.not_even_iff_odd.1 e)
      omega
  refine ⟨h, ?_⟩
  have c1 := Real.cosh_pos a
  have c2 := Real.cosh_pos b
  rw [Front.boxWeight_of_tidy ht]
  positivity

/-! ### The weights under the rule -/

/-- **The weights of the box grow at the rate of the corner.** -/
theorem growsAt_boxRule (hN : 0 < N) (m : ℕ) (a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) :
    Energy.GrowsAt (boxRule N m a b p q k) (boxWeight N a b) ((p - q) * cornerRate a b) where
  rates := boxRule_nonneg hp hq hk
  nonneg := Front.boxWeight_nonneg N a b
  add_nonneg := by
    obtain ⟨g, hg⟩ := exists_boxWeight_pos N a b
    have h1 := (isAdjoint_boxRule hN m a b p q k).hasSum_inflow g
    have h2 : 0 ≤ ∑' h, boxWeight N a b h * (boxRule N m a b p q k).jump h g :=
      tsum_nonneg fun h ↦ mul_nonneg (Front.boxWeight_nonneg N a b h)
        (Energy.jump_nonneg (boxRule_nonneg hp hq hk) h g)
    rw [h1.tsum_eq] at h2
    exact (mul_nonneg_iff_of_pos_right hg).1 h2
  inflow := (isAdjoint_boxRule hN m a b p q k).hasSum_inflow

/-- **The rule with the time reversed.** -/
theorem isReverse_boxRule (hN : 0 < N) (m : ℕ) (a b p q k : ℝ) :
    Energy.IsReverse (boxRule N m a b p q k) (boxRule N m a b q p k) (boxWeight N a b)
      ((p - q) * cornerRate a b) :=
  fun t _ x y ↦ (isAdjoint_boxRule hN m a b p q k).kernel t x y

/-- All heights are raised by 2. -/
def raise : Equiv.Perm Front where
  toFun := Front.shift 1
  invFun := Front.shift (-1)
  left_inv h := Front.ext_iff'.2 fun z ↦ by
    rw [Front.shift_apply, Front.shift_apply]
    ring
  right_inv h := Front.ext_iff'.2 fun z ↦ by
    rw [Front.shift_apply, Front.shift_apply]
    ring

theorem raise_apply (h : Front) (z : ℤ) : raise h z = h z + 2 := by
  have e : raise h z = h z + 2 * 1 := rfl
  rw [e, mul_one]

theorem tidy_raise {h : Front} : Tidy N (raise h) ↔ Tidy N h := by
  refine forall₂_congr fun x _ ↦ ?_
  rw [raise_apply, raise_apply]
  constructor <;> intro e <;> linarith

/-- **Raising all heights by 2.** -/
theorem lifts_boxRule (N m : ℕ) (a b p q k : ℝ) :
    Energy.Lifts (boxRule N m a b p q k) (boxWeight N a b) (fun (x : ℤ) (h : Front) ↦ h x) raise
      (a - b) where
  height x h := raise_apply h x
  weight h := by
    by_cases ht : Tidy N h
    · rw [Front.boxWeight_of_tidy (tidy_raise.2 ht), Front.boxWeight_of_tidy ht, ← mul_div_assoc,
        ← Real.exp_add, raise_apply, raise_apply]
      congr 2
      push_cast
      ring
    · rw [Front.boxWeight_of_not_tidy ht, Front.boxWeight_of_not_tidy fun e ↦ ht (tidy_raise.1 e),
        mul_zero]
  move i h := boxRule_shift i 1 h

end FiniteRangeExclusion.Growth
