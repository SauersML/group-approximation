/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import FiniteRangeExclusion.Growth.Rings.Moves
public import FiniteRangeExclusion.Growth.Variance.Steps

/-!
# All starts, grouped by the height at the origin

The weight of a front in the box at slope `0` does not change when all heights are raised by an even
number.  So the sum over all fronts is the sum over all even heights `2 * u` at the site `0` of the
mean over the flat start, raised by `2 * u` (`hasSum_fronts`).  The sums have nonnegative terms, so
they may be exchanged (`hasSum_swap`), also with the mean over the rings of the clocks
(`hasSum_semi_index`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth

open Corner

/-- Two sums of nonnegative numbers may be exchanged. -/
theorem hasSum_swap {α β : Type*} {f : α → β → ℝ} (h0 : ∀ a b, 0 ≤ f a b) {g : α → ℝ} {k : β → ℝ}
    {s : ℝ} (hg : ∀ a, HasSum (f a) (g a)) (hs : HasSum g s)
    (hk : ∀ b, HasSum (fun a ↦ f a b) (k b)) : HasSum k s := by
  have e : (fun a ↦ ∑' b, f a b) = g := funext fun a ↦ (hg a).tsum_eq
  have h1 : Summable fun p : α × β ↦ f p.1 p.2 := by
    refine (summable_prod_of_nonneg fun p ↦ h0 p.1 p.2).2 ⟨fun a ↦ (hg a).summable, ?_⟩
    change Summable fun a ↦ ∑' b, f a b
    rw [e]
    exact hs.summable
  have h2 : HasSum (fun p : α × β ↦ f p.1 p.2) s := by
    have h3 := h1.hasSum.prod_fiberwise hg
    rw [hs.unique h3]
    exact h1.hasSum
  have h4 : HasSum (fun p : β × α ↦ f p.2 p.1) s :=
    ((Equiv.prodComm β α).hasSum_iff (f := fun p : α × β ↦ f p.1 p.2)).2 h2
  exact HasSum.prod_fiberwise h4 hk

/-- The mean over the rings may be exchanged with a sum of nonnegative functions. -/
theorem hasSum_semi_index {Ω I U : Type*} [Fintype I] {R : Rings Ω I} (hR : R.Nonneg) {t : ℝ}
    (ht : 0 ≤ t) {f : U → Ω → ℝ} {g : Ω → ℝ} (h0 : ∀ u x, 0 ≤ f u x)
    (hf : ∀ x, HasSum (fun u ↦ f u x) (g x)) (hT : ∀ u, R.Tame (f u)) (hg : R.Tame g) (x : Ω) :
    HasSum (fun u ↦ R.semi t (f u) x) (R.semi t g x) :=
  hasSum_swap (f := fun l u ↦ R.weight t l * f u (R.run x l))
    (fun l u ↦ mul_nonneg (Rings.weight_nonneg hR ht l) (h0 u _)) (fun _ ↦ (hf _).mul_left _)
    (hg.summable t x).hasSum fun u ↦ ((hT u).summable t x).hasSum

namespace Front

/-- Raising all heights is a bijection. -/
def shiftEquiv (u : ℤ) : Front ≃ Front where
  toFun := shift u
  invFun := shift (-u)
  left_inv h := ext_iff'.2 fun z ↦ by
    rw [shift_apply, shift_apply]
    ring
  right_inv h := ext_iff'.2 fun z ↦ by
    rw [shift_apply, shift_apply]
    ring

end Front

theorem boxWeight_shift (N : ℕ) (u : ℤ) (h : Front) :
    boxWeight N 0 0 (h.shift u) = boxWeight N 0 0 h := by
  have ht : Tidy N (h.shift u) ↔ Tidy N h := by
    refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
    rw [Front.shift_apply, Front.shift_apply]
    constructor <;> intro e <;> linarith
  unfold boxWeight
  by_cases h1 : Tidy N h
  · rw [if_pos (ht.2 h1), if_pos h1, zero_mul, zero_mul, zero_mul, zero_mul]
  · rw [if_neg fun h2 ↦ h1 (ht.1 h2), if_neg h1]

section Group

variable {L : ℕ}

/-- The sum in the mean over the corner converges, for every function. -/
theorem hasSum_cornerMean (a b : ℝ) (f : Front → ℝ) :
    HasSum (fun h : Front ↦ if h 0 = 0 then boxWeight (L + 1) a b h * f h else 0)
      (cornerMean (L + 1) a b f) := by
  have h0 : ∀ h ∉ Set.range (cornerFront L),
      (if h 0 = 0 then boxWeight (L + 1) a b h * f h else 0) = 0 := by
    intro h hh
    by_cases h1 : h 0 = 0
    · have h2 : ¬ Tidy (L + 1) h := fun ht ↦ hh (exists_cornerFront L ht h1)
      rw [if_pos h1, boxWeight, if_neg h2, zero_mul]
    · exact if_neg h1
  have h1 := ((cornerFront_injective L).hasSum_iff h0).1 (hasSum_fintype _)
  exact h1.summable.hasSum

/-- **Grouping by the height at the origin.** -/
theorem hasSum_fronts {φ : Front → ℝ} (h0 : ∀ h, 0 ≤ φ h) {s : ℝ}
    (hs : HasSum (fun u : ℤ ↦ cornerMean (L + 1) 0 0 fun h ↦ φ (h.shift u)) s) :
    HasSum (fun h ↦ boxWeight (L + 1) 0 0 h * φ h) s := by
  refine hasSum_swap (f := fun (u : ℤ) (h : Front) ↦
    if h 0 = 2 * u then boxWeight (L + 1) 0 0 h * φ h else 0) (fun u h ↦ ?_) (fun u ↦ ?_) hs
    fun h ↦ ?_
  · split_ifs
    · exact mul_nonneg (Corner.boxWeight_nonneg _ _ _ h) (h0 h)
    · exact le_rfl
  · refine (Front.shiftEquiv u).hasSum_iff.1 ?_
    have e : (fun h : Front ↦ if h 0 = 2 * u then boxWeight (L + 1) 0 0 h * φ h else 0) ∘
        Front.shiftEquiv u =
        fun h : Front ↦ if h 0 = 0 then boxWeight (L + 1) 0 0 h * φ (h.shift u) else 0 := by
      funext h
      change (if h 0 + 2 * u = 2 * u then boxWeight (L + 1) 0 0 (h.shift u) * φ (h.shift u) else 0) = _
      rw [boxWeight_shift]
      exact if_congr (by constructor <;> intro e <;> omega) rfl rfl
    exact (congrArg (fun F ↦ HasSum F (cornerMean (L + 1) 0 0 fun h ↦ φ (h.shift u))) e).mpr
      (hasSum_cornerMean 0 0 fun h ↦ φ (h.shift u))
  · obtain ⟨r, hr⟩ : ∃ r : ℤ, h 0 = 2 * r := by
      obtain ⟨r, hr⟩ := h.2.1.two_dvd
      exact ⟨r, hr⟩
    have h1 : HasSum (fun u : ℤ ↦ if h 0 = 2 * u then boxWeight (L + 1) 0 0 h * φ h else 0)
        (if h 0 = 2 * r then boxWeight (L + 1) 0 0 h * φ h else 0) :=
      hasSum_single r fun u hu ↦ if_neg (by omega)
    rwa [if_pos hr] at h1

end Group

end FiniteRangeExclusion.Growth
