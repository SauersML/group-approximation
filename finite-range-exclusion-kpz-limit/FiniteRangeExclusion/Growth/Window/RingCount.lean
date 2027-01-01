/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.BoxOrder
public import FiniteRangeExclusion.Growth.Window.LateLoss

/-!
# Closed paths with a given height at a given site

`site_sum_le`: let `E` be a function of the closed paths with values in `[-1, 1]` that vanishes if the height
at the site `x` is further than `K` from `b`.  Then the sum of `E ^ 2` over all closed paths is at most
`(2 D + 1) * shapes N` if `D ≥ K + 2`.  Neither the site nor the height `b` enters: the ring is turned until `x`
is at `0`, and the path is raised or lowered (`turned`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Window

variable {N : ℕ}

/-- The closed path seen from the site `x` and from the height `c`. -/
def turned (x c : ℤ) (hc : Even (c - x)) (h : RingHeight N) : RingHeight N :=
  ⟨fun y ↦ h.1 ((x : ZMod N) + y) - c, by
    constructor
    · have h1 : Even (unroll h x + x) := Exact.front_parity (unroll h) x
      have h2 : h.1 ((x : ZMod N) + 0) = unroll h x := by
        rw [add_zero]
        rfl
      change Even (h.1 ((x : ZMod N) + 0) - c)
      rw [h2]
      rw [Int.even_iff] at h1 hc ⊢
      omega
    · intro y
      have h1 := h.2.2 ((x : ZMod N) + y)
      change h.1 ((x : ZMod N) + (y + 1)) - c = h.1 ((x : ZMod N) + y) - c + 1 ∨
        h.1 ((x : ZMod N) + (y + 1)) - c = h.1 ((x : ZMod N) + y) - c - 1
      rw [← add_assoc]
      omega⟩

theorem turned_zero {x c : ℤ} (hc : Even (c - x)) (h : RingHeight N) :
    (turned x c hc h).1 0 = unroll h x - c := by
  change h.1 ((x : ZMod N) + 0) - c = h.1 (x : ZMod N) - c
  rw [add_zero]

theorem turned_injective {x c : ℤ} (hc : Even (c - x)) :
    Function.Injective (turned (N := N) x c hc) := by
  intro h g e
  refine Subtype.ext (funext fun z ↦ ?_)
  have h1 : h.1 ((x : ZMod N) + (z - x)) - c = g.1 ((x : ZMod N) + (z - x)) - c :=
    congrFun (congrArg Subtype.val e) (z - x)
  rw [add_sub_cancel] at h1
  linarith

/-- **Closed paths with a height near `b` at the site `x`.** -/
theorem site_sum_le [NeZero N] (he : Even N) {E : RingHeight N → ℝ} {x : ℤ} {b K : ℝ}
    (h1 : ∀ h, |E h| ≤ 1) (h2 : ∀ h : RingHeight N, K < |(unroll h x : ℝ) - b| → E h = 0) {D : ℕ}
    (hD : K + 2 ≤ D) :
    (Summable fun h ↦ E h ^ 2) ∧ ∑' h, E h ^ 2 ≤ (2 * D + 1) * shapes N := by
  classical
  -- an even or odd number close to `b`, like `x`
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = x % 2 + 2 * ⌊b / 2⌋ := ⟨_, rfl⟩
  have hcx : Even (c - x) := by
    rw [Int.even_iff]
    omega
  have near : |b - (c : ℝ)| ≤ 2 := by
    have a1 := Int.floor_le (b / 2)
    have a2 := Int.lt_floor_add_one (b / 2)
    have a3 : (0 : ℝ) ≤ (x % 2 : ℤ) := by exact_mod_cast Int.emod_nonneg x two_ne_zero
    have a4 : ((x % 2 : ℤ) : ℝ) ≤ 1 := by
      have a5 : x % 2 ≤ 1 := by omega
      exact_mod_cast a5
    have e : (c : ℝ) = ((x % 2 : ℤ) : ℝ) + 2 * (⌊b / 2⌋ : ℝ) := by
      rw [hc]
      push_cast
      ring
    rw [e]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (finite_heights (N := N) D).toFinset := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (RingHeight N),
      S = T.preimage (turned x c hcx) (turned_injective hcx).injOn := ⟨_, rfl⟩
  have h0 : ∀ h ∉ S, E h ^ 2 = 0 := by
    intro h hh
    have h3 : K < |(unroll h x : ℝ) - b| := by
      by_contra a
      refine hh ?_
      rw [hS, mem_preimage, hT, mem_heights, turned_zero]
      have h4 := abs_sub_le (unroll h x : ℝ) b c
      have h5 : |((unroll h x - c : ℤ) : ℝ)| ≤ ((D : ℤ) : ℝ) := by
        push_cast
        linarith [not_lt.1 a]
      exact_mod_cast h5
    rw [h2 h h3, zero_pow two_ne_zero]
  refine ⟨(hasSum_sum_of_ne_finset_zero h0).summable, ?_⟩
  rw [tsum_eq_sum h0]
  have h3 : ∀ h ∈ S, E h ^ 2 ≤ 1 := fun h _ ↦ (sq_le_one_iff_abs_le_one _).2 (h1 h)
  have h4 : #S ≤ #T := card_le_card_of_injOn (turned x c hcx) (fun h hh ↦ by
    rw [hS] at hh
    exact mem_preimage.1 hh) (turned_injective hcx).injOn
  have h5 : (#S : ℝ) ≤ #T := by exact_mod_cast h4
  refine (sum_le_sum h3).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  refine h5.trans ?_
  rw [hT]
  exact card_heights_le he D

namespace Slope

variable {a K β : ℝ} {f f' : ℤ → ℝ}

theorem sub_eq_zero (hf : Slope a K β f) (hf' : Slope a K β f') {y : ℤ} (hy : K < |(y : ℝ) - a|) :
    f y - f' y = 0 := by
  rcases lt_abs.1 hy with h | h
  · rw [hf.high y (by linarith), hf'.high y (by linarith), sub_self]
  · rw [hf.low y (by linarith), hf'.low y (by linarith), sub_self]

theorem abs_sub_le_one (hf : Slope a K β f) (hf' : Slope a K β f') (y : ℤ) : |f y - f' y| ≤ 1 :=
  abs_le.2 ⟨by linarith [hf.ramp.nonneg y, hf'.ramp.le_one y],
    by linarith [hf.ramp.le_one y, hf'.ramp.nonneg y]⟩

end Slope

end FiniteRangeExclusion.Growth.Window
