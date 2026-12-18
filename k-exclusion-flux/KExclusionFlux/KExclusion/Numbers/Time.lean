/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Later
public import KExclusionFlux.KExclusion.Numbers.Rows

/-!
# The integral along the shift does not grow with the time

Finitely many places have clocks, the places between `m` and `n`, and K-exclusion runs on rows
(`row K s`).  Cut the time `T` at `s`.  Take the integral along the shift of the row at the time
`s`, where the weights are those after the rings between `s` and `T`.  At `s = 0` it is a function
of the start and of all rings, at `s = T` a function of the row at the end.  When `s` grows, single
rings pass from the later rings to the earlier ones, and by `sum_along_sub_le` this lowers the mean
of the integral, up to an error from the left end of the places with clocks.

`semi_along_le`: the mean at the end is at most the mean at the start plus

`B * (K + 1) / (i - m) * T * T`,

if `0 ≤ ψ ≤ B`.  The error is small if `i` is far from the left end `m`.  For it counts only if a
change at `m` is felt at `i`, and such a change moves on by one place only when the next clock
rings: so its front goes on average at most `T` places far in the time `T` (`listMean_fronts_le`).
-/

@[expose] public section

set_option autoImplicit false

open Finset (Ico)

namespace KExclusionFlux.KExclusion.Numbers

open Growth Growth.Rings

/-! ### K-exclusion on rows -/

/-- K-exclusion on rows, when the places in `s` have clocks that ring at rate one. -/
noncomputable def row (K : ℕ) (s : Finset ℤ) : Rings {h : ℤ → ℤ // IsRow K h} s where
  rate _ := 1
  move i h := ⟨(Rule.exclusion K).ringAt i h.1, h.2.ringAt i⟩

theorem row_nonneg (K : ℕ) (s : Finset ℤ) : (row K s).Nonneg := fun _ ↦ zero_le_one

theorem coe_run_row (K : ℕ) (s : Finset ℤ) (l : List s) : ∀ h : {h : ℤ → ℤ // IsRow K h},
    ((row K s).run h l).1 = (Rule.exclusion K).rings (l.map Subtype.val) h.1 := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih => exact fun h ↦ ih ((row K s).move i h)

/-! ### How far a front goes on average -/

theorem fronts_concat (L : List ℤ) (k : ℤ) :
    ∀ f, fronts (L ++ [k]) f = front k (fronts L f) := by
  induction L with
  | nil => exact fun _ ↦ rfl
  | cons i L ih => exact fun f ↦ ih (front i f)

theorem fronts_le (L : List ℤ) : ∀ f, fronts L f ≤ f + L.length := by
  induction L with
  | nil =>
    intro f
    have h₁ : fronts [] f = f := rfl
    omega
  | cons i L ih =>
    intro f
    have h₁ : fronts (i :: L) f ≤ front i f + L.length := ih (front i f)
    have h₂ := front_le i f
    rw [List.length_cons]
    omega

/-- The way of the front grows at most like the number of rings. -/
theorem tame_fronts (K : ℕ) (s : Finset ℤ) (m : ℤ) : (row K s).record.Tame fun l : List s ↦
    ((fronts (l.map Subtype.val) m - m : ℤ) : ℝ) := by
  intro l₀
  have key : ∀ l : List s, |((fronts ((l₀ ++ l).map Subtype.val) m - m : ℤ) : ℝ)| ≤
      ((l₀.length : ℝ) + 1) * 2 ^ l.length := by
    intro l
    have h₁ := le_fronts ((l₀ ++ l).map Subtype.val) m
    have h₂ := fronts_le ((l₀ ++ l).map Subtype.val) m
    rw [List.length_map, List.length_append] at h₂
    have h₃ : (l.length : ℝ) ≤ 2 ^ l.length := by exact_mod_cast Nat.lt_two_pow_self.le
    have h₄ : (1 : ℝ) ≤ 2 ^ l.length := one_le_pow₀ one_le_two
    have h₅ : ((fronts ((l₀ ++ l).map Subtype.val) m - m : ℤ) : ℝ) ≤
        (l₀.length : ℝ) + l.length := by
      exact_mod_cast (show fronts ((l₀ ++ l).map Subtype.val) m - m ≤
        (l₀.length : ℤ) + l.length by omega)
    have h₆ : (0 : ℝ) ≤ ((fronts ((l₀ ++ l).map Subtype.val) m - m : ℤ) : ℝ) := by
      exact_mod_cast sub_nonneg.2 h₁
    have h₇ : (l₀.length : ℝ) ≤ l₀.length * 2 ^ l.length :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) h₄
    rw [abs_of_nonneg h₆, add_mul, one_mul]
    linarith
  exact ⟨(l₀.length : ℝ) + 1, 2, by positivity, zero_le_two, fun l ↦
    (congrArg (fun k : List s ↦ |((fronts (k.map Subtype.val) m - m : ℤ) : ℝ)|)
      ((row K s).run_record l l₀)).trans_le (key l)⟩

/-- **A front moves on average at most at speed one.** -/
theorem listMean_fronts_le (K : ℕ) (s : Finset ℤ) (m : ℤ) {u : ℝ} (hu : 0 ≤ u) :
    (row K s).listMean u (fun l ↦ ((fronts (l.map Subtype.val) m - m : ℤ) : ℝ)) ≤ u := by
  have hg : ∀ l : List s, (row K s).record.gen
      (fun l ↦ ((fronts (l.map Subtype.val) m - m : ℤ) : ℝ)) l ≤ 1 := by
    intro l
    obtain ⟨F, hF⟩ : ∃ F, F = fronts (l.map Subtype.val) m := ⟨_, rfl⟩
    have e : ∀ k : s, (row K s).record.rate k *
        (((fronts (((row K s).record.move k l).map Subtype.val) m - m : ℤ) : ℝ) -
          ((fronts (l.map Subtype.val) m - m : ℤ) : ℝ)) =
            if (k : ℤ) = F + 1 then 1 else 0 := by
      intro k
      have e₁ : fronts ((l ++ [k]).map Subtype.val) m = front k F := by
        rw [hF, List.map_append]
        exact fronts_concat _ _ m
      have e₂ : ((front k F - m : ℤ) : ℝ) - ((F - m : ℤ) : ℝ) =
          if (k : ℤ) = F + 1 then 1 else 0 := by
        by_cases hk : (k : ℤ) = F + 1
        · rw [if_pos hk, front, if_pos hk, hk]
          push_cast
          ring
        · rw [if_neg hk, front, if_neg hk, sub_self]
      rw [← hF]
      exact (one_mul _).trans
        ((congrArg (fun x : ℤ ↦ ((x - m : ℤ) : ℝ) - ((F - m : ℤ) : ℝ)) e₁).trans e₂)
    rw [gen_apply]
    calc _ = ∑ k : s, (if (k : ℤ) = F + 1 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun k _ ↦ e k
      _ = ∑ k ∈ s, (if k = F + 1 then (1 : ℝ) else 0) :=
          Finset.sum_coe_sort s fun k ↦ if k = F + 1 then (1 : ℝ) else 0
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact zero_le_one
  have h₁ : (row K s).record.semi u
      (fun l ↦ ((fronts (l.map Subtype.val) m - m : ℤ) : ℝ)) [] ≤
        ((fronts [] m - m : ℤ) : ℝ) + 1 * u :=
    semi_le_of_gen_le (fun _ ↦ zero_le_one) hu (tame_fronts K s m) hg []
  have h₂ : fronts [] m = m := rfl
  rw [h₂, sub_self, Int.cast_zero, zero_add, one_mul] at h₁
  exact (listMean_eq _ _ _).trans_le h₁

/-! ### The integral along the shift at the end and at the start -/

/-- **The integral along the shift does not grow with the time**, up to an error from the left
end. -/
theorem semi_along_le (K : ℕ) {ψ : ℤ → ℝ} (hψ : Monotone ψ) (h₀ : ∀ x, 0 ≤ ψ x) {B : ℝ}
    (hB : ∀ x, ψ x ≤ B) {i j m n : ℤ} (hmi : m < i) (hij : i < j) (hmn : m < n) {s : Finset ℤ}
    (hs : s = Ico (m + 1) n) {T : ℝ} (hT : 0 ≤ T) (h : {h : ℤ → ℤ // IsRow K h}) :
    (row K s).semi T (fun g ↦ along (Rule.exclusion K) [] ψ i j m n g.1) h ≤
      (row K s).listMean T
        (fun l ↦ along (Rule.exclusion K) (l.map Subtype.val) ψ i j m n h.1) +
          B * (K + 1) / ((i - m : ℤ) : ℝ) * T * T := by
  have hB₀ : 0 ≤ B := (h₀ 0).trans (hB 0)
  have hD : (0 : ℝ) < ((i - m : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < i - m by omega)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = B * (K + 1) / ((i - m : ℤ) : ℝ) := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C := by
    rw [hC]
    exact div_nonneg (mul_nonneg hB₀ (by positivity)) hD.le
  have h₁ : ∀ (g : {h : ℤ → ℤ // IsRow K h}) (l : List s),
      |along (Rule.exclusion K) (l.map Subtype.val) ψ i j m n g.1| ≤ B * (K + 1) := fun g l ↦ by
    rw [abs_of_nonneg (along_nonneg _ _ h₀)]
    exact along_le_const _ _ hmn.le g.2 hB₀ hB
  have h₂ : ∀ (g : {h : ℤ → ℤ // IsRow K h}) (l : List s), ∑ k : s, (row K s).rate k *
      (along (Rule.exclusion K) (l.map Subtype.val) ψ i j m n ((row K s).move k g).1 -
        along (Rule.exclusion K) ((k :: l).map Subtype.val) ψ i j m n g.1) ≤
          C * ((fronts (l.map Subtype.val) m - m : ℤ) : ℝ) := by
    intro g l
    have h₃ := sum_along_sub_le (Rule.exclusion K) (l.map Subtype.val) hψ h₀ hB hmi hij hmn g.2
    rw [← hs, ← Finset.sum_coe_sort s, ← hC] at h₃
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) h₃
    exact one_mul _
  have h₃ : ∀ u, 0 ≤ u → u ≤ T → (row K s).listMean u
      (fun l ↦ C * ((fronts (l.map Subtype.val) m - m : ℤ) : ℝ)) ≤ C * T := by
    intro u hu huT
    rw [listMean_mul_left]
    exact mul_le_mul_of_nonneg_left ((listMean_fronts_le K s m hu).trans huT) hC₀
  rw [← hC]
  exact semi_le_listMean (row_nonneg K s) hT
    (Φ := fun g l ↦ along (Rule.exclusion K) (l.map Subtype.val) ψ i j m n g.1) h₁
    (Variance.tame_mul_left (tame_fronts K s m) C) h₃ h₂ h

end KExclusionFlux.KExclusion.Numbers
