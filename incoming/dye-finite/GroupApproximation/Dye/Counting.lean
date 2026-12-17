import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A finite set that is seldom left sees a label as often as one period does

Let `T` be a permutation, `Q` a finite set and `L` a set of points (the points with a given label).
Suppose that for all `x` in `Q` outside a small set `M` the points `x, T x, ..., T^(P-1) x` stay in
`Q`, and that exactly `c` of them lie in `L`.  Then `L` fills at most the fraction
`c / P + |Q ∩ M| / |Q|` of `Q` (`mul_card_label_le`).

This is the counting in case 3 of Lemma 1: `Q` is a tile of the odometer, `P` is a period of the
labels inside a block of the other transformation, and `c / P = 1 / m`.
-/

open Finset

namespace NoQuantitativeDye

variable {X : Type*}

/-- For an injective map `g`, at least as many points of `Q` as there are points of `L` in `Q` are
moved out of `Q` or into `L`. -/
theorem card_label_le_card_moved (g : X → X) (hg : Function.Injective g) (Q : Finset X) (L : Set X)
    [DecidablePred fun x ↦ x ∈ L] [DecidablePred fun x ↦ g x ∈ Q → g x ∈ L] :
    #{x ∈ Q | x ∈ L} ≤ #{x ∈ Q | g x ∈ Q → g x ∈ L} := by
  classical
  have h1 : #{x ∈ Q | ¬(g x ∈ Q → g x ∈ L)} ≤ #{x ∈ Q | ¬x ∈ L} := by
    refine card_le_card_of_injOn g (fun x hx ↦ ?_) hg.injOn
    have h := (mem_filter.1 (mem_coe.1 hx)).2
    exact mem_coe.2 (mem_filter.2 (Classical.not_imp.1 h))
  have h2 := card_filter_add_card_filter_not (s := Q) fun x ↦ x ∈ L
  have h3 := card_filter_add_card_filter_not (s := Q) fun x ↦ g x ∈ Q → g x ∈ L
  omega

/-- **The counting in case 3 of Lemma 1.** -/
theorem mul_card_label_le (T : Equiv.Perm X) (Q : Finset X) (L M : Set X)
    [DecidablePred fun x ↦ x ∈ L] [DecidablePred fun x ↦ x ∈ M] (P c : ℕ)
    (hQ : ∀ x ∈ Q, x ∉ M → ∀ a < P, (T ^ a) x ∈ Q)
    (hL : ∀ x ∈ Q, x ∉ M → #{a ∈ range P | (T ^ a) x ∈ L} = c) :
    P * #{x ∈ Q | x ∈ L} ≤ c * #Q + P * #{x ∈ Q | x ∈ M} := by
  classical
  have point : ∀ x ∈ Q, #{a ∈ range P | (T ^ a) x ∈ Q → (T ^ a) x ∈ L} ≤
      c + if x ∈ M then P else 0 := by
    intro x hx
    by_cases hM : x ∈ M
    · rw [if_pos hM]
      refine ((card_filter_le _ _).trans_eq (card_range P)).trans (Nat.le_add_left P c)
    · rw [if_neg hM, add_zero, ← hL x hx hM]
      refine card_le_card fun a ha ↦ ?_
      have h := mem_filter.1 ha
      exact mem_filter.2 ⟨h.1, h.2 (hQ x hx hM a (mem_range.1 h.1))⟩
  calc P * #{x ∈ Q | x ∈ L} = ∑ _a ∈ range P, #{x ∈ Q | x ∈ L} := by
        rw [sum_const, card_range, smul_eq_mul]
    _ ≤ ∑ a ∈ range P, #{x ∈ Q | (T ^ a) x ∈ Q → (T ^ a) x ∈ L} :=
        sum_le_sum fun a _ ↦ card_label_le_card_moved _ (T ^ a).injective Q L
    _ = ∑ x ∈ Q, #{a ∈ range P | (T ^ a) x ∈ Q → (T ^ a) x ∈ L} := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ x ∈ Q, (c + if x ∈ M then P else 0) := sum_le_sum point
    _ = c * #Q + P * #{x ∈ Q | x ∈ M} := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
          mul_comm c, mul_comm P]

end NoQuantitativeDye
