import Mathlib.Algebra.Order.Chebyshev
import GroupApproximation.MarkovChain.Moves

/-!
# Large jumps made of small moves

Let a chain be given by moves `T x u` with the rates `c x u`, and let `P` be a finite set of larger
jumps.  Suppose that each jump `p` is composed of at most `k` moves, that its weight `m p` is at
most `B` times the weight of each move on the way, and that no move from a given state is used more
than `N` times in total.  Then the energy of the jumps is at most `k * B * N` times the energy of
the chain (`sum_jumps_le`).  This is the method of canonical paths of M. Jerrum and A. Sinclair, in
the form of P. Diaconis and L. Saloff-Coste.
-/

set_option autoImplicit false

open Finset

namespace FiniteMarkov

variable {Ω I P : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]

/-- **Canonical paths.**  The jump `p` leads from `γ p 0` to `γ p (len p)`.  On the way the move
`u p j` leads from `γ p j` to `γ p (j + 1)`. -/
theorem sum_jumps_le {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) {c : Ω → I → ℝ} (hc : ∀ x v, 0 ≤ c x v)
    {T : Ω → I → Ω} (s : Finset P) {m : P → ℝ} (hm0 : ∀ p ∈ s, 0 ≤ m p) {len : P → ℕ}
    {γ : P → ℕ → Ω} {u : P → ℕ → I} {k N : ℕ} {B : ℝ} (hB : 0 ≤ B) (hk : ∀ p ∈ s, len p ≤ k)
    (hstep : ∀ p ∈ s, ∀ j < len p, γ p (j + 1) = T (γ p j) (u p j))
    (hm : ∀ p ∈ s, ∀ j < len p, m p ≤ B * (μ (γ p j) * c (γ p j) (u p j)))
    (hN : ∀ y : Ω × I,
      ((s.sigma fun p ↦ range (len p)).filter fun q ↦ (γ q.1 q.2, u q.1 q.2) = y).card ≤ N)
    (f : Ω → ℝ) :
    ∑ p ∈ s, m p * (f (γ p 0) - f (γ p (len p))) ^ 2 ≤
      k * B * N * ∑ x, ∑ v, μ x * c x v * (f x - f (T x v)) ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e : Ω × I → ℝ, ∀ y, e y = μ y.1 * c y.1 y.2 * (f y.1 - f (T y.1 y.2)) ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have he0 : ∀ y, 0 ≤ e y := by
    intro y
    rw [he y]
    exact mul_nonneg (mul_nonneg (hμ _) (hc _ _)) (sq_nonneg _)
  have h1 : ∀ p ∈ s, m p * (f (γ p 0) - f (γ p (len p))) ^ 2 ≤
      ∑ j ∈ range (len p), k * B * e (γ p j, u p j) := by
    intro p hp
    have h2 : f (γ p 0) - f (γ p (len p)) =
        ∑ j ∈ range (len p), (f (γ p j) - f (γ p (j + 1))) :=
      (sum_range_sub' (fun j ↦ f (γ p j)) (len p)).symm
    have h3 : (∑ j ∈ range (len p), (f (γ p j) - f (γ p (j + 1)))) ^ 2 ≤
        (len p : ℝ) * ∑ j ∈ range (len p), (f (γ p j) - f (γ p (j + 1))) ^ 2 := by
      have h4 := sq_sum_le_card_mul_sum_sq (s := range (len p))
        (f := fun j ↦ f (γ p j) - f (γ p (j + 1)))
      rwa [card_range] at h4
    have h5 : (len p : ℝ) ≤ k := Nat.cast_le.2 (hk p hp)
    have h6 : 0 ≤ ∑ j ∈ range (len p), (f (γ p j) - f (γ p (j + 1))) ^ 2 :=
      sum_nonneg fun j _ ↦ sq_nonneg _
    calc m p * (f (γ p 0) - f (γ p (len p))) ^ 2
        ≤ m p * (k * ∑ j ∈ range (len p), (f (γ p j) - f (γ p (j + 1))) ^ 2) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h5 h6)) (hm0 p hp)
      _ = ∑ j ∈ range (len p), k * (m p * (f (γ p j) - f (γ p (j + 1))) ^ 2) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ range (len p), k * B * e (γ p j, u p j) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj' := mem_range.1 hj
          have h7 := mul_le_mul_of_nonneg_right (hm p hp j hj')
            (sq_nonneg (f (γ p j) - f (γ p (j + 1))))
          have h8 : e (γ p j, u p j) =
              μ (γ p j) * c (γ p j) (u p j) * (f (γ p j) - f (γ p (j + 1))) ^ 2 := by
            rw [he, hstep p hp j hj']
          rw [h8, mul_assoc (k : ℝ) B]
          refine mul_le_mul_of_nonneg_left (h7.trans (le_of_eq ?_)) (Nat.cast_nonneg k)
          ring
  calc ∑ p ∈ s, m p * (f (γ p 0) - f (γ p (len p))) ^ 2
      ≤ ∑ p ∈ s, ∑ j ∈ range (len p), k * B * e (γ p j, u p j) := sum_le_sum h1
    _ = ∑ q ∈ s.sigma fun p ↦ range (len p), k * B * e (γ q.1 q.2, u q.1 q.2) :=
        sum_sigma' s (fun p ↦ range (len p)) fun p j ↦ k * B * e (γ p j, u p j)
    _ = ∑ y, ∑ q ∈ (s.sigma fun p ↦ range (len p)).filter fun q ↦ (γ q.1 q.2, u q.1 q.2) = y,
          k * B * e (γ q.1 q.2, u q.1 q.2) :=
        (sum_fiberwise (s.sigma fun p ↦ range (len p)) (fun q ↦ (γ q.1 q.2, u q.1 q.2))
          fun q ↦ k * B * e (γ q.1 q.2, u q.1 q.2)).symm
    _ ≤ ∑ y, (N : ℝ) * (k * B * e y) := by
        refine sum_le_sum fun y _ ↦ ?_
        have h2 : ∑ q ∈ (s.sigma fun p ↦ range (len p)).filter
            (fun q ↦ (γ q.1 q.2, u q.1 q.2) = y), k * B * e (γ q.1 q.2, u q.1 q.2) =
            ∑ q ∈ (s.sigma fun p ↦ range (len p)).filter
              (fun q ↦ (γ q.1 q.2, u q.1 q.2) = y), k * B * e y :=
          sum_congr rfl fun q hq ↦ by rw [(mem_filter.1 hq).2]
        rw [h2, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN y))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hB) (he0 y))
    _ = k * B * N * ∑ y, e y := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring
    _ = k * B * N * ∑ x, ∑ v, μ x * c x v * (f x - f (T x v)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [he]

end FiniteMarkov
