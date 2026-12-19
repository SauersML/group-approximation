import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Products of few elements of a set

`IsChain B N u` says that `u` is a product of at most `N` elements of `B`. The elements `h s` of a
one-parameter group whose elements `h s` with `|s| ≤ 1` are in `B` are products of at most
`⌈|s|⌉` elements (`IsChain.path`).
-/

namespace GroupApproximation.Taut.Cusp

variable {G : Type*} [Group G]

/-- `u` is a product of at most `N` elements of `B`. -/
def IsChain (B : Set G) (N : ℕ) (u : G) : Prop :=
  ∃ l : List G, l.length ≤ N ∧ (∀ v ∈ l, v ∈ B) ∧ l.prod = u

variable {B : Set G}

theorem IsChain.of_mem {u : G} (h : u ∈ B) : IsChain B 1 u :=
  ⟨[u], le_rfl, fun v hv => by rwa [List.mem_singleton.1 hv], by simp⟩

theorem IsChain.mul {M N : ℕ} {u v : G} (hu : IsChain B M u) (hv : IsChain B N v) :
    IsChain B (M + N) (u * v) := by
  obtain ⟨l, hl, hlB, rfl⟩ := hu
  obtain ⟨k, hk, hkB, rfl⟩ := hv
  refine ⟨l ++ k, ?_, fun x hx => ?_, by rw [List.prod_append]⟩
  · rw [List.length_append]
    exact add_le_add hl hk
  · exact (List.mem_append.1 hx).elim (hlB x) (hkB x)

theorem IsChain.pow {u : G} (h : u ∈ B) (k : ℕ) : IsChain B k (u ^ k) :=
  ⟨List.replicate k u, by rw [List.length_replicate], fun v hv => by
    rwa [List.eq_of_mem_replicate hv], List.prod_replicate k u⟩

/-- The elements of a one-parameter group. -/
theorem IsChain.path {h : ℝ → G} (h0 : h 0 = 1) (hadd : ∀ s t, h (s + t) = h s * h t)
    (hB : ∀ s, |s| ≤ 1 → h s ∈ B) (s : ℝ) : IsChain B ⌈|s|⌉₊ (h s) := by
  have hpow : ∀ (k : ℕ) (t : ℝ), h (k * t) = h t ^ k := fun k t => by
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul, h0, pow_zero]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈|s|⌉₊ := ⟨_, rfl⟩
  have hsk : |s| ≤ k := hk ▸ Nat.le_ceil _
  rw [← hk]
  rcases Nat.eq_zero_or_pos k with h1 | h1
  · rw [h1, Nat.cast_zero] at hsk
    have h2 : s = 0 := abs_eq_zero.1 (le_antisymm hsk (abs_nonneg s))
    refine ⟨[], Nat.zero_le _, fun v hv => by simp at hv, ?_⟩
    rw [h2, h0, List.prod_nil]
  · have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 h1
    have h2 : h s = h (s / k) ^ k := by
      rw [← hpow]
      congr 1
      field_simp
    rw [h2]
    refine IsChain.pow (hB _ ?_) k
    rw [abs_div, abs_of_pos hk0]
    exact div_le_one_of_le₀ hsk hk0.le

end GroupApproximation.Taut.Cusp
