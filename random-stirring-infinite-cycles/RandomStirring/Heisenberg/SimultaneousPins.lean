/-
Ported from openai/math, revision 0364b3e06d1c3b91010358658966a9ae79491f15,
lean/OAI/MathematicalPhysics/Heisenberg/SimultaneousPins.lean.
Released there under the Apache License 2.0 (see LICENSE).
Changes here: module system and Lean 4.37; where weights occur, cycle weight one.
The changes are listed in PLAN.md.
-/
module

public import RandomStirring.Heisenberg.PolynomialLimits

@[expose] public section

namespace OAI

noncomputable section
open scoped Classical

namespace Heisenberg.Return
open Equiv
variable {V : Type*} [Fintype V]

theorem nextPoint_preserves_iff (π : Perm V) (E T : Set V)
    (hET : Disjoint E T) :
    (∀ i (hi : i ∈ T), (nextPoint π (E ∪ T) ⟨i, Or.inr hi⟩ : V) ∈ T) ↔
    ∀ i ∈ T, ¬ HasHit π E i := by
  constructor
  · intro hnext
    have hall (n : ℕ) : ∀ i ∈ T, (π ^ n) i ∉ E := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro i hi hE
        have hn : 0 < n := by
          by_contra h
          have hz : n = 0 := by omega
          rw [hz, pow_zero, Perm.one_apply] at hE
          exact Set.disjoint_left.mp hET hE hi
        let p : ↥(E ∪ T) := ⟨i, Or.inr hi⟩
        let m := nextTime π (E ∪ T) p
        have hm0 : 0 < m := nextTime_pos π (E ∪ T) p
        have hmn : m ≤ n := nextTime_min π (E ∪ T) p hn (Or.inl hE)
        have hlt : n - m < n := Nat.sub_lt hn hm0
        have hp : (nextPoint π (E ∪ T) p : V) ∈ T := hnext i hi
        have he : (π ^ (n - m)) (nextPoint π (E ∪ T) p : V) = (π ^ n) i := by
          rw [← nextPoint_spec, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hmn]
        exact ih _ hlt _ hp (he ▸ hE)
    intro i hi ⟨n, hn⟩
    exact hall n i hi hn
  · intro havoid i hi
    have hp := (nextPoint π (E ∪ T) ⟨i, Or.inr hi⟩).property
    rcases hp with hE | hT
    · exact False.elim (havoid i hi ⟨nextTime π (E ∪ T) ⟨i, Or.inr hi⟩,
        (nextPoint_spec π (E ∪ T) ⟨i, Or.inr hi⟩).symm ▸ hE⟩)
    · exact hT

end Heisenberg.Return

namespace Heisenberg.Pin
attribute [-instance] Subtype.instDecidableEq
open Heisenberg.Cycle Heisenberg.Return
variable {V Ω : Type*} [Fintype V] [Fintype Ω]

def pinPartition (μ : Ω → ℝ) (π : Ω → Equiv.Perm V) (P : Set V) : ℝ :=
  ∑ ω, μ ω * (1:ℝ)^missingCount (π ω) P

omit [Fintype V] in
lemma pinPartition_pos (μ : Ω → ℝ) (π : Ω → Equiv.Perm V)
    (hμ : ∀ ω, 0 ≤ μ ω) (hpos : 0 < ∑ ω, μ ω) (P : Set V) :
    0 < pinPartition μ π P := by
  apply hpos.trans_le
  apply Finset.sum_le_sum
  intro ω _
  exact le_mul_of_one_le_right (hμ ω) (one_le_pow₀ (by norm_num))

def pinDensity (μ : Ω → ℝ) (π : Ω → Equiv.Perm V) (P : Set V) (ω : Ω) : ℝ :=
  (μ ω * (1:ℝ)^missingCount (π ω) P) / pinPartition μ π P

omit [Fintype V] in
lemma pinDensity_nonneg (μ : Ω → ℝ) (π : Ω → Equiv.Perm V)
    (hμ : ∀ ω, 0 ≤ μ ω) (hpos : 0 < ∑ ω, μ ω) (P : Set V) (ω : Ω) :
    0 ≤ pinDensity μ π P ω :=
  div_nonneg (mul_nonneg (hμ ω) (by positivity)) (pinPartition_pos μ π hμ hpos P).le

omit [Fintype V] in
lemma pinDensity_sum (μ : Ω → ℝ) (π : Ω → Equiv.Perm V)
    (hμ : ∀ ω, 0 ≤ μ ω) (hpos : 0 < ∑ ω, μ ω) (P : Set V) :
    ∑ ω, pinDensity μ π P ω = 1 := by
  simp only [pinDensity, ← Finset.sum_div]
  change pinPartition μ π P / pinPartition μ π P = 1
  exact div_self (pinPartition_pos μ π hμ hpos P).ne'

end Heisenberg.Pin
end

end OAI
