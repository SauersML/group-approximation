/-
Taken from the Lean library of github.com/openai/math, file
lean/OAI/MathematicalPhysics/Heisenberg/PinDensity.lean,
commit d8a83e95f2784780115951f4e26343f0de305676, Apache License 2.0.
Changed here: imports; the definitions of the law with pins and of the mean share of returns, from SimultaneousPins.lean and PinDensity.lean, with weight 1; nothing about the pin test.
-/
import Mathlib
import EndlessLoops.Heisenberg.ReturnConditioning

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace Heisenberg.Pin
open Heisenberg.Cycle Heisenberg.Return
variable {V Ω : Type*} [Fintype V] [Fintype Ω]

def pinPartition (μ : Ω → ℝ) (π : Ω → Equiv.Perm V) (P : Set V) : ℝ :=
  ∑ ω, μ ω * (1 : ℝ) ^ missingCount (π ω) P

omit [Fintype V] in
lemma pinPartition_pos (μ : Ω → ℝ) (π : Ω → Equiv.Perm V)
    (hμ : ∀ ω, 0 ≤ μ ω) (hpos : 0 < ∑ ω, μ ω) (P : Set V) :
    0 < pinPartition μ π P := by
  apply hpos.trans_le
  apply Finset.sum_le_sum
  intro ω _
  exact le_mul_of_one_le_right (hμ ω) (one_le_pow₀ (by norm_num))

def pinDensity (μ : Ω → ℝ) (π : Ω → Equiv.Perm V) (P : Set V) (ω : Ω) : ℝ :=
  (μ ω * (1 : ℝ) ^ missingCount (π ω) P) / pinPartition μ π P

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

def testPins (E : Set V) (T : Finset V) : Finset ↥(E ∪ (T : Set V)) :=
  T.subtype (fun i => i ∈ E ∪ (T : Set V))

omit [Fintype V] in
@[simp] lemma mem_testPins (E : Set V) (T : Finset V) (i : ↥(E ∪ (T : Set V))) :
    i ∈ testPins E T ↔ (i : V) ∈ T := Finset.mem_subtype

omit [Fintype V] in
@[simp] lemma card_testPins (E : Set V) (T : Finset V) :
    (testPins E T).card = T.card := by
  rw [testPins, Finset.card_subtype, Finset.filter_eq_self.mpr]
  intro i hi
  exact Or.inr hi

def returnFraction (μ : Ω → ℝ) (π : Ω → Equiv.Perm V) (E : Set V) (T : Finset V) : ℝ :=
  (∑ i ∈ testPins E T, ∑ ω,
    if nextPermutation (π ω) (E ∪ (T : Set V)) i ∈ testPins E T
    then pinDensity μ π (E ∪ (T : Set V)) ω else 0) / T.card

end Heisenberg.Pin

namespace Heisenberg.LayeredExchange
attribute [-instance] instDecidableEqProd
variable {V : Type*} [Fintype V]

def layerWeight {n : ℕ} (p : Fin n → ℝ) (c : Fin n → Bool) : ℝ :=
  ∏ i,if c i then p i else 1-p i

def coinWiring {n : ℕ} (s : Equiv.Perm (Fin n)) (a b : Fin n → V)
    (c : Fin n → Bool) : Equiv.Perm (Fin n × V) :=
  wiring s (fun i => if c i then Equiv.swap (a i) (b i) else 1)

lemma layerWeight_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i,0 ≤ p i ∧ p i ≤ 1) :
    ∀ c,0 ≤ layerWeight p c := by
  intro c
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith [(hp i).1,(hp i).2]

lemma layerWeight_sum {n : ℕ} (p : Fin n → ℝ) : (∑ c,layerWeight p c)=1 := by
  unfold layerWeight
  rw [←Fintype.prod_sum (fun i (c : Bool) => if c then p i else 1-p i)]
  simp

end Heisenberg.LayeredExchange
end

end OAI
