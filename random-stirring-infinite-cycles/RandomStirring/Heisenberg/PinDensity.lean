/-
Ported from openai/math, revision 0364b3e06d1c3b91010358658966a9ae79491f15,
lean/OAI/MathematicalPhysics/Heisenberg/PinDensity.lean.
Released there under the Apache License 2.0 (see LICENSE).
Changes here: module system and Lean 4.37; where weights occur, cycle weight one.
The changes are listed in PLAN.md.
-/
module

public import RandomStirring.Heisenberg.SimultaneousPins

@[expose] public section

namespace OAI

noncomputable section
open scoped Classical

namespace Heisenberg.Pin
attribute [-instance] Subtype.instDecidableEq
open Heisenberg.Cycle Heisenberg.Return
variable {V Ω : Type*} [Fintype V] [Fintype Ω]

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

lemma testPins_event (π : Equiv.Perm V) (E : Set V) (T : Finset V)
    (hET : Disjoint E (T : Set V)) :
    (∀ i ∈ testPins E T, nextPermutation π (E ∪ (T : Set V)) i ∈ testPins E T) ↔
      ∀ i ∈ T, ¬ HasHit π E i := by
  refine Iff.trans ?_ (nextPoint_preserves_iff π E (T : Set V) hET)
  simp only [mem_testPins]
  constructor
  · intro h i hi
    exact h ⟨i, Or.inr hi⟩ hi
  · intro h i hi
    exact h i hi

def returnFraction (μ : Ω → ℝ) (π : Ω → Equiv.Perm V) (E : Set V) (T : Finset V) : ℝ :=
  (∑ i ∈ testPins E T, ∑ ω,
    if nextPermutation (π ω) (E ∪ (T : Set V)) i ∈ testPins E T
    then pinDensity μ π (E ∪ (T : Set V)) ω else 0) / T.card

end Heisenberg.Pin

namespace Heisenberg.LayeredExchange
attribute [-instance] instDecidableEqProd
open Exposure Pin Return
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
