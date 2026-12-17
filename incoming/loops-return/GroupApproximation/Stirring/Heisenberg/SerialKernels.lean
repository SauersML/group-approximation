import GroupApproximation.Stirring.Heisenberg.HittingFunction
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# One turn cut into steps

The walk around the time circle is a walk on pairs (time, place), with the matrix `cyclicKernel n K`,
where `K t` is the step from the time `t` to the next.  `product (n + 1) K` is the matrix of one full
turn.  The hitting function for targets at the time `0` has the same energy for both
(`cyclic_hitting_energy`), so that the walk may be looked at once per turn.  `mean_product`: the mean
of a product of independent steps is the product of the means.

The mathematics is from OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*,
24 September 2026, Sections 4 and 7.  This file is a port of `CyclicEnergy.lean` in the Lean proof
that OpenAI published with it (github.com/openai/math, commit d8a83e95, Apache-2.0).  Names and
proofs are theirs; changed are the imports, the comments, repeated `open` lines and names that
differ in Mathlib v4.32.  It is the part of that file that needs no exposure.
-/

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace OAI

namespace Heisenberg.Serial

section
open Matrix
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B]

/-- The product of the steps `K 0, …, K (n - 1)`, the first one acting first. -/
def product : (n : ℕ) → (Fin n → Matrix V V ℝ) → Matrix V V ℝ
  | 0,_ => 1
  | n+1,K => product n (fun i => K i.succ)*K 0

/-- The first entry and the others. -/
private def split (n : ℕ) : (Fin (n+1) → B) ≃ B × (Fin n → B) where
  toFun c := (c 0,fun i => c i.succ)
  invFun c := Fin.cons c.1 c.2
  left_inv c := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv c := by rfl

/-- The mean of a product of independent steps is the product of the means. -/
theorem mean_product (n : ℕ) (w : Fin n → B → ℝ)
    (K : Fin n → B → Matrix V V ℝ) :
    (∑ c : Fin n → B,(∏ i,w i (c i)) • product n (fun i => K i (c i))) =
      product n (fun i => ∑ b,w i b • K i b) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [Fintype.sum_equiv (split n) _
      (fun c => (w 0 c.1*(∏ i,w i.succ (c.2 i))) •
        (product n (fun i => K i.succ (c.2 i))*K 0 c.1))]
    · simp only [Fintype.sum_prod_type,product]
      have he (b : B) (c : Fin n → B) :
          (w 0 b*(∏ i,w i.succ (c i))) •
            (product n (fun i => K i.succ (c i))*K 0 b) =
          ((∏ i,w i.succ (c i)) • product n (fun i => K i.succ (c i)))*(w 0 b • K 0 b) := by
        rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
      simp_rw [he,←Finset.sum_mul,ih,←Finset.mul_sum]
    · intro c
      rw [Fin.prod_univ_succ,product]
      rfl

end

open Matrix Heisenberg.Hitting
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma backward_profile (n : ℕ) (K : Fin n → Matrix V V ℝ) (f : Fin (n+1) → V → ℝ)
    (hf : ∀ i,(K i).transpose*ᵥ f i.succ=f i.castSucc) :
    (product n K).transpose*ᵥ f (Fin.last n)=f 0 := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product,Matrix.transpose_mul,←Matrix.mulVec_mulVec]
    have hh := ih (fun i => K i.succ) (fun i => f i.succ) (fun i => hf i.succ)
    change (product n (fun i => K i.succ)).transpose*ᵥ f (Fin.last (n+1))=f 1 at hh
    rw [hh]
    exact hf 0

/-- The walk on pairs (time, place). -/
def cyclicKernel (n : ℕ) (K : Fin (n+1) → Matrix V V ℝ) :
    Matrix (Fin (n+1) × V) (Fin (n+1) × V) ℝ :=
  fun i j => if i.1=finRotate (n+1) j.1 then K j.1 i.2 j.2 else 0

omit [DecidableEq V] in
lemma cyclicKernel_backward (n : ℕ) (K : Fin (n+1) → Matrix V V ℝ)
    (f : Fin (n+1) × V → ℝ) (t : Fin (n+1)) (v : V) :
    backward (cyclicKernel n K) f (t,v) =
      ((K t).transpose*ᵥ (fun w => f (finRotate (n+1) t,w))) v := by
  simp only [backward,cyclicKernel,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (finRotate (n+1) t)]
  · simp [Matrix.mulVec,dotProduct]
  · intro u _ hu
    simp only [hu, ite_false, zero_mul, Finset.sum_const_zero]
  · simp

omit [DecidableEq V] in
lemma cyclicKernel_substochastic (n : ℕ) (K : Fin (n+1) → Matrix V V ℝ)
    (hK : ∀ t,DoublySubstochastic (K t)) : DoublySubstochastic (cyclicKernel n K) := by
  constructor
  · intro ⟨t,i⟩ ⟨u,j⟩
    dsimp [cyclicKernel]
    split_ifs
    · exact (hK u).nonneg i j
    · rfl
  · intro ⟨t,i⟩
    simp only [cyclicKernel,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((finRotate (n+1)).symm t)]
    · simpa using (hK ((finRotate (n+1)).symm t)).row i
    · intro u _ hu
      have he : t≠finRotate (n+1) u := by
        intro h
        exact hu (by rw [h,Equiv.symm_apply_apply])
      simp only [he, ite_false, Finset.sum_const_zero]
    · simp
  · intro ⟨t,j⟩
    simp only [cyclicKernel,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (finRotate (n+1) t)]
    · simpa using (hK t).col j
    · intro u _ hu
      simp only [hu, ite_false, Finset.sum_const_zero]
    · simp

lemma cyclic_backward_return (n : ℕ) (K : Fin (n+1) → Matrix V V ℝ)
    (f : Fin (n+1) → V → ℝ)
    (hf : ∀ t,t≠0 → (K t).transpose*ᵥ f (finRotate (n+1) t)=f t) :
    (product (n+1) K).transpose*ᵥ f 0=(K 0).transpose*ᵥ f (finRotate (n+1) 0) := by
  have hh := backward_profile n (fun i => K i.succ)
    (fun i => f (finRotate (n+1) i)) (by
      intro i
      rw [show finRotate (n+1) i.castSucc=i.succ from finRotate_of_lt i.isLt]
      exact hf i.succ (Fin.succ_ne_zero i))
  rw [finRotate_last] at hh
  rw [product,Matrix.transpose_mul,←Matrix.mulVec_mulVec,hh]

/-- The targets at the time `0`. -/
def cutTargets (n : ℕ) (T : Finset V) : Finset (Fin (n+1) × V) :=
  T.image (fun v => (0,v))

omit [Fintype V] in
lemma mem_cutTargets (n : ℕ) (T : Finset V) (t : Fin (n+1)) (v : V) :
    (t,v)∈cutTargets n T ↔ t=0 ∧ v∈T := by simp [cutTargets,and_comm,eq_comm]

/-- The energy of the hitting function is the same step by step and turn by turn. -/
theorem cyclic_hitting_energy (n : ℕ) (K : Fin (n+1) → Matrix V V ℝ)
    (hK : ∀ t,DoublySubstochastic (K t)) (T : Finset V) :
    let F := hitting (cyclicKernel n K) (cutTargets n T)
    energy (cyclicKernel n K) F = energy (product (n+1) K) (fun v => F (0,v)) := by
  dsimp only
  let U := cyclicKernel n K
  let F := hitting U (cutTargets n T)
  have hU := cyclicKernel_substochastic n K hK
  have hf (t : Fin (n+1)) (ht : t≠0) :
      (K t).transpose*ᵥ (fun v => F (finRotate (n+1) t,v))=(fun v => F (t,v)) := by
    funext v
    rw [←cyclicKernel_backward]
    exact hitting_harmonic hU (cutTargets n T) (by simp [mem_cutTargets,ht])
  have hr := cyclic_backward_return n K (fun t v => F (t,v)) hf
  have hr' (v : V) : backward (product (n+1) K) (fun v => F (0,v)) v=backward U F (0,v) := by
    rw [cyclicKernel_backward]
    exact congrFun hr v
  rw [energy_transpose]
  change (∑ z,F z*(F z-backward U F z))=energy _ _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (0:Fin (n+1))]
  · rw [energy_transpose]
    apply Finset.sum_congr rfl
    intro v _
    rw [hr']
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro v _
    have hh := hitting_harmonic hU (cutTargets n T) (i:=(t,v)) (by simp [mem_cutTargets,ht])
    change backward U F (t,v)=F (t,v) at hh
    rw [hh,sub_self,mul_zero]
  · simp

end Heisenberg.Serial

end OAI
