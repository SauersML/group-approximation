import GroupApproximation.Stirring.Heisenberg.MatrixContraction
import GroupApproximation.Stirring.Heisenberg.MeshEnergy

/-!
# One exchange step with killing

`killedMatrix D σ` is the matrix of the permutation `σ` with every line removed that is outside `D`
before or after the step.  `residualMatrix` is the same for one clock tick in a fixed environment:
the swap that was revealed, or the mean over an independent coin.  `killedCoin` is the same step as an
operator, and `killedSweep_energy` gives the loss of energy in a sweep of such steps.

The mathematics is from OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*,
24 September 2026, Sections 4 and 7.  This file is a port of `KilledContractions.lean` in the Lean
proof that OpenAI published with it (github.com/openai/math, commit d8a83e95, Apache-2.0).  Names
and proofs are theirs; changed are the imports, the comments, repeated `open` lines and names that
differ in Mathlib v4.32.  Its middle part is in `MatrixContraction`.
-/

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace Classical

noncomputable section

namespace OAI

namespace Heisenberg.MeshPair
open scoped RealInnerProductSpace Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The permutation `σ` acting on vectors, with the value zero outside `I` afterwards. -/
def killedPermutation (I : Set V) (σ : Equiv.Perm V) (v : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V := WithLp.toLp 2 (fun i => if i ∈ I then v.ofLp (σ.symm i) else 0)

/-- One exchange with probability `t / 2`, with killing outside `I`. -/
def killedCoin (I : Set V) (a b : V) (t : ℝ) (v : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V := (1-t/2) • v + (t/2) • killedPermutation I (Equiv.swap a b) v

lemma killedCoin_generator (I : Set V) {a b : V} (hab : a ≠ b) (t : ℝ)
    (v : EuclideanSpace ℝ V) (hv : ∀ i ∉ I, v.ofLp i = 0) :
    killedCoin I a b t v = (1+t • generator (edgeVector I a b)) v := by
  ext i
  simp only [killedCoin,killedPermutation,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,_root_.add_apply,one_apply_eq_self,
    _root_.smul_apply,generator_apply]
  simp only [edge_inner]
  simp only [edgeVector,PiLp.sub_apply,PiLp.single_apply,Equiv.symm_swap]
  by_cases hi : i = a
  · subst i
    rw [Equiv.swap_apply_left]
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha,hb,hab,hv] <;> ring
  · by_cases hi' : i = b
    · subst i
      rw [Equiv.swap_apply_right]
      by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha,hb,Ne.symm hab,hv] <;> ring
    · rw [Equiv.swap_apply_of_ne_of_ne hi hi']
      by_cases hI : i ∈ I <;> simp [hi,hi',hI,hv]
      ring

omit [Fintype V] in
lemma killedCoin_support (I : Set V) (a b : V) (t : ℝ) (v : EuclideanSpace ℝ V)
    (hv : ∀ i ∉ I, v.ofLp i = 0) :
    ∀ i ∉ I, (killedCoin I a b t v).ofLp i = 0 := by
  intro i hi
  simp [killedCoin,killedPermutation,hi,hv i hi]

lemma killedCoin_bound (I : Set V) {a b : V} (hab : a ≠ b) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (v : EuclideanSpace ℝ V)
    (hv : ∀ i ∉ I, v.ofLp i = 0) : ‖killedCoin I a b t v‖ ≤ ‖v‖ := by
  rw [killedCoin_generator I hab t v hv]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (step_contraction _ (edge_norm I hab) ht ht1))

/-- The exchanges along the first `n` edges, one after another. -/
def killedSweep (I : Set V) (a b : ℕ → V) (t : ℝ) : ℕ → EuclideanSpace ℝ V → EuclideanSpace ℝ V
  | 0, v => v
  | n+1, v => killedCoin I (a n) (b n) t (killedSweep I a b t n v)

omit [Fintype V] in
lemma killedSweep_support (I : Set V) (a b : ℕ → V) (t : ℝ) (n : ℕ)
    (v : EuclideanSpace ℝ V) (hv : ∀ i ∉ I, v.ofLp i = 0) :
    ∀ i ∉ I, (killedSweep I a b t n v).ofLp i = 0 := by
  induction n with
  | zero => exact hv
  | succ n ih => exact killedCoin_support I (a n) (b n) t _ ih

lemma killedSweep_eq (I : Set V) (a b : ℕ → V) (n : ℕ)
    (hab : ∀ i<n, a i ≠ b i) (t : ℝ) (v : EuclideanSpace ℝ V)
    (hv : ∀ i ∉ I, v.ofLp i = 0) :
    killedSweep I a b t n v =
      MeshEnergy.sweep (fun i => generator (edgeVector I (a i) (b i))) n t v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [killedSweep,killedCoin_generator I (hab n (by omega)) t _
      (killedSweep_support I a b t n v hv),ih (fun i hi => hab i (by omega))]
    rfl

theorem killedSweep_energy (I : Set V) (a b : ℕ → V) (n : ℕ)
    (hab : ∀ i<n, a i ≠ b i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v : EuclideanSpace ℝ V, (∀ i ∉ I, v.ofLp i = 0) →
      |‖killedSweep I a b t n v‖^2 - ‖v‖^2 +
        t * ∑ i ∈ Finset.range n, (v.ofLp (a i)-v.ofLp (b i))^2| ≤ ε*|t| * ‖v‖^2 := by
  filter_upwards [sweep_energy I a b n hε] with t ht
  intro v hv
  rw [killedSweep_eq I a b n hab t v hv]
  have he : ∀ i, (if i ∈ I then v.ofLp i else 0) = v.ofLp i := by
    intro i
    split_ifs with hi
    · rfl
    · exact (hv i hi).symm
  simpa only [he] using ht v

end Heisenberg.MeshPair

namespace Heisenberg.MeshPair
open Heisenberg.MatrixContraction Matrix
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matrix of `σ` without the lines that are outside `D` before or after. -/
def killedMatrix (D : Set V) (σ : Equiv.Perm V) : Matrix V V ℝ := fun i j =>
  if j ∈ D ∧ σ j ∈ D then if i=σ j then 1 else 0 else 0

lemma killedMatrix_substochastic (D : Set V) (σ : Equiv.Perm V) :
    DoublySubstochastic (killedMatrix D σ) := by
  classical
  have h := of_partial_permutation (fun j => if j ∈ D ∧ σ j ∈ D then some (σ j) else none) (by
    intro i j a hi hj
    split_ifs at hi hj with hiD hjD
    exact σ.injective ((Option.some.inj hi).trans (Option.some.inj hj).symm))
  have he : killedMatrix D σ = (fun i j => if (if j ∈ D ∧ σ j ∈ D then some (σ j) else none) = some i then (1:ℝ) else 0) := by
    ext i j
    simp only [killedMatrix]
    split_ifs <;> simp_all [eq_comm]
  rw [he]
  convert h using 1
  apply Iff.of_eq
  apply congrArg DoublySubstochastic
  funext i j
  split_ifs <;> rfl

/-- One tick in a fixed environment: the coin `c` if it was revealed (`R`), otherwise the
mean over a coin with probability `p`. -/
def residualMatrix (D : Set V) (R : Prop) (c : Bool) (a b : V) (p : ℝ) : Matrix V V ℝ :=
  if R then killedMatrix D (if c then Equiv.swap a b else 1)
  else (1-p) • killedMatrix D 1 + p • killedMatrix D (Equiv.swap a b)

lemma residualMatrix_substochastic (D : Set V) (R : Prop) (c : Bool)
    (a b : V) (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    DoublySubstochastic (residualMatrix D R c a b p) := by
  by_cases hR : R
  · simp only [residualMatrix,if_pos hR]
    apply killedMatrix_substochastic
  · simp only [residualMatrix,if_neg hR]
    have h := weighted_average (fun z : Bool => if z then p else 1-p)
      (by intro z; cases z <;> simp <;> linarith)
      (by simp) (fun z => killedMatrix D (if z then Equiv.swap a b else 1))
      (fun _ => killedMatrix_substochastic _ _)
    have he : (1-p) • killedMatrix D 1 + p • killedMatrix D (Equiv.swap a b) =
        (fun i j => ∑ z : Bool,(if z then p else 1-p)*killedMatrix D (if z then Equiv.swap a b else 1) i j) := by
      ext i j
      simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_comm]
    rw [he]
    exact h

/-- A matrix as a linear map of the Euclidean space. -/
def euclideanMap (K : Matrix V V ℝ) : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun v := WithLp.toLp 2 (K *ᵥ v.ofLp)
  map_add' v w := by ext i; simp [Matrix.mulVec_add]
  map_smul' r v := by ext i; simp [Matrix.mulVec_smul]

omit [DecidableEq V] in
@[simp] lemma euclideanMap_apply (K : Matrix V V ℝ) (v : EuclideanSpace ℝ V) (i : V) :
    (euclideanMap K v).ofLp i=(K *ᵥ v.ofLp) i := rfl

omit [DecidableEq V] in
lemma euclideanMap_contraction (K : Matrix V V ℝ) (hK : DoublySubstochastic K)
    (v : EuclideanSpace ℝ V) : ‖euclideanMap K v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact contraction hK v.ofLp

lemma killedMatrix_apply (D : Set V) (σ : Equiv.Perm V) (v : EuclideanSpace ℝ V)
    (hv : ∀ i ∉ D,v.ofLp i=0) :
    euclideanMap (killedMatrix D σ) v = killedPermutation D σ v := by
  ext i
  simp only [euclideanMap_apply,Matrix.mulVec,dotProduct,killedMatrix,killedPermutation]
  rw [Finset.sum_eq_single (σ.symm i)]
  · by_cases hi : i ∈ D <;> by_cases hj : σ.symm i ∈ D <;> simp [hi,hj,hv]
  · intro j _ hj
    have hh : i ≠ σ j := by intro he; apply hj; exact (σ.symm_apply_eq.mpr he).symm
    simp [hh]
  · simp

lemma killedMatrix_identity (D : Set V) (v : EuclideanSpace ℝ V)
    (hv : ∀ i ∉ D,v.ofLp i=0) : euclideanMap (killedMatrix D 1) v=v := by
  rw [killedMatrix_apply D 1 v hv]
  ext i
  by_cases hi : i ∈ D
  · simp only [killedPermutation,hi,ite_true]
    rfl
  · simp [killedPermutation,hi,hv]

lemma residual_quiet (H D : Set V) (a b : V) (p : ℝ)
    (v : EuclideanSpace ℝ V) (hv : ∀ i ∉ D,v.ofLp i=0) :
    euclideanMap (residualMatrix D (a ∉ H ∨ b ∉ H) false a b p) v =
      if a ∈ H ∧ b ∈ H then killedCoin D a b (2*p) v else v := by
  by_cases hh : a ∈ H ∧ b ∈ H
  · simp only [residualMatrix,show ¬(a ∉ H ∨ b ∉ H) by tauto,ite_false,if_pos hh]
    have he : euclideanMap ((1-p) • killedMatrix D 1 + p • killedMatrix D (Equiv.swap a b)) v =
        (1-p) • euclideanMap (killedMatrix D 1) v + p • euclideanMap (killedMatrix D (Equiv.swap a b)) v := by
      ext i
      simp only [euclideanMap_apply,Matrix.add_mulVec,Matrix.smul_mulVec,PiLp.add_apply,
        PiLp.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [he,killedMatrix_identity D v hv,killedMatrix_apply D _ v hv]
    simp [killedCoin]
  · simp only [residualMatrix,show a ∉ H ∨ b ∉ H by tauto,ite_true,Bool.false_eq_true,
      ite_false,if_neg hh]
    exact killedMatrix_identity D v hv

end Heisenberg.MeshPair

end OAI
