import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The energy that one sweep of small exchange steps takes away

A sweep is a product of steps `1 + t D_i`.  For small `t` it changes the square of the norm of `v` by
`2 t ⟨v, ∑ D_i v⟩`, up to an error that is small against `t ‖v‖ ^ 2`, uniformly in `v`
(`uniform_energy_error`).  For exchange steps with killing outside `I` this is `-t` times the sum of
the squares of the differences along the edges (`sweep_energy`), and a single step does not enlarge
the norm (`step_contraction`).

The mathematics is from OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*,
24 September 2026, Sections 4 and 7.  This file is a port of `LayerEnergy.lean` in the Lean proof
that OpenAI published with it (github.com/openai/math, commit d8a83e95, Apache-2.0).  Names and
proofs are theirs; changed are the imports, the comments, repeated `open` lines and names that
differ in Mathlib v4.32.  It is the second half of that file.
-/

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace Classical

noncomputable section

namespace OAI

namespace Heisenberg.MeshEnergy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Continuous linear maps of a space into itself. -/
abbrev Op := E →L[ℝ] E

variable [CompleteSpace E]

lemma square_derivative {F : ℝ → Op (E:=E)} {D : Op (E:=E)}
    (h0 : F 0 = 1) (hD : HasDerivAt F D 0) :
    HasDerivAt (fun t => (ContinuousLinearMap.adjoint (F t)) * F t)
      (ContinuousLinearMap.adjoint D + D) 0 := by
  have ha := (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=E) (F:=E)).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hD
  change HasDerivAt (fun t => ContinuousLinearMap.adjoint (F t)) (ContinuousLinearMap.adjoint D) 0 at ha
  have hh := ha.clm_comp hD
  change HasDerivAt (fun t => (ContinuousLinearMap.adjoint (F t))*F t)
    ((ContinuousLinearMap.adjoint D)*F 0 + (ContinuousLinearMap.adjoint (F 0))*D) 0 at hh
  simpa only [h0,ContinuousLinearMap.adjoint_one,one_mul,mul_one] using hh

theorem uniform_energy_error {F : ℝ → Op (E:=E)} {D : Op (E:=E)}
    (h0 : F 0 = 1) (hD : HasDerivAt F D 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v : E,
      |‖F t v‖^2 - ‖v‖^2 - 2*t*⟪v,D v⟫| ≤ ε*|t| *‖v‖^2 := by
  have hh := (square_derivative h0 hD).isLittleO.def hε
  filter_upwards [hh] with t ht
  intro v
  let R : Op (E:=E) := (ContinuousLinearMap.adjoint (F t))*F t - 1 -
    t • (ContinuousLinearMap.adjoint D + D)
  have hR : ‖R‖ ≤ ε*|t| := by
    simpa only [h0,sub_zero,ContinuousLinearMap.adjoint_one,mul_one,
      Real.norm_eq_abs] using ht
  have he : ⟪v,R v⟫ = ‖F t v‖^2 - ‖v‖^2 - 2*t*⟪v,D v⟫ := by
    simp only [R,_root_.sub_apply,mul_apply_eq_comp,
      one_apply_eq_self,_root_.smul_apply,
      _root_.add_apply,inner_sub_right,inner_smul_right,
      inner_add_right,ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq,
      real_inner_comm (D v) v]
    ring
  rw [← he]
  calc
    _ ≤ ‖v‖ * ‖R v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖R‖*‖v‖) := mul_le_mul_of_nonneg_left (R.le_opNorm v) (norm_nonneg _)
    _ ≤ ‖v‖ * ((ε*|t|)*‖v‖) := by gcongr
    _ = _ := by ring

theorem finite_uniform_energy_error {I : Type*} [Finite I]
    (F : I → ℝ → Op (E:=E)) (D : I → Op (E:=E))
    (h0 : ∀ i, F i 0 = 1) (hD : ∀ i, HasDerivAt (F i) (D i) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i v,
      |‖F i t v‖^2 - ‖v‖^2 - 2*t*⟪v,D i v⟫| ≤ ε*|t| *‖v‖^2 := by
  exact Filter.eventually_all.mpr fun i => uniform_energy_error (h0 i) (hD i) hε

/-- The product of the steps `1 + t D_i` for `i < n`, the first one acting first. -/
def sweep (D : ℕ → Op (E:=E)) : ℕ → ℝ → Op (E:=E)
  | 0, _ => 1
  | n+1, t => (1+t • D n) * sweep D n t

omit [CompleteSpace E] in
@[simp] lemma sweep_zero (D : ℕ → Op (E:=E)) (n : ℕ) : sweep D n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sweep,ih]

omit [CompleteSpace E] in
lemma sweep_derivative (D : ℕ → Op (E:=E)) (n : ℕ) :
    HasDerivAt (sweep D n) (∑ i ∈ Finset.range n, D i) 0 := by
  induction n with
  | zero => simpa [sweep] using hasDerivAt_const (0:ℝ) (1 : Op (E:=E))
  | succ n ih =>
    have hd : HasDerivAt (fun t : ℝ => (1:Op (E:=E))+t • D n) (D n) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (D n) |>.const_add 1
    have hh := hd.clm_comp ih
    change HasDerivAt (sweep D (n+1)) (D n * sweep D n 0 +
      (1+(0:ℝ) • D n) * (∑ i ∈ Finset.range n, D i)) 0 at hh
    simpa only [sweep_zero,zero_smul,add_zero,zero_add,mul_one,one_mul,Finset.sum_range_succ,add_comm] using hh

end Heisenberg.MeshEnergy
namespace Heisenberg.MeshPair
open MeshEnergy
open scoped RealInnerProductSpace Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The generator of one exchange step along the vector `w`. -/
def generator (w : E) : E →L[ℝ] E := (-1/2:ℝ) • (innerSL ℝ w).smulRight w

lemma generator_apply (w v : E) : generator w v = (-⟪w,v⟫/2) • w := by
  simp only [generator,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_smul]
  congr 1
  ring

lemma generator_energy (w v : E) : -⟪v,generator w v⟫ = (1/2:ℝ)*⟪w,v⟫^2 := by
  rw [generator_apply,inner_smul_right,real_inner_comm v w]
  ring

lemma step_norm_square (w v : E) (t : ℝ) :
    ‖(1+t • generator w) v‖^2 =
      ‖v‖^2-t*⟪w,v⟫^2+(t^2/4)*⟪w,v⟫^2*‖w‖^2 := by
  simp only [_root_.add_apply,one_apply_eq_self,_root_.smul_apply,generator_apply,smul_smul,norm_add_sq_real,
    inner_smul_right,real_inner_comm v w,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma step_contraction (w : E) (hw : ‖w‖^2 ≤ 2) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(1+t • generator w : E →L[ℝ] E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [step_norm_square]
  have hsmall : t^2/4*‖w‖^2 ≤ t := by
    have hh := mul_le_mul_of_nonneg_left hw (show 0 ≤ t^2/4 by positivity)
    have hh' : t^2 ≤ t := by nlinarith
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ⟪w,v⟫)
  nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The difference of the unit vectors at `a` and `b`, each only if it lies in `I`. -/
def edgeVector (I : Set V) (a b : V) : EuclideanSpace ℝ V :=
  EuclideanSpace.single a (if a ∈ I then 1 else 0) -
    EuclideanSpace.single b (if b ∈ I then 1 else 0)

lemma edge_inner (I : Set V) (a b : V) (v : EuclideanSpace ℝ V) :
    ⟪edgeVector I a b,v⟫ = (if a ∈ I then v.ofLp a else 0) -
      (if b ∈ I then v.ofLp b else 0) := by
  simp only [edgeVector,inner_sub_left,EuclideanSpace.inner_single_left]
  split_ifs <;> simp

lemma edge_norm (I : Set V) {a b : V} (hab : a ≠ b) : ‖edgeVector I a b‖^2 ≤ 2 := by
  rw [← real_inner_self_eq_norm_sq,edge_inner]
  simp only [edgeVector,PiLp.sub_apply,PiLp.single_apply]
  split_ifs <;> simp_all
  norm_num

theorem sweep_dirichlet (I : Set V) (a b : ℕ → V) (n : ℕ)
    (v : EuclideanSpace ℝ V) :
    -⟪v,(∑ i ∈ Finset.range n, generator (edgeVector I (a i) (b i))) v⟫ =
      (1/2:ℝ) * ∑ i ∈ Finset.range n,
        ((if a i ∈ I then v.ofLp (a i) else 0) -
          (if b i ∈ I then v.ofLp (b i) else 0))^2 := by
  simp only [_root_.sum_apply,inner_sum,← Finset.sum_neg_distrib,
    generator_energy,edge_inner,Finset.mul_sum]

theorem sweep_energy (I : Set V) (a b : ℕ → V) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v : EuclideanSpace ℝ V,
      |‖sweep (fun i => generator (edgeVector I (a i) (b i))) n t v‖^2 - ‖v‖^2 +
        t * ∑ i ∈ Finset.range n,
          ((if a i ∈ I then v.ofLp (a i) else 0) -
            (if b i ∈ I then v.ofLp (b i) else 0))^2| ≤ ε*|t| * ‖v‖^2 := by
  have hh := uniform_energy_error (sweep_zero (fun i => generator (edgeVector I (a i) (b i))) n)
    (sweep_derivative (fun i => generator (edgeVector I (a i) (b i))) n) hε
  filter_upwards [hh] with t ht
  intro v
  have he := sweep_dirichlet I a b n v
  convert ht v using 1
  congr 1
  nlinarith [congrArg (fun z : ℝ => t*z) he]

end Heisenberg.MeshPair

end OAI
