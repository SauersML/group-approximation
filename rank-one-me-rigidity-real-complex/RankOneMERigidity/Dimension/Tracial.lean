/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ported from github.com/constantterm/gln (Apache-2.0), commit 9924a353b78b2920c20fdf585ae0e302d6206451,
file GaussianModel/Foundations/Existence/VonNeumannAlgebra/Basic.lean. Changes: module system, namespace, Lean 4.37.
-/
module

public import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section
namespace RankOneMERigidity.Lib.Dim

open Filter Topology ComplexConjugate UniformSpace
open scoped ComplexOrder InnerProductSpace

class TracialVonNeumannAlgebra (N : Type) extends CStarAlgebra N, PartialOrder N, StarOrderedRing N where
  τ : N →ₗ[ℂ] ℂ
  τ_comm (x y : N) : τ (x * y) = τ (y * x)
  τ_pos {x : N} : x ≠ 0 → 0 < τ (star x * x)
  ball_complete (x : ℕ → N) : (∀ n, ‖x n‖ ≤ 1) → Tendsto (fun p : ℕ × ℕ => τ (star (x p.1 - x p.2) * (x p.1 - x p.2))) atTop (𝓝 0) →
    ∃ y, Tendsto (fun n => τ (star (x n - y) * (x n - y))) atTop (𝓝 0)

export TracialVonNeumannAlgebra (τ τ_comm τ_pos)


def tr {N : Type} [TracialVonNeumannAlgebra N] : N →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ τ.restrictScalars ℝ

def tracialL2Norm {N : Type} [TracialVonNeumannAlgebra N] (x : N) : ℝ := √(tr (star x * x))

scoped notation "‖" x "‖₂" => tracialL2Norm x

variable {N : Type} [TracialVonNeumannAlgebra N] {x y z : N} {α : Type*} {l : Filter α} {c : ℝ}

theorem tr_def (x : N) : tr x = (τ x).re := rfl
theorem tr_comm (x y : N) : tr (x * y) = tr (y * x) := congrArg Complex.re (τ_comm x y)
theorem τ_cycle (x y z : N) : τ (x * y * z) = τ (z * x * y) := by rw [τ_comm, mul_assoc]
theorem tr_cycle (x y z : N) : tr (x * y * z) = tr (z * x * y) := congrArg Complex.re (τ_cycle x y z)

theorem τ_nonneg (h : 0 ≤ x) : 0 ≤ τ x := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h
  by_cases e : y = 0
  · simp [e]
  · exact (τ_pos e).le

theorem tr_nonneg (h : 0 ≤ x) : 0 ≤ tr x := (τ_nonneg h).1
@[gcongr] theorem tr_mono (h : x ≤ y) : tr x ≤ tr y := by simpa using tr_nonneg (sub_nonneg.2 h)

variable (N) in
def τPos : N →ₚ[ℂ] ℂ := .mk₀ τ fun _ => τ_nonneg

@[simp] theorem τ_star (x : N) : τ (star x) = conj (τ x) := map_star (τPos N) x
@[simp] theorem tr_star (x : N) : tr (star x) = tr x := by simp [tr_def]
theorem τ_eq_tr (h : IsSelfAdjoint x) : τ x = tr x := (Complex.conj_eq_iff_re.1 (by rw [← τ_star, h.star_eq])).symm
@[fun_prop] theorem continuous_τ : Continuous (τ : N → ℂ) := map_continuous (τPos N)
@[fun_prop] theorem continuous_tr : Continuous (tr : N → ℝ) := Complex.continuous_re.comp continuous_τ

theorem eq_zero_of_tr (h : 0 ≤ x) (e : tr x ≤ 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h
  by_cases k : y = 0
  · simp [k]
  · exact absurd (τ_pos k).1 e.not_gt

theorem eq_of_le_of_tr (h : x ≤ y) (e : tr y ≤ tr x) : x = y := (sub_eq_zero.1 (eq_zero_of_tr (sub_nonneg.2 h) (by simpa))).symm

theorem τ_mul_nonneg (h : 0 ≤ x) (k : 0 ≤ y) : 0 ≤ τ (x * y) := by
  obtain ⟨z, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h
  rw [← τ_cycle]; exact τ_nonneg (star_right_conjugate_nonneg k z)

theorem tr_mul_nonneg (h : 0 ≤ x) (k : 0 ≤ y) : 0 ≤ tr (x * y) := (τ_mul_nonneg h k).1
theorem tr_mul_mono (h : 0 ≤ x) (k : y ≤ z) : tr (x * y) ≤ tr (x * z) := by simpa [mul_sub] using tr_mul_nonneg h (sub_nonneg.2 k)

def Pre (N : Type) := N

instance : AddCommGroup (Pre N) := inferInstanceAs (AddCommGroup N)
instance : Module ℂ (Pre N) := inferInstanceAs (Module ℂ N)

def Pre.out : Pre N ≃ₗ[ℂ] N := .refl ℂ N

abbrev Pre.core : InnerProductSpace.Core ℂ (Pre N) where
  inner x y := τ (star (out x) * out y)
  conj_inner_symm x y := by simp [← τ_star]
  re_inner_nonneg x := tr_nonneg (star_mul_self_nonneg (out x))
  add_left := by simp [add_mul]
  smul_left := by simp
  definite x h := out.map_eq_zero_iff.1 (not_not.1 fun k => (τ_pos k).ne' h)

instance : NormedAddCommGroup (Pre N) := Pre.core.toNormedAddCommGroup
instance : InnerProductSpace ℂ (Pre N) := .ofCore Pre.core.toCore

def L2 (N : Type) [TracialVonNeumannAlgebra N] := Completion (Pre N)

instance : NormedAddCommGroup (L2 N) := inferInstanceAs (NormedAddCommGroup (Completion _))
instance : InnerProductSpace ℂ (L2 N) := inferInstanceAs (InnerProductSpace ℂ (Completion _))
instance : CompleteSpace (L2 N) := inferInstanceAs (CompleteSpace (Completion _))

theorem nrm_sq (x : N) : ‖x‖₂ ^ 2 = tr (star x * x) := Real.sq_sqrt (tr_nonneg (star_mul_self_nonneg x))
@[simp] theorem nrm_nonneg (x : N) : 0 ≤ ‖x‖₂ := Real.sqrt_nonneg _
@[simp] theorem nrm_star (x : N) : ‖star x‖₂ = ‖x‖₂ := by simp only [tracialL2Norm, star_star, tr_comm x]
theorem τ_star_mul_self (x : N) : τ (star x * x) = (‖x‖₂ ^ 2 : ℝ) := by rw [nrm_sq, τ_eq_tr (.star_mul_self x)]

theorem nrm_mul_le (x y : N) : ‖x * y‖₂ ≤ ‖x‖ * ‖y‖₂ := by
  refine (sq_le_sq₀ (by simp) (mul_nonneg (by simp) (by simp))).1 ?_
  have := tr_mono (CStarAlgebra.star_left_conjugate_le_norm_smul (a := y) (b := star x * x))
  rw [mul_pow, nrm_sq, nrm_sq]
  simpa [mul_assoc, CStarRing.norm_star_mul_self, sq] using this

theorem nrm_mul_le' (x y : N) : ‖x * y‖₂ ≤ ‖x‖₂ * ‖y‖ := by simpa [← star_mul, mul_comm] using nrm_mul_le (star y) (star x)
theorem nrm_le (x : N) : ‖x‖₂ ≤ ‖(1 : N)‖₂ * ‖x‖ := by simpa using nrm_mul_le' 1 x

variable (N) in
theorem exists_denseRange_inner_eq_trace : ∃ f : N →L[ℂ] L2 N, DenseRange f ∧ ∀ x y, ⟪f x, f y⟫_ℂ = τ (star x * y) := by
  let i : Pre N →L[ℂ] Completion (Pre N) := Completion.toComplL
  let j : N →L[ℂ] Pre N := (Pre.out (N := N)).symm.toLinearMap.mkContinuous ‖(1 : N)‖₂ fun x => nrm_le x
  have d : DenseRange (i.comp j) := Completion.denseRange_coe.comp (Pre.out (N := N)).symm.surjective.denseRange (Completion.continuous_coe _)
  have e x y : ⟪i.comp j x, i.comp j y⟫_ℂ = τ (star x * y) := Completion.inner_coe (j x) (j y)
  exact ⟨i.comp j, d, e⟩

def toL2 : N →L[ℂ] L2 N := (exists_denseRange_inner_eq_trace N).choose

theorem denseRange_toL2 : DenseRange (toL2 : N → L2 N) := (exists_denseRange_inner_eq_trace N).choose_spec.1
theorem inner_toL2 (x y : N) : ⟪toL2 x, toL2 y⟫_ℂ = τ (star x * y) := (exists_denseRange_inner_eq_trace N).choose_spec.2 x y
theorem norm_toL2 (x : N) : ‖toL2 x‖ = ‖x‖₂ := by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_toL2]; rfl
theorem dist_toL2 (x y : N) : dist (toL2 x) (toL2 y) = ‖x - y‖₂ := by rw [dist_eq_norm, ← map_sub, norm_toL2]

@[simp] theorem nrm_zero : ‖(0 : N)‖₂ = 0 := by simp [tracialL2Norm]
@[simp] theorem nrm_eq_zero : ‖x‖₂ = 0 ↔ x = 0 := ⟨fun h => not_not.1 fun k => by simpa [τ_star_mul_self, h] using τ_pos k, by simp +contextual⟩
@[simp] theorem nrm_neg (x : N) : ‖-x‖₂ = ‖x‖₂ := by simp [tracialL2Norm]
@[simp] theorem nrm_smul (a : ℂ) (x : N) : ‖a • x‖₂ = ‖a‖ * ‖x‖₂ := by simp [← norm_toL2, norm_smul]
@[simp] theorem nrm_real_smul (a : ℝ) (x : N) : ‖a • x‖₂ = |a| * ‖x‖₂ := by simpa using nrm_smul a x
theorem nrm_sub_rev (x y : N) : ‖x - y‖₂ = ‖y - x‖₂ := by rw [← nrm_neg, neg_sub]
theorem nrm_add_le (x y : N) : ‖x + y‖₂ ≤ ‖x‖₂ + ‖y‖₂ := by simp [← norm_toL2, norm_add_le]
theorem nrm_sub_le (x y : N) : ‖x - y‖₂ ≤ ‖x‖₂ + ‖y‖₂ := by simp [← norm_toL2, norm_sub_le]
theorem nrm_triangle (x y z : N) : ‖x - z‖₂ ≤ ‖x - y‖₂ + ‖y - z‖₂ := by simpa using nrm_add_le (x - y) (y - z)
theorem nrm_sum_le (s : Finset α) (x : α → N) : ‖∑ a ∈ s, x a‖₂ ≤ ∑ a ∈ s, ‖x a‖₂ := by simp [← norm_toL2, norm_sum_le]
@[fun_prop] theorem continuous_nrm : Continuous (tracialL2Norm : N → ℝ) := by unfold tracialL2Norm; fun_prop

theorem toL2_injective : Function.Injective (toL2 : N → L2 N) := fun x y h => by simpa [dist_toL2, sub_eq_zero] using dist_eq_zero.2 h

theorem norm_τ_mul_le (x y : N) : ‖τ (x * y)‖ ≤ ‖x‖₂ * ‖y‖₂ := by
  simpa [inner_toL2, norm_toL2] using norm_inner_le_norm (𝕜 := ℂ) (toL2 (star x)) (toL2 y)

theorem abs_tr_mul_le (x y : N) : |tr (x * y)| ≤ ‖x‖₂ * ‖y‖₂ := (Complex.abs_re_le_norm _).trans (norm_τ_mul_le x y)

theorem ext_τ (h : ∀ z, τ (z * x) = τ (z * y)) : x = y :=
  sub_eq_zero.1 (not_not.1 fun k => (τ_pos k).ne' (by rw [mul_sub, map_sub, h, sub_self]))

theorem exists_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (f : N →ₗ[ℂ] E) (h : ∀ x, ‖f x‖ ≤ c * ‖x‖₂) :
    ∃ F : L2 N →L[ℂ] E, ∀ x, F (toL2 x) = f x :=
  ⟨f.extendOfNorm (toL2 (N := N)).toLinearMap, LinearMap.extendOfNorm_eq denseRange_toL2 ⟨c, by simpa [norm_toL2] using h⟩⟩

@[elab_as_elim] theorem L2.induction {p : L2 N → Prop} (v : L2 N) (closed : IsClosed {v | p v}) (h : ∀ x, p (toL2 x)) : p v :=
  denseRange_toL2.induction_on v closed h

@[ext high] theorem L2.hom_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : L2 N →L[ℂ] E} (h : ∀ x, F (toL2 x) = G (toL2 x)) : F = G :=
  ContinuousLinearMap.ext fun v => v.induction (isClosed_eq F.continuous G.continuous) h

theorem exists_extend₂ (f : N →ₗ[ℂ] N →ₗ[ℂ] N) (h : ∀ x y, ‖f x y‖₂ ≤ ‖x‖ * ‖y‖₂) :
    ∃ F : N →L[ℂ] L2 N →L[ℂ] L2 N, (∀ x y, F x (toL2 y) = toL2 (f x y)) ∧ ∀ x v, ‖F x v‖ ≤ ‖x‖ * ‖v‖ := by
  choose F e using fun x => exists_extend ((toL2 (N := N)).toLinearMap ∘ₗ f x) (c := ‖x‖) (by simp [norm_toL2, h])
  have b x (v : L2 N) : ‖F x v‖ ≤ ‖x‖ * ‖v‖ := v.induction (isClosed_le (by fun_prop) (by fun_prop)) (by simp [e, norm_toL2, h])
  exact ⟨LinearMap.mkContinuous ⟨⟨F, fun _ _ => by ext; simp [e]⟩, fun _ _ => by ext; simp [e]⟩ 1
    fun x => by simpa using (F x).opNorm_le_bound (by simp) (b x), e, b⟩

theorem nrm_flip_le (x y : N) : ‖(LinearMap.mul ℂ N).flip x y‖₂ ≤ ‖x‖ * ‖y‖₂ := (nrm_mul_le' y x).trans_eq (mul_comm ..)

def lmul : N →L[ℂ] L2 N →L[ℂ] L2 N := (exists_extend₂ (.mul ℂ N) nrm_mul_le).choose

def rmul : N →L[ℂ] L2 N →L[ℂ] L2 N := (exists_extend₂ _ nrm_flip_le).choose

@[simp] theorem lmul_toL2 (x y : N) : lmul x (toL2 y) = toL2 (x * y) := (exists_extend₂ (.mul ℂ N) nrm_mul_le).choose_spec.1 x y
@[simp] theorem rmul_toL2 (x y : N) : rmul x (toL2 y) = toL2 (y * x) := (exists_extend₂ _ nrm_flip_le).choose_spec.1 x y
theorem norm_lmul_le (x : N) (v) : ‖lmul x v‖ ≤ ‖x‖ * ‖v‖ := (exists_extend₂ (.mul ℂ N) nrm_mul_le).choose_spec.2 x v
theorem norm_rmul_le (x : N) (v) : ‖rmul x v‖ ≤ ‖x‖ * ‖v‖ := (exists_extend₂ _ nrm_flip_le).choose_spec.2 x v
@[simp] theorem lmul_one : lmul (1 : N) = 1 := by ext; simp
@[simp] theorem rmul_one : rmul (1 : N) = 1 := by ext; simp
theorem lmul_mul (x y : N) : lmul (x * y) = lmul x * lmul y := by ext; simp [mul_assoc]
theorem rmul_mul (x y : N) : rmul (x * y) = rmul y * rmul x := by ext; simp [mul_assoc]

theorem lmul_rmul (x y : N) (v : L2 N) : lmul x (rmul y v) = rmul y (lmul x v) :=
  v.induction (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [mul_assoc])

theorem inner_lmul (x : N) (v w : L2 N) : ⟪v, lmul x w⟫_ℂ = ⟪lmul (star x) v, w⟫_ℂ :=
  denseRange_toL2.induction_on₂ (p := fun v w => ⟪v, lmul x w⟫_ℂ = ⟪lmul (star x) v, w⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop))
    (by simp [inner_toL2, mul_assoc]) v w

theorem inner_rmul (x : N) (v w : L2 N) : ⟪v, rmul x w⟫_ℂ = ⟪rmul (star x) v, w⟫_ℂ :=
  denseRange_toL2.induction_on₂ (p := fun v w => ⟪v, rmul x w⟫_ℂ = ⟪rmul (star x) v, w⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b => by simp [inner_toL2, ← mul_assoc, τ_cycle _ b x]) v w

def Conv (l : Filter α) (a : α → N) (x : N) : Prop := Tendsto (fun i => toL2 (a i)) l (𝓝 (toL2 x))

variable {a b : α → N}

theorem conv_iff : Conv l a x ↔ Tendsto (fun i => ‖a i - x‖₂) l (𝓝 0) := by simp [Conv, tendsto_iff_dist_tendsto_zero (a := toL2 x), dist_toL2]

theorem tendsto_τ_iff : Tendsto (fun i => τ (star (a i) * a i)) l (𝓝 0) ↔ Tendsto (fun i => ‖a i‖₂) l (𝓝 0) :=
  ⟨fun h => by simpa [tracialL2Norm, tr_def] using ((Complex.continuous_re.tendsto 0).comp h).sqrt, fun h => by simpa [τ_star_mul_self] using (h.pow 2).ofReal⟩

theorem exists_conv {a : ℕ → N} (h : ∀ n, ‖a n‖ ≤ c) (k : CauchySeq fun n => toL2 (a n)) : ∃ x, Conv atTop a x := by
  have p : 0 < c + 1 := by linarith [norm_nonneg (a 0), h 0]
  obtain ⟨y, e⟩ := TracialVonNeumannAlgebra.ball_complete (fun n => (c + 1)⁻¹ • a n)
    (fun n => by rw [norm_smul, norm_inv, Real.norm_of_nonneg p.le, inv_mul_le_one₀ p]; linarith [h n])
    (tendsto_τ_iff.2 (by simpa [← smul_sub, dist_toL2] using (cauchySeq_iff_tendsto_dist_atTop_0.1 k).const_mul |c + 1|⁻¹))
  exact ⟨(c + 1) • y, by simpa [Conv, p.ne'] using Tendsto.const_smul (conv_iff.2 (tendsto_τ_iff.1 e)) (c + 1)⟩

theorem nonneg_of_tr (s : IsSelfAdjoint x) (h : ∀ y, 0 ≤ y → 0 ≤ tr (y * x)) : 0 ≤ x := by
  have := h x⁻ (CFC.negPart_nonneg x)
  nth_rw 2 [← CFC.posPart_sub_negPart x] at this
  rw [← CFC.negPart_eq_zero_iff x, ← nrm_eq_zero, ← sq_nonpos_iff, nrm_sq, (CFC.negPart_nonneg x).star_eq]
  simpa [mul_sub] using this

namespace Conv

theorem const : Conv l (fun _ => x) x := tendsto_const_nhds
theorem of_tendsto (h : Tendsto a l (𝓝 x)) : Conv l a x := (toL2.continuous.tendsto x).comp h
theorem unique [l.NeBot] (h : Conv l a x) (k : Conv l a y) : x = y := toL2_injective (tendsto_nhds_unique h k)
theorem congr (h : Conv l a x) (e : ∀ᶠ i in l, a i = b i) : Conv l b x := Tendsto.congr' (e.mono fun _ => congrArg _) h
theorem add (h : Conv l a x) (k : Conv l b y) : Conv l (fun i => a i + b i) (x + y) := by simpa [Conv] using Tendsto.add h k
theorem sub (h : Conv l a x) (k : Conv l b y) : Conv l (fun i => a i - b i) (x - y) := by simpa [Conv] using Tendsto.sub h k
theorem smul (h : Conv l a x) (r : ℂ) : Conv l (fun i => r • a i) (r • x) := by simpa [Conv] using Tendsto.const_smul h r
protected theorem star (h : Conv l a x) : Conv l (fun i => star (a i)) (star x) := by simpa [conv_iff, ← star_sub] using h
theorem const_mul (h : Conv l a x) (y) : Conv l (fun i => y * a i) (y * x) := by
  simpa [Conv, Function.comp_def] using ((lmul y).continuous.tendsto _).comp h
theorem mul_const (h : Conv l a x) (y) : Conv l (fun i => a i * y) (x * y) := by
  simpa [Conv, Function.comp_def] using ((rmul y).continuous.tendsto _).comp h
protected theorem nrm (h : Conv l a x) : Tendsto (fun i => ‖a i‖₂) l (𝓝 ‖x‖₂) := by simpa [norm_toL2] using Tendsto.norm h

theorem τ_mul (h : Conv l a x) (k : Conv l b y) : Tendsto (fun i => τ (a i * b i)) l (𝓝 (τ (x * y))) := by
  simpa [inner_toL2] using Tendsto.inner (𝕜 := ℂ) h.star k

protected theorem τ (h : Conv l a x) : Tendsto (fun i => τ (a i)) l (𝓝 (τ x)) := by simpa using h.τ_mul (const (x := 1))
protected theorem tr (h : Conv l a x) : Tendsto (fun i => tr (a i)) l (𝓝 (tr x)) := (Complex.continuous_re.tendsto _).comp h.τ

theorem mul (h : Conv l a x) (k : Conv l b y) (B : ∀ᶠ i in l, ‖a i‖ ≤ c) : Conv l (fun i => a i * b i) (x * y) := by
  have : Conv l (fun i => a i * (b i - y)) 0 := conv_iff.2 <| squeeze_zero' (by simp)
    (B.mono fun i B => by grw [sub_zero, nrm_mul_le, B]; simp) (by simpa using (conv_iff.1 k).const_mul c)
  simpa [mul_sub] using this.add (h.mul_const y)

variable [l.NeBot]

theorem eq (h : Conv l a x) (k : Conv l b y) (e : ∀ᶠ i in l, a i = b i) : x = y := (h.congr e).unique k
theorem isSelfAdjoint (h : Conv l a x) (e : ∀ᶠ i in l, IsSelfAdjoint (a i)) : IsSelfAdjoint x := h.star.eq h e

theorem nonneg (h : Conv l a x) (e : ∀ᶠ i in l, 0 ≤ a i) : 0 ≤ x :=
  nonneg_of_tr (h.isSelfAdjoint (e.mono fun _ => .of_nonneg)) fun y p => ge_of_tendsto (h.const_mul y).tr (e.mono fun _ => tr_mul_nonneg p)

theorem le (h : Conv l a x) (k : Conv l b y) (e : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := sub_nonneg.1 ((k.sub h).nonneg (by simpa using e))

theorem norm_le (h : Conv l a x) (B : ∀ᶠ i in l, ‖a i‖ ≤ c) : ‖x‖ ≤ c := by
  have p : 0 ≤ c := B.exists.elim fun _ => (norm_nonneg _).trans
  have e (x : N) : ‖x‖ ≤ c ↔ star x * x ≤ algebraMap ℝ N (c * c) := by
    rw [← CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity), CStarRing.norm_star_mul_self, mul_self_le_mul_self_iff (by simp) p]
  exact (e x).2 ((h.star.mul h (c := c) (by simpa using B)).le const (B.mono fun _ => (e _).1))

theorem isProj (h : Conv l a x) (e : ∀ᶠ i in l, IsStarProjection (a i)) : IsStarProjection x :=
  ⟨(h.mul h (e.mono fun _ p => p.norm_le)).eq h (e.mono fun _ p => p.1), h.isSelfAdjoint (e.mono fun _ p => p.2)⟩

end Conv

theorem isClosed_ball (c : ℝ) : IsClosed (toL2 '' {x : N | ‖x‖ ≤ c}) := by
  refine IsSeqClosed.isClosed fun v w m t => ?_
  choose a h e using m
  simp only [← funext e] at t
  obtain ⟨x, k⟩ := exists_conv h t.cauchySeq
  exact ⟨x, k.norm_le (.of_forall h), tendsto_nhds_unique k t⟩

end RankOneMERigidity.Lib.Dim
