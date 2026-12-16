/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StwX1.Defs
public import StwX1.Quotient
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# What a quasidiagonal trace cannot do

Let `φ n : A → M_{k n}(ℂ)` be the maps of a quasidiagonal trace `τ` and let `U` be a homomorphism
from a group into the unitaries of `A`. Conjugation `y ↦ φ (U g) y φ (U g)*` acts on `M_{k n}(ℂ)`
with the normalized Hilbert–Schmidt inner product, asymptotically multiplicatively in operator norm,
so the rank lemma `tendsto_fixed` applies. The outcome is `trace_eq_one`: if `x` commutes with the
`h i` and `t g t⁻¹` lies in the group they generate, then `τ (U (x⁻¹ g x g⁻¹)) = 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace StwX1

open Filter Topology MulOpposite
open scoped commutatorElement
open scoped ComplexOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace

section CompletelyPositive

variable {Y : FiniteCarrier}

theorem form_single (M : Matrix Y Y ℂ) (x y : Y) (s t : ℂ) :
    ∑ i : Y, ∑ j : Y, star ((Pi.single x s : Y → ℂ) i) * M i j * (Pi.single y t : Y → ℂ) j =
      star s * M x y * t := by
  have h1 : ∀ i : Y, i ≠ x →
      ∑ j : Y, star ((Pi.single x s : Y → ℂ) i) * M i j * (Pi.single y t : Y → ℂ) j = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.single_eq_of_ne hi, star_zero, zero_mul, zero_mul]
  have h2 : ∀ j : Y, j ≠ y →
      star ((Pi.single x s : Y → ℂ) x) * M x j * (Pi.single y t : Y → ℂ) j = 0 := by
    intro j hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  rw [Finset.sum_eq_single x (fun i _ hi => h1 i hi)
      (fun hc => absurd (Finset.mem_univ x) hc),
    Finset.sum_eq_single y (fun j _ hj => h2 j hj)
      (fun hc => absurd (Finset.mem_univ y) hc), Pi.single_eq_same, Pi.single_eq_same]

/-- Completely positive maps are star-preserving. -/
theorem cp_map_star {A : Type*} [CStarAlgebra A] {φ : A →ₗ[ℂ] Matrix Y Y ℂ}
    (h : IsCompletelyPositive Y φ) (a : A) : φ (star a) = star (φ a) := by
  ext y x
  rw [Matrix.star_apply]
  have key : ∀ s : ℂ, 0 ≤ (star s * φ 1 x x * s + star s * φ a x y * 1) +
      (star 1 * φ (star a) y x * s + star 1 * φ (star a * a) y y * 1) := by
    intro s
    have h1 := h 2 ![1, a] ![Pi.single x s, Pi.single y 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, form_single,
      star_one, one_mul, mul_one] at h1
    simpa only [star_one, one_mul, mul_one] using h1
  have k1 := (Complex.nonneg_iff.mp (key 1)).2
  have k2 := (Complex.nonneg_iff.mp (key (-1))).2
  have k3 := (Complex.nonneg_iff.mp (key Complex.I)).2
  simp only [Complex.star_def, map_one, map_neg, Complex.conj_I, Complex.add_im, Complex.mul_im,
    Complex.mul_re, Complex.neg_im, Complex.neg_re, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im] at k1 k2 k3
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re]
    linarith
  · rw [Complex.star_def, Complex.conj_im]
    linarith

end CompletelyPositive

section Kron

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The matrix of `y ↦ a y b` in the matrix units. -/
def kron (a b : Matrix Y Y ℂ) : Matrix (Y × Y) (Y × Y) ℂ :=
  Matrix.kroneckerMap (· * ·) a b.transpose

theorem kron_mul (a b c d : Matrix Y Y ℂ) : kron a b * kron c d = kron (a * c) (d * b) := by
  rw [kron, kron, kron, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

theorem kron_one : kron (1 : Matrix Y Y ℂ) 1 = 1 := by
  rw [kron, Matrix.transpose_one, Matrix.one_kronecker_one]

theorem kron_smul_left (r : ℂ) :
    kron (r • (1 : Matrix Y Y ℂ)) 1 = r • kron (1 : Matrix Y Y ℂ) 1 := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  show (r • (1 : Matrix Y Y ℂ)) i j * (1 : Matrix Y Y ℂ) j' i' =
    r * ((1 : Matrix Y Y ℂ) i j * (1 : Matrix Y Y ℂ) j' i')
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem kron_smul_right (r : ℂ) :
    kron 1 (r • (1 : Matrix Y Y ℂ)) = r • kron (1 : Matrix Y Y ℂ) 1 := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  show (1 : Matrix Y Y ℂ) i j * (r • (1 : Matrix Y Y ℂ)) j' i' =
    r * ((1 : Matrix Y Y ℂ) i j * (1 : Matrix Y Y ℂ) j' i')
  rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]

theorem kron_star (a b : Matrix Y Y ℂ) : star (kron a b) = kron (star a) (star b) := by
  rw [kron, kron, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  rfl

theorem kron_sub_kron (a b : Matrix Y Y ℂ) :
    kron a (star a) - kron b (star b) = kron (a - b) (star a) + kron b (star (a - b)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kron, star_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]
  ring

theorem norm_kron_left (a : Matrix Y Y ℂ) : ‖kron a 1‖ ≤ ‖a‖ := by
  let φ : Matrix Y Y ℂ →⋆ₐ[ℂ] Matrix (Y × Y) (Y × Y) ℂ :=
    { toFun := fun a => kron a 1
      map_one' := kron_one
      map_mul' := fun a b => by
        show kron (a * b) 1 = kron a 1 * kron b 1
        rw [kron_mul, one_mul]
      map_zero' := by
        ext i j
        simp [kron]
      map_add' := fun a b => by
        ext i j
        simp [kron, add_mul]
      commutes' := fun r => by
        show kron (algebraMap ℂ (Matrix Y Y ℂ) r) 1 = algebraMap ℂ _ r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← kron_one]
        exact kron_smul_left r
      map_star' := fun a => by
        show kron (star a) 1 = star (kron a 1)
        rw [kron_star, star_one] }
  exact NonUnitalStarAlgHom.norm_apply_le φ a

theorem norm_kron_right (b : Matrix Y Y ℂ) : ‖kron 1 b‖ ≤ ‖b‖ := by
  let φ : Matrix Y Y ℂ →⋆ₐ[ℂ] (Matrix (Y × Y) (Y × Y) ℂ)ᵐᵒᵖ :=
    { toFun := fun b => op (kron 1 b)
      map_one' := by
        show op (kron (1 : Matrix Y Y ℂ) 1) = 1
        rw [kron_one, op_one]
      map_mul' := fun a b => by
        show op (kron 1 (a * b)) = op (kron 1 a) * op (kron 1 b)
        rw [← op_mul, kron_mul, one_mul]
      map_zero' := by
        rw [← op_zero]
        congr 1
        ext i j
        simp [kron]
      map_add' := fun a b => by
        rw [← op_add]
        congr 1
        ext i j
        simp [kron, mul_add]
      commutes' := fun r => by
        show op (kron 1 (algebraMap ℂ (Matrix Y Y ℂ) r)) = algebraMap ℂ _ r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← op_one, ← op_smul,
          ← kron_one]
        exact congrArg op (kron_smul_right r)
      map_star' := fun b => by
        show op (kron 1 (star b)) = star (op (kron 1 b))
        rw [← op_star, kron_star, star_one] }
  calc ‖kron 1 b‖ = ‖φ b‖ := (MulOpposite.norm_op _).symm
    _ ≤ ‖b‖ := NonUnitalStarAlgHom.norm_apply_le φ b

theorem norm_kron_le (a b : Matrix Y Y ℂ) : ‖kron a b‖ ≤ ‖a‖ * ‖b‖ := by
  calc ‖kron a b‖ = ‖kron a 1 * kron 1 b‖ := by rw [kron_mul, mul_one, mul_one]
    _ ≤ ‖kron a 1‖ * ‖kron 1 b‖ := norm_mul_le _ _
    _ ≤ ‖a‖ * ‖b‖ :=
        mul_le_mul (norm_kron_left a) (norm_kron_right b) (norm_nonneg _) (norm_nonneg _)

theorem norm_kron_sub_le (a b : Matrix Y Y ℂ) :
    ‖kron a (star a) - kron b (star b)‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  rw [kron_sub_kron]
  calc ‖kron (a - b) (star a) + kron b (star (a - b))‖
      ≤ ‖kron (a - b) (star a)‖ + ‖kron b (star (a - b))‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ * ‖star a‖ + ‖b‖ * ‖star (a - b)‖ :=
        add_le_add (norm_kron_le _ _) (norm_kron_le _ _)
    _ = ‖a - b‖ * (‖a‖ + ‖b‖) := by
        rw [norm_star a, norm_star (a - b)]
        ring

theorem norm_one_matrix_le : ‖(1 : Matrix Y Y ℂ)‖ ≤ 1 := by
  have h : ‖(1 : Matrix Y Y ℂ)‖ = ‖(1 : Matrix Y Y ℂ)‖ * ‖(1 : Matrix Y Y ℂ)‖ := by
    have h0 := CStarRing.norm_star_mul_self (x := (1 : Matrix Y Y ℂ))
    rw [star_one, one_mul] at h0
    exact h0
  nlinarith [norm_nonneg (1 : Matrix Y Y ℂ)]

end Kron

section Vec

variable (Y : FiniteCarrier)

/-- A matrix as a vector, scaled so that the inner product is the normalized trace. -/
noncomputable def nvec : Matrix Y Y ℂ →ₗ[ℂ] EuclideanSpace ℂ (Y × Y) where
  toFun M := WithLp.toLp 2 fun i => (((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) * M i.1 i.2
  map_add' M N := by
    ext i
    simp [mul_add]
  map_smul' c M := by
    ext i
    simp [mul_left_comm]

variable {Y}

theorem inner_nvec (X Z : Matrix Y Y ℂ) :
    ⟪nvec Y X, nvec Y Z⟫_ℂ = normalizedTrace Y (star X * Z) := by
  have hc : (((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) * (((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) =
      (Fintype.card Y : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have e1 : ⟪nvec Y X, nvec Y Z⟫_ℂ =
      ∑ i : Y, ∑ j : Y, (Fintype.card Y : ℂ)⁻¹ * (star (X i j) * Z i j) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.inner_apply]
    show (((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) * Z i j *
      (starRingEnd ℂ) ((((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) * X i j) = _
    rw [map_mul, Complex.conj_ofReal, ← hc, Complex.star_def]
    ring
  rw [e1, Finset.sum_comm, normalizedTrace, Matrix.trace, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.star_apply]

theorem kron_nvec (a b M : Matrix Y Y ℂ) :
    Matrix.toEuclideanCLM (n := Y × Y) (𝕜 := ℂ) (kron a b) (nvec Y M) = nvec Y (a * M * b) := by
  show WithLp.toLp 2 (Matrix.mulVec (kron a b)
      fun i => (((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) * M i.1 i.2) =
    WithLp.toLp 2 fun i => (((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) * (a * M * b) i.1 i.2
  congr 1
  funext ⟨i, j⟩
  show ∑ k : Y × Y, a i k.1 * b k.2 j * ((((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) * M k.1 k.2) =
    (((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) * (a * M * b) i j
  rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem norm_nvec_le (M : Matrix Y Y ℂ) : ‖nvec Y M‖ ≤ ‖M‖ := by
  have h1 : ‖nvec Y (1 : Matrix Y Y ℂ)‖ ≤ 1 := by
    have h2 : ‖nvec Y (1 : Matrix Y Y ℂ)‖ ^ 2 ≤ 1 := by
      rw [← re_inner_self, inner_nvec, star_one, one_mul, normalizedTrace, Matrix.trace_one]
      have h3 : ((Fintype.card Y : ℂ) / (Fintype.card Y : ℂ)) =
          (((Fintype.card Y : ℝ) / (Fintype.card Y : ℝ) : ℝ) : ℂ) := by push_cast <;> rfl
      rw [h3, Complex.ofReal_re]
      exact div_self_le_one _
    nlinarith [norm_nonneg (nvec Y (1 : Matrix Y Y ℂ))]
  calc ‖nvec Y M‖ = ‖Matrix.toEuclideanCLM (n := Y × Y) (𝕜 := ℂ) (kron M 1) (nvec Y 1)‖ := by
        rw [kron_nvec, mul_one, mul_one]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Y × Y) (𝕜 := ℂ) (kron M 1)‖ * ‖nvec Y 1‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖M‖ * 1 := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        exact mul_le_mul (norm_kron_left M) h1 (norm_nonneg _) (norm_nonneg _)
    _ = ‖M‖ := mul_one _

theorem norm_normalizedTrace_le (T : Matrix Y Y ℂ) : ‖normalizedTrace Y T‖ ≤ ‖T‖ := by
  have h1 : ‖Matrix.trace T‖ ≤ Fintype.card Y * ‖T‖ := by
    calc ‖Matrix.trace T‖ ≤ ∑ i : Y, ‖T i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Y, ‖T‖ :=
          Finset.sum_le_sum fun i _ => Matrix.norm_apply_le_l2_opNorm T i i
      _ = Fintype.card Y * ‖T‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [normalizedTrace, norm_div, Complex.norm_natCast]
  exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (norm_nonneg _) (by rwa [mul_comm])

theorem normalizedTrace_sub (S T : Matrix Y Y ℂ) :
    normalizedTrace Y (S - T) = normalizedTrace Y S - normalizedTrace Y T := by
  rw [normalizedTrace, normalizedTrace, normalizedTrace, Matrix.trace_sub, sub_div]

end Vec

section Main

variable {A : Type*} [CStarAlgebra A] {τ : TracialState A} (M : QuasidiagonalTraceModel τ)
  {G : Type*} [Group G] (U : G →* A)

theorem model_mul (g h : G) : Tendsto (fun n =>
    ‖M.map n (U (g * h)) - M.map n (U g) * M.map n (U h)‖) atTop (𝓝 0) := by
  simpa only [map_mul] using M.tendsto_mul (U g) (U h)

variable (hU : ∀ g, star (U g) = U g⁻¹)

include hU in
theorem model_star (n : ℕ) (g : G) : M.map n (U g⁻¹) = star (M.map n (U g)) := by
  rw [← hU, cp_map_star (M.completelyPositive n)]

include hU in
theorem model_bdd (g : G) : ∀ᶠ n in atTop, ‖M.map n (U g)‖ ≤ 2 := by
  have h1 := model_mul M U g⁻¹ g
  have h2 : ∀ᶠ n in atTop,
      ‖M.map n (U (g⁻¹ * g)) - M.map n (U g⁻¹) * M.map n (U g)‖ < 1 :=
    h1.eventually (gt_mem_nhds one_pos)
  filter_upwards [h2] with n h3
  rw [inv_mul_cancel, map_one, M.map_one, model_star M U hU] at h3
  have h4 : ‖M.map n (U g)‖ * ‖M.map n (U g)‖ ≤ 2 := by
    calc ‖M.map n (U g)‖ * ‖M.map n (U g)‖ = ‖star (M.map n (U g)) * M.map n (U g)‖ :=
          CStarRing.norm_star_mul_self.symm
      _ = ‖(1 : Matrix (M.space n) (M.space n) ℂ) -
            (1 - star (M.map n (U g)) * M.map n (U g))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖(1 : Matrix (M.space n) (M.space n) ℂ)‖ +
            ‖1 - star (M.map n (U g)) * M.map n (U g)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add norm_one_matrix_le h3.le
      _ = 2 := by norm_num
  nlinarith [norm_nonneg (M.map n (U g))]

/-- The Hilbert space of `k n × k n` matrices. -/
abbrev HS (n : ℕ) : Type := EuclideanSpace ℂ (M.space n × M.space n)

/-- Conjugation by `φ (U g)`, as a bounded sequence of operators. -/
noncomputable def conjSeq (g : G) : bdd (HS M) :=
  ⟨fun n => Matrix.toEuclideanCLM (n := M.space n × M.space n) (𝕜 := ℂ)
    (kron (M.map n (U g)) (star (M.map n (U g)))), 2 * 2, by
      filter_upwards [model_bdd M U hU g] with n h
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      refine (norm_kron_le _ _).trans ?_
      rw [norm_star (M.map n (U g))]
      exact mul_le_mul h h (norm_nonneg _) two_pos.le⟩

theorem conjSeq_apply (g : G) (n : ℕ) : (conjSeq M U hU g).1 n =
    Matrix.toEuclideanCLM (n := M.space n × M.space n) (𝕜 := ℂ)
      (kron (M.map n (U g)) (star (M.map n (U g)))) := rfl

/-- The homomorphism `g ↦` (conjugation by `φ (U g)`) into the quotient ring. -/
noncomputable def conjHom : G →* Quo (HS M) where
  toFun g := cls (HS M) (conjSeq M U hU g)
  map_one' := by
    have h : conjSeq M U hU 1 = 1 := by
      refine Subtype.ext (funext fun n => ?_)
      rw [conjSeq_apply, map_one, M.map_one, star_one, kron_one, map_one]
      try rfl
    rw [h]
    exact cls_one
  map_mul' g h := by
    rw [← cls_mul, cls_eq_iff]
    have h1 : Tendsto (fun n => ‖M.map n (U (g * h)) - M.map n (U g) * M.map n (U h)‖ * 6)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using (model_mul M U g h).mul_const 6
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h1
    filter_upwards [model_bdd M U hU g, model_bdd M U hU h, model_bdd M U hU (g * h)]
      with n hg hh hgh
    have e1 : (conjSeq M U hU (g * h)).1 n - (conjSeq M U hU g * conjSeq M U hU h).1 n =
        Matrix.toEuclideanCLM (n := M.space n × M.space n) (𝕜 := ℂ)
          (kron (M.map n (U (g * h))) (star (M.map n (U (g * h)))) -
            kron (M.map n (U g) * M.map n (U h)) (star (M.map n (U g) * M.map n (U h)))) := by
      have e2 : (conjSeq M U hU g * conjSeq M U hU h).1 n =
          (conjSeq M U hU g).1 n * (conjSeq M U hU h).1 n := rfl
      rw [e2, conjSeq_apply, conjSeq_apply, conjSeq_apply, ← map_mul, kron_mul, ← star_mul,
        ← map_sub]
    rw [e1, Matrix.l2_opNorm_toEuclideanCLM]
    refine (norm_kron_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h2 : ‖M.map n (U g) * M.map n (U h)‖ ≤ 2 * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul hg hh (norm_nonneg _) two_pos.le)
    linarith

theorem conjSeq_star (g : G) :
    cls (HS M) (star (conjSeq M U hU g)) = conjHom M U hU g⁻¹ := by
  have h : star (conjSeq M U hU g) = conjSeq M U hU g⁻¹ := by
    refine Subtype.ext (funext fun n => ?_)
    have e1 : (star (conjSeq M U hU g)).1 n = star ((conjSeq M U hU g).1 n) := rfl
    rw [e1, conjSeq_apply, conjSeq_apply, model_star M U hU, ← map_star, kron_star]
  rw [h]
  rfl

theorem conjSeq_nvec (g : G) (n : ℕ) (X : Matrix (M.space n) (M.space n) ℂ) :
    (conjSeq M U hU g).1 n (nvec (M.space n) X) =
      nvec (M.space n) (M.map n (U g) * X * star (M.map n (U g))) := by
  rw [conjSeq_apply, kron_nvec]

include hU in
/-- `φ (U g) φ (U x) φ (U g)*` is close to `φ (U (g x g⁻¹))` in operator norm. -/
theorem model_conj (g x : G) : Tendsto (fun n =>
    ‖M.map n (U g) * M.map n (U x) * star (M.map n (U g)) - M.map n (U (g * x * g⁻¹))‖)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n =>
      ‖M.map n (U (g * x)) - M.map n (U g) * M.map n (U x)‖ * 2 +
        ‖M.map n (U (g * x * g⁻¹)) - M.map n (U (g * x)) * M.map n (U g⁻¹)‖) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      ((model_mul M U g x).mul_const 2).add (model_mul M U (g * x) g⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h1
  filter_upwards [model_bdd M U hU g] with n hg
  have e1 : M.map n (U g) * M.map n (U x) * star (M.map n (U g)) - M.map n (U (g * x * g⁻¹)) =
      -((M.map n (U (g * x)) - M.map n (U g) * M.map n (U x)) * star (M.map n (U g))) -
        (M.map n (U (g * x * g⁻¹)) - M.map n (U (g * x)) * M.map n (U g⁻¹)) := by
    rw [model_star M U hU]
    noncomm_ring
  rw [e1]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_neg]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rwa [norm_star (M.map n (U g))]

include M hU in
/-- **The obstruction.** If `τ` is quasidiagonal, `x` commutes with the `h i`, and `t` conjugates
the `h i` and `g` into the group generated by the `h i`, then `τ` takes the value `1` at the
commutator of `x` and `g`. -/
theorem trace_eq_one {p m : ℕ} (hp : p.Prime) (hm : ((m : ℝ) - 1) ^ 2 < p) (h : Fin m → G)
    (h1 : ∀ i, h i ^ p = 1) (h2 : ∀ i j, Commute ⁅h i, h j⁆ (h i))
    (h3 : ∀ i j, Commute ⁅h i, h j⁆ (h j)) (t g x : G)
    (ht : ∀ i, t * h i * t⁻¹ ∈ Subgroup.closure (Set.range h))
    (hg : t * g * t⁻¹ ∈ Subgroup.closure (Set.range h)) (hx : ∀ i, Commute (h i) x) :
    τ.toLinearMap (U (x⁻¹ * (g * x * g⁻¹))) = 1 := by
  have key := tendsto_fixed (conjSeq M U hU) (conjHom M U hU) (fun _ => rfl)
    (conjSeq_star M U hU) hp hm h h1 h2 h3 t g ht hg
    (fun n => nvec (M.space n) (M.map n (U x))) (C := 2)
    (by
      filter_upwards [model_bdd M U hU x] with n hn
      exact (norm_nvec_le _).trans hn)
    (by
      intro i
      have e1 : h i * x * (h i)⁻¹ = x := by rw [(hx i).eq, mul_assoc, mul_inv_cancel, mul_one]
      have e2 := model_conj M U hU (h i) x
      rw [e1] at e2
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) e2
      rw [conjSeq_nvec, ← map_sub]
      exact norm_nvec_le _)
  -- the normalized trace of `φ(x)* (φ(g) φ(x) φ(g)* - φ(x))` tends to `0`
  have lim1 : Tendsto (fun n => normalizedTrace (M.space n) (star (M.map n (U x)) *
      (M.map n (U g) * M.map n (U x) * star (M.map n (U g)) - M.map n (U x)))) atTop (𝓝 0) := by
    have e1 : Tendsto (fun n => 2 * ‖(conjSeq M U hU g).1 n (nvec (M.space n) (M.map n (U x))) -
        nvec (M.space n) (M.map n (U x))‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using key.const_mul 2
    refine squeeze_zero_norm' ?_ e1
    filter_upwards [model_bdd M U hU x] with n hn
    rw [← inner_nvec, map_sub, ← conjSeq_nvec M U hU]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_nvec_le _).trans hn) (norm_nonneg _))
  -- it is close to `tr φ(x⁻¹ g x g⁻¹) - tr φ(1)`
  have lim2 : Tendsto (fun n => normalizedTrace (M.space n) (star (M.map n (U x)) *
      (M.map n (U g) * M.map n (U x) * star (M.map n (U g)) - M.map n (U x))) -
        (normalizedTrace (M.space n) (M.map n (U (x⁻¹ * (g * x * g⁻¹)))) -
          normalizedTrace (M.space n) (M.map n (U (x⁻¹ * x))))) atTop (𝓝 0) := by
    have e1 : Tendsto (fun n =>
        2 * ‖M.map n (U g) * M.map n (U x) * star (M.map n (U g)) -
          M.map n (U (g * x * g⁻¹))‖ +
        ‖M.map n (U (x⁻¹ * (g * x * g⁻¹))) - M.map n (U x⁻¹) * M.map n (U (g * x * g⁻¹))‖ +
        ‖M.map n (U (x⁻¹ * x)) - M.map n (U x⁻¹) * M.map n (U x)‖) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (((model_conj M U hU g x).const_mul 2).add (model_mul M U x⁻¹ (g * x * g⁻¹))).add
          (model_mul M U x⁻¹ x)
    refine squeeze_zero_norm' ?_ e1
    filter_upwards [model_bdd M U hU x] with n hn
    rw [← normalizedTrace_sub, ← normalizedTrace_sub]
    refine (norm_normalizedTrace_le _).trans ?_
    have e2 : star (M.map n (U x)) *
        (M.map n (U g) * M.map n (U x) * star (M.map n (U g)) - M.map n (U x)) -
        (M.map n (U (x⁻¹ * (g * x * g⁻¹))) - M.map n (U (x⁻¹ * x))) =
        star (M.map n (U x)) * (M.map n (U g) * M.map n (U x) * star (M.map n (U g)) -
          M.map n (U (g * x * g⁻¹))) -
        (M.map n (U (x⁻¹ * (g * x * g⁻¹))) - M.map n (U x⁻¹) * M.map n (U (g * x * g⁻¹))) +
        (M.map n (U (x⁻¹ * x)) - M.map n (U x⁻¹) * M.map n (U x)) := by
      rw [model_star M U hU n x]
      noncomm_ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ?_ le_rfl)) le_rfl)
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rwa [norm_star (M.map n (U x))]
  have lim3 : ∀ a : A, Tendsto (fun n => normalizedTrace (M.space n) (M.map n a)) atTop
      (𝓝 (τ.toLinearMap a)) := by
    intro a
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact (M.tendsto_trace a).congr fun n => norm_sub_rev _ _
  have lim4 := (lim1.sub lim2).congr fun n => sub_sub_cancel _ _
  have lim5 := (lim3 (U (x⁻¹ * (g * x * g⁻¹)))).sub (lim3 (U (x⁻¹ * x)))
  have e3 := tendsto_nhds_unique lim5 lim4
  rw [sub_zero, inv_mul_cancel, map_one, τ.map_one, sub_eq_zero] at e3
  exact e3

end Main

end StwX1
