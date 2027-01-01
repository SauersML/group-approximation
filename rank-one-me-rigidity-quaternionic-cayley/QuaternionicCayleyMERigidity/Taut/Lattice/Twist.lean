/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Lattice.Godement
public import QuaternionicCayleyMERigidity.Taut.Lattice.Proper
public import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# A diagonal form over an order in `K × K`

Let `A` be an order in `K`: a discrete subring that spans `K`, is preserved by the involution, and
contains no real numbers except integers. The pairs `(a + √2 b, a - √2 b)` with `a, b` in `A` form an
order `twist A` in `K × K`. A real diagonal form with coefficients in it that is negative definite in
the second factor has no zero over `twist A`, so `godement` applies to it (`godement_twist`).
-/

@[expose] public section

open Topology
open scoped Matrix RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

section Diagonal

variable {K ι : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  [Fintype ι] [DecidableEq ι]

/-- A diagonal matrix with real entries. -/
noncomputable def realDiag (K : Type*) {ι : Type*} [NormedDivisionRing K] [InnerProductSpace ℝ K]
    [DecidableEq ι] (s : ι → ℝ) : Matrix ι ι K :=
  Matrix.diagonal fun i => s i • (1 : K)

theorem realDiag_mul (s t : ι → ℝ) :
    realDiag K s * realDiag K t = realDiag K fun i => s i * t i := by
  rw [realDiag, realDiag, realDiag, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [smul_mul_smul_comm, mul_one]

omit [StarRing K] [IsHypScalar K] [Fintype ι] in
theorem realDiag_one : realDiag K (fun _ : ι => (1 : ℝ)) = 1 := by
  rw [realDiag, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [one_smul]

omit [Fintype ι] in
theorem conjTranspose_realDiag (s : ι → ℝ) : (realDiag K s)ᴴ = realDiag K s := by
  rw [realDiag, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  rw [Pi.star_apply, star_smul, star_one, star_trivial]

theorem realDiag_mulVec (s : ι → ℝ) (x : ι → K) (i : ι) :
    (realDiag K s *ᵥ x) i = s i • x i := by
  rw [realDiag, Matrix.mulVec_diagonal, smul_mul_assoc, one_mul]

theorem hform_realDiag (s : ι → ℝ) (x y : ι → K) :
    hform (realDiag K s) x y = ∑ i, s i • (star (x i) * y i) := by
  change ∑ i, star (x i) * (realDiag K s *ᵥ y) i = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [realDiag_mulVec, mul_smul_comm]

theorem hform_realDiag_self (s : ι → ℝ) (x : ι → K) :
    hform (realDiag K s) x x = (∑ i, s i * ‖x i‖ ^ 2) • (1 : K) := by
  rw [hform_realDiag, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IsHypScalar.star_mul_self_eq, smul_smul]

/-- A matrix that preserves a negative definite form is bounded. -/
theorem norm_le_of_definite {s : ι → ℝ} {c : ℝ} (hs : ∀ i, s i ≤ -1) (hc : ∀ i, -s i ≤ c ^ 2)
    (hc0 : 0 ≤ c) {γ : Matrix ι ι K} (hγ : γᴴ * realDiag K s * γ = realDiag K s) (i j : ι) :
    ‖γ i j‖ ≤ c := by
  have h1 : hform (realDiag K s) (γ *ᵥ Pi.single j 1) (γ *ᵥ Pi.single j 1) = s j • (1 : K) := by
    rw [hform_mulVec_mulVec, hγ, star_single_dotProduct_mulVec, realDiag, Matrix.diagonal_apply_eq]
  rw [hform_realDiag_self] at h1
  have h2 := smul_one_injective (K := K) h1
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h2
  have h3 : ‖γ i j‖ ^ 2 ≤ ∑ i, -(s i * ‖γ i j‖ ^ 2) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => -(s i * ‖γ i j‖ ^ 2))
      (fun k _ => ?_) (Finset.mem_univ i))
    · nlinarith [hs i, sq_nonneg ‖γ i j‖]
    · nlinarith [hs k, sq_nonneg ‖γ k j‖]
  rw [Finset.sum_neg_distrib, h2] at h3
  exact le_of_sq_le hc0 (h3.trans (hc j))

end Diagonal

section Group

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- A diagonal with one value in the first place and another one in all others. -/
def headTail (a b : ℝ) : Fin (n + 1) → ℝ := Fin.cons a fun _ => b

@[simp] theorem headTail_zero (a b : ℝ) : (headTail a b : Fin (n + 1) → ℝ) 0 = a := rfl

@[simp] theorem headTail_succ (a b : ℝ) (i : Fin n) :
    (headTail a b : Fin (n + 1) → ℝ) i.succ = b := rfl

theorem headTail_mul (a b c d : ℝ) :
    (fun i => (headTail a b : Fin (n + 1) → ℝ) i * (headTail c d : Fin (n + 1) → ℝ) i) =
      headTail (a * c) (b * d) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem headTail_one : (headTail 1 1 : Fin (n + 1) → ℝ) = fun _ => 1 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem form_eq_hform (X Y : Fin (n + 1) → K) :
    form X Y = hform (realDiag K (headTail 1 (-1))) X Y := by
  rw [hform_realDiag, Fin.sum_univ_succ, form]
  simp only [headTail_zero, headTail_succ, one_smul, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem mem_hypGroup_iff (g : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) :
    g ∈ hypGroup K n ↔
      g.1ᴴ * realDiag K (headTail 1 (-1)) * g.1 = realDiag K (headTail 1 (-1)) := by
  constructor
  · intro hg
    ext i j
    have h := hg (Pi.single i 1) (Pi.single j 1)
    rw [form_eq_hform, form_eq_hform, hform_mulVec_mulVec, star_single_dotProduct_mulVec, hform,
      star_single_dotProduct_mulVec] at h
    exact h
  · intro hg X Y
    rw [form_eq_hform, form_eq_hform, hform_mulVec_mulVec, hg]
    rfl

end Group

section Order

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]

/-- An order in `K`: a discrete subring that spans `K` over the real numbers, is preserved by the
involution and contains no real numbers except integers. -/
structure IsScalarOrder (A : Subring K) : Prop where
  discrete : DiscreteTopology A
  span_eq_top : Submodule.span ℝ (A : Set K) = ⊤
  star_mem : ∀ a ∈ A, star a ∈ A
  real_mem : ∀ r : ℝ, r • (1 : K) ∈ A → ∃ m : ℤ, r = m

theorem sqrt_two_smul_mul (b d : K) : √2 • b * √2 • d = b * d + b * d := by
  rw [smul_mul_smul_comm, Real.mul_self_sqrt zero_le_two, two_smul]

/-- The order in `K × K` of the pairs `(a + √2 b, a - √2 b)`. -/
noncomputable def twist (A : Subring K) : Subring (K × K) where
  carrier := {p | ∃ a ∈ A, ∃ b ∈ A, p = (a + √2 • b, a - √2 • b)}
  one_mem' := ⟨1, A.one_mem, 0, A.zero_mem, Prod.ext (by simp) (by simp)⟩
  zero_mem' := ⟨0, A.zero_mem, 0, A.zero_mem, Prod.ext (by simp) (by simp)⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    refine ⟨a + c, A.add_mem ha hc, b + d, A.add_mem hb hd, Prod.ext ?_ ?_⟩
    · change a + √2 • b + (c + √2 • d) = a + c + √2 • (b + d)
      rw [smul_add]
      abel
    · change a - √2 • b + (c - √2 • d) = a + c - √2 • (b + d)
      rw [smul_add]
      abel
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨-a, A.neg_mem ha, -b, A.neg_mem hb, Prod.ext ?_ ?_⟩
    · change -(a + √2 • b) = -a + √2 • -b
      rw [smul_neg]
      abel
    · change -(a - √2 • b) = -a - √2 • -b
      rw [smul_neg]
      abel
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    refine ⟨a * c + (b * d + b * d), A.add_mem (A.mul_mem ha hc)
      (A.add_mem (A.mul_mem hb hd) (A.mul_mem hb hd)), a * d + b * c,
      A.add_mem (A.mul_mem ha hd) (A.mul_mem hb hc), Prod.ext ?_ ?_⟩
    · change (a + √2 • b) * (c + √2 • d) = a * c + (b * d + b * d) + √2 • (a * d + b * c)
      rw [add_mul, mul_add, mul_add, sqrt_two_smul_mul, smul_mul_assoc, mul_smul_comm, smul_add]
      abel
    · change (a - √2 • b) * (c - √2 • d) = a * c + (b * d + b * d) - √2 • (a * d + b * c)
      rw [sub_mul, mul_sub, mul_sub, sqrt_two_smul_mul, smul_mul_assoc, mul_smul_comm, smul_add]
      abel

theorem mem_twist {A : Subring K} {p : K × K} :
    p ∈ twist A ↔ ∃ a ∈ A, ∃ b ∈ A, p = (a + √2 • b, a - √2 • b) := Iff.rfl

theorem star_mem_twist {A : Subring K} (hA : IsScalarOrder A) {p : K × K} (hp : p ∈ twist A) :
    star p ∈ twist A := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  refine ⟨star a, hA.star_mem a ha, star b, hA.star_mem b hb, Prod.ext ?_ ?_⟩
  · change star (a + √2 • b) = star a + √2 • star b
    rw [star_add, star_smul, star_trivial (√2)]
  · change star (a - √2 • b) = star a - √2 • star b
    rw [star_sub, star_smul, star_trivial (√2)]

/-- `a = ± √2 b` is possible in an order only for `a = b = 0`. -/
theorem eq_zero_of_eq_sqrt_two_smul {A : Subring K} (hA : IsScalarOrder A) {a b : K} (ha : a ∈ A)
    (hb : b ∈ A) {r : ℝ} (hr : r = √2 ∨ r = -√2) (h : a = r • b) : b = 0 := by
  by_contra hb0
  obtain ⟨m, hm⟩ := hA.real_mem (‖b‖ ^ 2) (by
    rw [← IsHypScalar.star_mul_self_eq]
    exact A.mul_mem (hA.star_mem b hb) hb)
  obtain ⟨k, hk⟩ := hA.real_mem (r * ‖b‖ ^ 2) (by
    rw [← smul_smul, ← IsHypScalar.star_mul_self_eq, ← mul_smul_comm, ← h]
    exact A.mul_mem (hA.star_mem b hb) ha)
  have hm0 : (m : ℝ) ≠ 0 := by
    rw [← hm]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hb0)
  rw [hm] at hk
  have h2 : √2 = ((k / m : ℚ) : ℝ) ∨ √2 = ((-(k / m) : ℚ) : ℝ) := by
    push_cast
    rcases hr with h | h <;> rw [h] at hk
    · left
      rw [eq_div_iff hm0, hk]
    · right
      rw [← neg_eq_iff_eq_neg, eq_div_iff hm0, hk]
  rcases h2 with h2 | h2
  · exact irrational_sqrt_two ⟨_, h2.symm⟩
  · exact irrational_sqrt_two ⟨_, h2.symm⟩

theorem eq_zero_of_snd {A : Subring K} (hA : IsScalarOrder A) {p : K × K} (hp : p ∈ twist A)
    (h : p.2 = 0) : p = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  have h1 : a = √2 • b := sub_eq_zero.1 h
  have h2 := eq_zero_of_eq_sqrt_two_smul hA ha hb (Or.inl rfl) h1
  rw [h1, h2, smul_zero, add_zero, sub_zero]
  rfl

theorem eq_zero_of_fst {A : Subring K} (hA : IsScalarOrder A) {p : K × K} (hp : p ∈ twist A)
    (h : p.1 = 0) : p = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  have h1 : a = (-√2) • b := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  have h2 := eq_zero_of_eq_sqrt_two_smul hA ha hb (Or.inr rfl) h1
  rw [h1, h2, smul_zero, smul_zero, add_zero, sub_zero]
  rfl

theorem discreteTopology_twist {A : Subring K} (hA : IsScalarOrder A) :
    DiscreteTopology (twist A) := by
  obtain ⟨ε, hε, hgap⟩ := exists_gap hA.discrete
  refine DiscreteTopology.of_forall_le_norm hε fun x hx => ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨p, a, ha, b, hb, rfl⟩ := x
  have h1 : ‖a + √2 • b‖ < ε := lt_of_le_of_lt (norm_fst_le (a + √2 • b, a - √2 • b)) hlt
  have h2 : ‖a - √2 • b‖ < ε := lt_of_le_of_lt (norm_snd_le (a + √2 • b, a - √2 • b)) hlt
  have h3 : a = 0 := by
    refine hgap a ha ?_
    have h4 : (2 : ℝ) • a = a + √2 • b + (a - √2 • b) := by
      rw [two_smul]
      abel
    have h5 := norm_add_le (a + √2 • b) (a - √2 • b)
    rw [← h4, norm_smul, Real.norm_two] at h5
    linarith
  have h6 : b = 0 := by
    refine hgap b hb ?_
    rw [h3, zero_add, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)] at h1
    have h7 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
    nlinarith [norm_nonneg b]
  refine hx (Subtype.ext ?_)
  change (a + √2 • b, a - √2 • b) = (0 : K × K)
  rw [h3, h6, smul_zero, add_zero, sub_zero]
  rfl

theorem span_twist {A : Subring K} (hA : IsScalarOrder A) :
    Submodule.span ℝ (twist A : Set (K × K)) = ⊤ := by
  have h1 : Submodule.span ℝ (A : Set K) ≤ (Submodule.span ℝ (twist A : Set (K × K))).comap
      (LinearMap.prod LinearMap.id LinearMap.id) := by
    refine Submodule.span_le.2 fun a ha => Submodule.subset_span ⟨a, ha, 0, A.zero_mem, ?_⟩
    rw [smul_zero, add_zero, sub_zero]
    rfl
  have h2 : Submodule.span ℝ (A : Set K) ≤ (Submodule.span ℝ (twist A : Set (K × K))).comap
      (LinearMap.prod (√2 • LinearMap.id) (-(√2 • LinearMap.id))) := by
    refine Submodule.span_le.2 fun b hb => Submodule.subset_span ⟨0, A.zero_mem, b, hb, ?_⟩
    rw [zero_add, zero_sub]
    rfl
  rw [hA.span_eq_top] at h1 h2
  rw [eq_top_iff]
  rintro ⟨u, v⟩ -
  have h3 : ((1 / 2 : ℝ) • (u + v), (1 / 2 : ℝ) • (u + v)) ∈
      Submodule.span ℝ (twist A : Set (K × K)) := h1 (Submodule.mem_top : (1 / 2 : ℝ) • (u + v) ∈ _)
  have h4 : (√2 • ((√2)⁻¹ * (1 / 2) : ℝ) • (u - v), -(√2 • ((√2)⁻¹ * (1 / 2) : ℝ) • (u - v))) ∈
      Submodule.span ℝ (twist A : Set (K × K)) :=
    h2 (Submodule.mem_top : ((√2)⁻¹ * (1 / 2) : ℝ) • (u - v) ∈ _)
  have h5 : √2 * ((√2)⁻¹ * (1 / 2)) = 1 / 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 two_pos).ne', one_mul]
  rw [smul_smul, h5] at h4
  have h6 := Submodule.add_mem _ h3 h4
  have h7 : ((u, v) : K × K) = ((1 / 2 : ℝ) • (u + v), (1 / 2 : ℝ) • (u + v)) +
      ((1 / 2 : ℝ) • (u - v), -((1 / 2 : ℝ) • (u - v))) := by
    refine Prod.ext ?_ ?_
    · change u = (1 / 2 : ℝ) • (u + v) + (1 / 2 : ℝ) • (u - v)
      module
    · change v = (1 / 2 : ℝ) • (u + v) + -((1 / 2 : ℝ) • (u - v))
      module
  rw [h7]
  exact h6

/-- Multiples of `3 ^ k` for all `k`: only `0`. -/
theorem eq_zero_of_forall_three_pow {A : Subring K} (hA : IsScalarOrder A) {p : K × K}
    (h : ∀ k : ℕ, ∃ y ∈ twist A, p = (3 : ℤ) ^ k • y) : p = 0 := by
  obtain ⟨ε, hε, hgap⟩ := exists_gap (discreteTopology_twist hA)
  obtain ⟨k, hk⟩ := exists_nat_gt (‖p‖ / ε)
  obtain ⟨y, hy, hpy⟩ := h k
  have h1 : p = ((3 : ℝ) ^ k) • y := by
    rw [hpy, ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    rfl
  have h2 : (k : ℝ) < 3 ^ k := by
    have h3 : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
    exact_mod_cast h3
  have h4 : ‖p‖ = 3 ^ k * ‖y‖ := by
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h5 : y = 0 := by
    refine hgap y hy ?_
    rw [div_lt_iff₀ hε] at hk
    have h6 : (0 : ℝ) < 3 ^ k := by positivity
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  rw [hpy, h5, smul_zero]

end Order

section Pairs

variable {K ι : Type*} [NormedDivisionRing K] [StarRing K]

/-- A matrix over `K × K` from its two factors. -/
def pair (A B : Matrix ι ι K) : Matrix ι ι (K × K) := Matrix.of fun i j => (A i j, B i j)

/-- The first factor. -/
def fstM (M : Matrix ι ι (K × K)) : Matrix ι ι K := Matrix.of fun i j => (M i j).1

/-- The second factor. -/
def sndM (M : Matrix ι ι (K × K)) : Matrix ι ι K := Matrix.of fun i j => (M i j).2

theorem fstM_conjTranspose (M : Matrix ι ι (K × K)) : fstM Mᴴ = (fstM M)ᴴ := rfl

theorem sndM_conjTranspose (M : Matrix ι ι (K × K)) : sndM Mᴴ = (sndM M)ᴴ := rfl

theorem conjTranspose_pair (A B : Matrix ι ι K) : (pair A B)ᴴ = pair Aᴴ Bᴴ := rfl

variable [Fintype ι]

theorem pair_mul (A B C D : Matrix ι ι K) : pair A B * pair C D = pair (A * C) (B * D) := by
  ext i j
  · change (∑ k, (A i k, B i k) * (C k j, D k j) : K × K).1 = ∑ k, A i k * C k j
    exact Prod.fst_sum ..
  · change (∑ k, (A i k, B i k) * (C k j, D k j) : K × K).2 = ∑ k, B i k * D k j
    exact Prod.snd_sum ..

theorem fstM_mul (M N : Matrix ι ι (K × K)) : fstM (M * N) = fstM M * fstM N := by
  ext i j
  change (∑ k, M i k * N k j).1 = ∑ k, (M i k).1 * (N k j).1
  rw [Prod.fst_sum]
  rfl

theorem sndM_mul (M N : Matrix ι ι (K × K)) : sndM (M * N) = sndM M * sndM N := by
  ext i j
  change (∑ k, M i k * N k j).2 = ∑ k, (M i k).2 * (N k j).2
  rw [Prod.snd_sum]
  rfl

variable [DecidableEq ι]

theorem fstM_one : fstM (1 : Matrix ι ι (K × K)) = 1 := by
  ext i j
  change ((1 : Matrix ι ι (K × K)) i j).1 = _
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

theorem fstM_pow (M : Matrix ι ι (K × K)) (k : ℕ) : fstM (M ^ k) = fstM M ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, fstM_one]
  | succ k ih => rw [pow_succ, pow_succ, fstM_mul, ih]

variable [InnerProductSpace ℝ K] [IsHypScalar K]

/-- `K` as a normed algebra over the real numbers. -/
noncomputable abbrev normedAlgebraScalar (K : Type*) [NormedDivisionRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsHypScalar K] : NormedAlgebra ℝ K where
  toAlgebra := Algebra.ofModule (fun r x y => smul_mul_assoc r x y) fun r x y => mul_smul_comm r x y
  norm_smul_le r x := norm_smul_le r x

/-- The sum of the real parts of the two factors. -/
noncomputable def traceForm (K : Type*) [NormedDivisionRing K] [InnerProductSpace ℝ K] :
    K × K →ₗ[ℝ] ℝ :=
  (innerSL ℝ (1 : K) : K →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ K K +
    (innerSL ℝ (1 : K) : K →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ K K

theorem traceForm_apply (p : K × K) : traceForm K p = ⟪(1 : K), p.1⟫ + ⟪(1 : K), p.2⟫ := rfl

theorem hform_pair (S T : Matrix ι ι K) (x y : ι → K × K) :
    hform (pair S T) x y =
      (hform S (fun i => (x i).1) fun i => (y i).1, hform T (fun i => (x i).2) fun i => (y i).2) := by
  refine Prod.ext ?_ ?_
  · change (∑ i, star (x i) * ∑ j, (S i j, T i j) * y j : K × K).1 =
      ∑ i, star (x i).1 * ∑ j, S i j * (y j).1
    rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Prod.fst_mul, Prod.fst_sum]
    rfl
  · change (∑ i, star (x i) * ∑ j, (S i j, T i j) * y j : K × K).2 =
      ∑ i, star (x i).2 * ∑ j, T i j * (y j).2
    rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Prod.snd_mul, Prod.snd_sum]
    rfl

/-- `godement` for a pair of real diagonal forms over the order `twist A`, the second one negative
definite. -/
theorem godement_twist {A : Subring K} (hA : IsScalarOrder A) {s t : ι → ℝ} (hs : ∀ i, s i ≠ 0)
    (ht : ∀ i, t i ≤ -1) (hst : ∀ i, (s i • (1 : K), t i • (1 : K)) ∈ twist A) :
    ∃ ρ : ℝ, ∀ g : Matrix ι ι (K × K),
      gᴴ * pair (realDiag K s) (realDiag K t) * g = pair (realDiag K s) (realDiag K t) →
      ∃ γ γ' : Matrix ι ι (K × K), (∀ i j, γ i j ∈ twist A) ∧ (∀ i j, γ' i j ∈ twist A) ∧
        γ * γ' = 1 ∧ γ' * γ = 1 ∧
        γᴴ * pair (realDiag K s) (realDiag K t) * γ = pair (realDiag K s) (realDiag K t) ∧
        (∀ i j, ∃ a ∈ twist A, γ i j = (1 : Matrix ι ι (K × K)) i j + 3 • a) ∧
        ∀ i j, ‖(g * γ) i j‖ ≤ ρ := by
  letI : NormedAlgebra ℝ K := normedAlgebraScalar K
  haveI : ContinuousStar K := continuousStar_hypScalar
  haveI : ContinuousStar (K × K) :=
    ⟨(continuous_star.comp continuous_fst).prodMk (continuous_star.comp continuous_snd)⟩
  have ht0 : ∀ i, t i ≠ 0 := fun i h => by
    have := ht i
    rw [h] at this
    linarith
  refine godement (K × K) ι (twist A) (pair (realDiag K s) (realDiag K t)) (traceForm K) 3
    three_ne_zero (discreteTopology_twist hA) (span_twist hA) (fun a ha => star_mem_twist hA ha)
    ?_ ?_ ?_
  · intro i j
    change (Matrix.diagonal (fun i => s i • (1 : K)) i j, Matrix.diagonal (fun i => t i • (1 : K)) i j)
      ∈ twist A
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      exact hst j
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
      exact (twist A).zero_mem
  · intro x hx h
    have h1 : hform (pair (realDiag K s) (realDiag K t)) x x = 0 := h
    rw [hform_pair, hform_realDiag_self (K := K) t] at h1
    have h2 : (∑ i, t i * ‖(x i).2‖ ^ 2) • (1 : K) = (0 : ℝ) • (1 : K) := by
      rw [zero_smul]
      exact congrArg Prod.snd h1
    have h3 := smul_one_injective (K := K) h2
    have h4 : ∑ i, -(t i * ‖(x i).2‖ ^ 2) = 0 := by rw [Finset.sum_neg_distrib, h3, neg_zero]
    have h5 : ∀ i, 0 ≤ -(t i * ‖(x i).2‖ ^ 2) := fun i => by
      nlinarith [ht i, sq_nonneg ‖(x i).2‖]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => h5 i] at h4
    funext i
    refine eq_zero_of_snd hA (hx i) (norm_eq_zero.1 ?_)
    have h6 := neg_eq_zero.1 (h4 i (Finset.mem_univ i))
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_left (ht0 i))
  · intro y hy
    -- take `x` such that the form becomes a sum of squares
    have h1 := hy fun i => (s i • (y i).1, t i • (y i).2)
    have h2 : traceForm K (hform (pair (realDiag K s) (realDiag K t))
        (fun i => (s i • (y i).1, t i • (y i).2)) y) =
        ∑ i, (s i ^ 2 * ‖(y i).1‖ ^ 2 + t i ^ 2 * ‖(y i).2‖ ^ 2) := by
      have h3 : ∀ (r : ι → ℝ) (z : ι → K), ⟪(1 : K), hform (realDiag K r) (fun i => r i • z i) z⟫ =
          ∑ i, r i ^ 2 * ‖z i‖ ^ 2 := by
        intro r z
        rw [hform_realDiag, inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_smul, star_trivial (r i), smul_mul_assoc, IsHypScalar.star_mul_self_eq, smul_smul,
          smul_smul, inner_smul_right, real_inner_self_eq_norm_sq, norm_one]
        ring
      rw [hform_pair, traceForm_apply]
      change ⟪(1 : K), hform (realDiag K s) (fun i => s i • (y i).1) fun i => (y i).1⟫ +
        ⟪(1 : K), hform (realDiag K t) (fun i => t i • (y i).2) fun i => (y i).2⟫ = _
      rw [h3, h3, Finset.sum_add_distrib]
    have h4 : ∑ i, (s i ^ 2 * ‖(y i).1‖ ^ 2 + t i ^ 2 * ‖(y i).2‖ ^ 2) = 0 := by
      rw [← h2]
      exact h1
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h4
    funext i
    have h5 := h4 i (Finset.mem_univ i)
    have h6 : 0 ≤ s i ^ 2 * ‖(y i).1‖ ^ 2 := by positivity
    have h7 : 0 ≤ t i ^ 2 * ‖(y i).2‖ ^ 2 := by positivity
    have h8 : s i ^ 2 * ‖(y i).1‖ ^ 2 = 0 := by linarith
    have h9 : t i ^ 2 * ‖(y i).2‖ ^ 2 = 0 := by linarith
    refine Prod.ext (norm_eq_zero.1 ?_) (norm_eq_zero.1 ?_)
    · exact pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h8).resolve_left (pow_ne_zero 2 (hs i)))
    · exact pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h9).resolve_left (pow_ne_zero 2 (ht0 i)))

end Pairs

end QuaternionicCayleyMERigidity.Lib.Taut
