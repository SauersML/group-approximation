/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import QuaternionicCayleyMERigidity.Taut.Cayley.Statement

set_option autoImplicit false

/-!
# The identity behind the octonionic lines

For nine symmetric anticommuting involutions `S i` of a space of dimension 16 and every vector `u`

  `∑ i, ⟨S i u, u⟩² = |u|⁴`.

It is proved from the relations and the two numbers 9 and 16 only. Let `E = ∑ i, e i S i` for a
unit vector `e` with `⟨S i u, u⟩ = c e i`. It is an involution with trace 0. Put `v = u + E u` and
`w = u - E u`. The vectors `S i v` are orthogonal to `w`, and by counting dimensions they span the
sum of `ℝ v` and the space where `E = -1`. This contains `w`, so `v = 0` or `w = 0`.
-/

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Cayley

open Matrix

variable {ι n : Type*} [Fintype n]

/-! ## Quadratic forms of matrices -/

theorem dotProduct_mulVec_of_symm {A : Matrix n n ℝ} (hA : Aᵀ = A) (x y : n → ℝ) :
    x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

theorem dotProduct_transpose_mulVec (A : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ Aᵀ *ᵥ x = x ⬝ᵥ A *ᵥ x := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

theorem dotProduct_self_nonneg' (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- A symmetric matrix whose square has trace 0 is 0. -/
theorem eq_zero_of_trace_sq {D : Matrix n n ℝ} (hD : Dᵀ = D) (h : trace (D * D) = 0) : D = 0 := by
  rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_eq_transpose_of_trivial, hD]
  exact h

variable [Fintype ι]

/-! ## Combinations of the involutions -/

/-- `∑ i, e i S i`. -/
def comb (S : ι → Matrix n n ℝ) (e : ι → ℝ) : Matrix n n ℝ := ∑ i, e i • S i

theorem comb_mul (S : ι → Matrix n n ℝ) (e : ι → ℝ) (A : Matrix n n ℝ) :
    comb S e * A = ∑ i, e i • (S i * A) := by
  simp only [comb, Matrix.sum_mul, Matrix.smul_mul]

theorem mul_comb (S : ι → Matrix n n ℝ) (e : ι → ℝ) (A : Matrix n n ℝ) :
    A * comb S e = ∑ i, e i • (A * S i) := by
  simp only [comb, Matrix.mul_sum, Matrix.mul_smul]

theorem dotProduct_comb_mulVec (S : ι → Matrix n n ℝ) (e : ι → ℝ) (x y : n → ℝ) :
    x ⬝ᵥ comb S e *ᵥ y = ∑ i, e i * (x ⬝ᵥ S i *ᵥ y) := by
  simp only [comb, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]

variable [DecidableEq n] {S : ι → Matrix n n ℝ}

namespace IsSymmSystem

omit [Fintype ι] in
theorem trace_eq_zero (hS : IsSymmSystem S) {i j : ι} (hij : i ≠ j) :
    trace (S i) = 0 := by
  have h1 : S j * S i * S j = -S i := by
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left (hS.anti i j hij), Matrix.mul_neg,
      ← Matrix.mul_assoc, hS.sq, Matrix.one_mul]
  have h2 : trace (S j * S i * S j) = trace (S i) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hS.sq, Matrix.one_mul]
  rw [h1, trace_neg] at h2
  linarith

theorem comb_symm (hS : IsSymmSystem S) (e : ι → ℝ) : (comb S e)ᵀ = comb S e := by
  simp only [comb, transpose_sum, transpose_smul, hS.symm]

theorem mul_comb_add (hS : IsSymmSystem S) (e : ι → ℝ) (i : ι) :
    S i * comb S e + comb S e * S i = (2 * e i) • (1 : Matrix n n ℝ) := by
  classical
  have h : ∀ j, e j • (S i * S j) + e j • (S j * S i) =
      if j = i then (2 * e i) • (1 : Matrix n n ℝ) else 0 := by
    intro j
    split_ifs with hij
    · subst hij
      rw [hS.sq]
      module
    · rw [← smul_add, hS.anti i j (Ne.symm hij), smul_zero]
  rw [comb_mul, mul_comb, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => h j,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]

theorem comb_sq (hS : IsSymmSystem S) (e : ι → ℝ) :
    comb S e * comb S e = (∑ i, e i ^ 2) • (1 : Matrix n n ℝ) := by
  have h1 : comb S e * comb S e + comb S e * comb S e =
      ∑ i, e i • (S i * comb S e + comb S e * S i) := by
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← comb_mul S e, ← mul_comb S e]
  have h2 : ∑ i, e i • (S i * comb S e + comb S e * S i) =
      (2 * ∑ i, e i ^ 2) • (1 : Matrix n n ℝ) := by
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS.mul_comb_add, smul_smul]
    congr 1
    ring
  have h3 : (2 : ℝ) • (comb S e * comb S e) =
      (2 : ℝ) • ((∑ i, e i ^ 2) • (1 : Matrix n n ℝ)) := by
    rw [two_smul, h1, h2, smul_smul]
  exact smul_right_injective _ (two_ne_zero' ℝ) h3

/-- The orthogonality of `v = u + E u` and `w = u - E u` under all `S i`. -/
theorem orthogonal (hS : IsSymmSystem S) {e : ι → ℝ} (he : ∑ i, e i ^ 2 = 1) {u : n → ℝ} {c : ℝ}
    (hu : ∀ i, u ⬝ᵥ S i *ᵥ u = c * e i) (i : ι) :
    (u + comb S e *ᵥ u) ⬝ᵥ S i *ᵥ (u - comb S e *ᵥ u) = 0 := by
  have hE := hS.comb_symm e
  have hE2 : comb S e * comb S e = 1 := by rw [hS.comb_sq, he, one_smul]
  have hq : u ⬝ᵥ comb S e *ᵥ u = c := by
    rw [dotProduct_comb_mulVec]
    calc ∑ i, e i * (u ⬝ᵥ S i *ᵥ u) = ∑ i, c * e i ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hu]; ring
      _ = c := by rw [← Finset.mul_sum, he, mul_one]
  have hT : u ⬝ᵥ (S i * comb S e) *ᵥ u = u ⬝ᵥ (comb S e * S i) *ᵥ u := by
    rw [← dotProduct_transpose_mulVec, transpose_mul, hE, hS.symm]
  have hESE : comb S e * (S i * comb S e) = (2 * e i) • comb S e - S i := by
    rw [eq_sub_of_add_eq (hS.mul_comb_add e i), Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc, hE2, Matrix.one_mul]
  have h1 : (comb S e *ᵥ u) ⬝ᵥ S i *ᵥ u = u ⬝ᵥ (comb S e * S i) *ᵥ u := by
    rw [← dotProduct_mulVec_of_symm hE, mulVec_mulVec]
  have h2 : (comb S e *ᵥ u) ⬝ᵥ S i *ᵥ comb S e *ᵥ u = 2 * e i * c - c * e i := by
    rw [← dotProduct_mulVec_of_symm hE, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hESE,
      sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hq, hu, smul_eq_mul]
  rw [mulVec_sub, dotProduct_sub, add_dotProduct, add_dotProduct, h1, h2, hu, mulVec_mulVec, hT]
  ring

/-- The count of dimensions: with nine involutions in dimension 16, a vector `w` with `E w = -w`
that is orthogonal to all `S i v`, where `E v = v`, is 0 unless `v = 0`. -/
theorem mul_eq_zero_of_orthogonal (hS : IsSymmSystem S) (hι : Fintype.card ι = 9)
    (hn : Fintype.card n = 16) {e : ι → ℝ} (he : ∑ i, e i ^ 2 = 1) {v w : n → ℝ}
    (hv : comb S e *ᵥ v = v) (hw : comb S e *ᵥ w = -w) (hvw : ∀ i, v ⬝ᵥ S i *ᵥ w = 0) :
    (v ⬝ᵥ v) * (w ⬝ᵥ w) = 0 := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = comb S e := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = v ⬝ᵥ v := ⟨_, rfl⟩
  rw [← hEdef] at hv hw
  rw [← hr]
  have hE : Eᵀ = E := by rw [hEdef, hS.comb_symm]
  have hE2 : E * E = 1 := by rw [hEdef, hS.comb_sq, he, one_smul]
  have hEc : ∀ i, S i * E + E * S i = (2 * e i) • (1 : Matrix n n ℝ) := by
    intro i
    rw [hEdef, hS.mul_comb_add]
  have htr : ∀ i, trace (S i) = 0 := by
    intro i
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hι]; norm_num) i
    exact hS.trace_eq_zero (Ne.symm hj)
  have hEt : trace E = 0 := by
    rw [hEdef, comb, trace_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [trace_smul, htr, smul_zero]
  -- the vectors `S i v` are orthogonal and of the same length
  have hii : ∀ i, (S i *ᵥ v) ⬝ᵥ (S i *ᵥ v) = r := by
    intro i
    rw [← dotProduct_mulVec_of_symm (hS.symm i), mulVec_mulVec, hS.sq, one_mulVec, hr]
  have hij : ∀ i j, i ≠ j → (S i *ᵥ v) ⬝ᵥ (S j *ᵥ v) = 0 := by
    intro i j h
    have h1 : v ⬝ᵥ (S i * S j + S j * S i) *ᵥ v = 0 := by
      rw [hS.anti i j h, zero_mulVec, dotProduct_zero]
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec_of_symm (hS.symm i) v, dotProduct_mulVec_of_symm (hS.symm j) v,
      dotProduct_comm (S j *ᵥ v)] at h1
    linarith
  have hvi : ∀ i, v ⬝ᵥ S i *ᵥ v = r * e i := by
    intro i
    have h1 : v ⬝ᵥ (S i * E + E * S i) *ᵥ v = 2 * e i * r := by
      rw [hEc, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← hr]
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hv,
      dotProduct_mulVec_of_symm hE, hv] at h1
    linarith
  have hESv : ∀ i, E *ᵥ S i *ᵥ v = (2 * e i) • v - S i *ᵥ v := by
    intro i
    rw [mulVec_mulVec, eq_sub_of_add_eq' (hEc i), sub_mulVec, smul_mulVec,
      one_mulVec, ← mulVec_mulVec, hv]
  -- `Q` and `R` are both `r` times twice, once, the projection to the span of the `S i v`
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i, vecMulVec (S i *ᵥ v) (S i *ᵥ v) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (2 : ℝ) • vecMulVec v v + r • (1 - E) := ⟨_, rfl⟩
  have hQs : Qᵀ = Q := by simp only [hQ, transpose_sum, transpose_vecMulVec]
  have hRs : Rᵀ = R := by
    simp only [hR, transpose_add, transpose_smul, transpose_vecMulVec, transpose_sub,
      transpose_one, hE]
  have hRv : R *ᵥ v = (2 * r) • v := by
    rw [hR, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hv, sub_self,
      smul_zero, add_zero, vecMulVec_mulVec, op_smul_eq_smul, ← hr, smul_smul]
  have hRSv : ∀ i, R *ᵥ S i *ᵥ v = (2 * r) • S i *ᵥ v := by
    intro i
    rw [hR, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hESv,
      vecMulVec_mulVec, op_smul_eq_smul, hvi]
    module
  have hRQ : R * Q = (2 * r) • Q := by
    rw [hQ, Matrix.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_vecMulVec, hRSv, smul_vecMulVec]
  have hQR : Q * R = (2 * r) • Q := by
    have h := congrArg transpose hRQ
    rwa [transpose_mul, transpose_smul, hQs, hRs] at h
  have hQQ : Q * Q = r • Q := by
    have h : ∀ i, Q *ᵥ S i *ᵥ v = r • S i *ᵥ v := by
      intro i
      rw [hQ, sum_mulVec, Finset.sum_eq_single i]
      · rw [vecMulVec_mulVec, op_smul_eq_smul, hii]
      · intro j _ hj
        rw [vecMulVec_mulVec, op_smul_eq_smul, hij j i hj, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have h' : Q * ∑ i, vecMulVec (S i *ᵥ v) (S i *ᵥ v) =
        r • ∑ i, vecMulVec (S i *ᵥ v) (S i *ᵥ v) := by
      rw [Matrix.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_vecMulVec, h, smul_vecMulVec]
    rwa [← hQ] at h'
  have hRR : R * R = (2 * r) • R := by
    have h1 : R * (1 - E) = (2 * r) • (1 - E) := by
      have h2 : (1 - E) * (1 - E) = (2 : ℝ) • (1 - E) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hE2]
        module
      have h3 : vecMulVec v v * (1 - E) = 0 := by
        rw [vecMulVec_mul, ← mulVec_transpose, transpose_sub, transpose_one, hE, sub_mulVec,
          one_mulVec, hv, sub_self, vecMulVec_zero]
      rw [hR, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, h2, h3]
      module
    have h' : R * ((2 : ℝ) • vecMulVec v v + r • (1 - E)) =
        (2 * r) • ((2 : ℝ) • vecMulVec v v + r • (1 - E)) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_vecMulVec, hRv, h1,
        smul_vecMulVec]
      module
    rwa [← hR] at h'
  have htQ : trace Q = 9 * r := by
    rw [hQ, trace_sum, Finset.sum_congr rfl fun i _ => (trace_vecMulVec _ _).trans (hii i),
      Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul, Nat.cast_ofNat]
  have htR : trace R = 18 * r := by
    rw [hR, trace_add, trace_smul, trace_smul, trace_sub, trace_one, hEt, trace_vecMulVec, hn,
      ← hr, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hD : (2 : ℝ) • Q - R = 0 := by
    refine eq_zero_of_trace_sq ?_ ?_
    · rw [transpose_sub, transpose_smul, hQs, hRs]
    · have h : ((2 : ℝ) • Q - R) * ((2 : ℝ) • Q - R) = (2 * r) • R - (4 * r) • Q := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, hQQ, hQR, hRQ, hRR]
        module
      rw [h, trace_sub, trace_smul, trace_smul, htQ, htR, smul_eq_mul, smul_eq_mul]
      ring
  -- so `w` is orthogonal to itself
  have hwQ : w ⬝ᵥ Q *ᵥ w = 0 := by
    rw [hQ, sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [vecMulVec_mulVec, op_smul_eq_smul, ← dotProduct_mulVec_of_symm (hS.symm i), hvw,
      zero_smul, dotProduct_zero]
  have hwR : w ⬝ᵥ R *ᵥ w = 2 * (v ⬝ᵥ w) ^ 2 + 2 * (r * (w ⬝ᵥ w)) := by
    rw [hR, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hw, vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_sub, dotProduct_neg, dotProduct_comm w v]
    simp only [smul_eq_mul]
    ring
  have h0 : w ⬝ᵥ ((2 : ℝ) • Q - R) *ᵥ w = 0 := by rw [hD, zero_mulVec, dotProduct_zero]
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hwQ, hwR, smul_zero] at h0
  have h1 : 0 ≤ r * (w ⬝ᵥ w) := by
    rw [hr]
    exact mul_nonneg (dotProduct_self_nonneg' v) (dotProduct_self_nonneg' w)
  exact le_antisymm (by linarith [sq_nonneg (v ⬝ᵥ w)]) h1

/-- The identity for a vector `u` whose moments are `c e i` with a unit vector `e`. -/
theorem sq_eq_of_moment (hS : IsSymmSystem S) (hι : Fintype.card ι = 9)
    (hn : Fintype.card n = 16) {e : ι → ℝ} (he : ∑ i, e i ^ 2 = 1) {u : n → ℝ} {c : ℝ}
    (hu : ∀ i, u ⬝ᵥ S i *ᵥ u = c * e i) : c ^ 2 = (u ⬝ᵥ u) ^ 2 := by
  have hE := hS.comb_symm e
  have hE2 : comb S e * comb S e = 1 := by rw [hS.comb_sq, he, one_smul]
  have hq : u ⬝ᵥ comb S e *ᵥ u = c := by
    rw [dotProduct_comb_mulVec]
    calc ∑ i, e i * (u ⬝ᵥ S i *ᵥ u) = ∑ i, c * e i ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hu]; ring
      _ = c := by rw [← Finset.mul_sum, he, mul_one]
  have hEu : (comb S e *ᵥ u) ⬝ᵥ (comb S e *ᵥ u) = u ⬝ᵥ u := by
    rw [← dotProduct_mulVec_of_symm hE, mulVec_mulVec, hE2, one_mulVec]
  have h := hS.mul_eq_zero_of_orthogonal hι hn he (v := u + comb S e *ᵥ u)
    (w := u - comb S e *ᵥ u)
    (by rw [mulVec_add, mulVec_mulVec, hE2, one_mulVec, add_comm])
    (by rw [mulVec_sub, mulVec_mulVec, hE2, one_mulVec, neg_sub])
    (hS.orthogonal he hu)
  have h1 : (u + comb S e *ᵥ u) ⬝ᵥ (u + comb S e *ᵥ u) = 2 * (u ⬝ᵥ u) + 2 * c := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct, hEu,
      dotProduct_comm (comb S e *ᵥ u) u, hq]
    ring
  have h2 : (u - comb S e *ᵥ u) ⬝ᵥ (u - comb S e *ᵥ u) = 2 * (u ⬝ᵥ u) - 2 * c := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hEu,
      dotProduct_comm (comb S e *ᵥ u) u, hq]
    ring
  rw [h1, h2] at h
  linear_combination (-1 / 4 : ℝ) * h

/-- **The identity.** `∑ i, ⟨S i u, u⟩² = |u|⁴` for nine symmetric anticommuting involutions in
dimension 16. -/
theorem sum_sq (hS : IsSymmSystem S) (hι : Fintype.card ι = 9) (hn : Fintype.card n = 16)
    (u : n → ℝ) : ∑ i, (u ⬝ᵥ S i *ᵥ u) ^ 2 = (u ⬝ᵥ u) ^ 2 := by
  classical
  have hs : 0 ≤ ∑ i, (u ⬝ᵥ S i *ᵥ u) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hs.eq_or_lt with h0 | hpos
  · have hz : ∀ i, u ⬝ᵥ S i *ᵥ u = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (u ⬝ᵥ S i *ᵥ u)).1 h0.symm
        i (Finset.mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hι]; norm_num)
    have h := hS.sq_eq_of_moment hι hn (e := Pi.single i₀ 1) (u := u) (c := 0)
      (by simp [Pi.single_apply]) (fun i => by rw [hz, zero_mul])
    rw [← h0, ← h]
    norm_num
  · set s := ∑ i, (u ⬝ᵥ S i *ᵥ u) ^ 2 with hsdef
    have hr : √s ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have h := hS.sq_eq_of_moment hι hn (e := fun i => (u ⬝ᵥ S i *ᵥ u) / √s) (u := u) (c := √s)
      (by
        simp only [div_pow]
        rw [← Finset.sum_div, Real.sq_sqrt hs, ← hsdef, div_self hpos.ne'])
      (fun i => (mul_div_cancel₀ _ hr).symm)
    rw [← h, Real.sq_sqrt hs]

/-- `(∑ i, ⟨S i u, u⟩ S i)² = |u|⁴`. -/
theorem moment_sq (hS : IsSymmSystem S) (hι : Fintype.card ι = 9) (hn : Fintype.card n = 16)
    (u : n → ℝ) : moment S u * moment S u = ((u ⬝ᵥ u) ^ 2) • (1 : Matrix n n ℝ) := by
  rw [← hS.sum_sq hι hn u]
  exact hS.comb_sq fun i => u ⬝ᵥ S i *ᵥ u

theorem moment_symm (hS : IsSymmSystem S) (u : n → ℝ) : (moment S u)ᵀ = moment S u :=
  hS.comb_symm fun i => u ⬝ᵥ S i *ᵥ u

/-- `∑ i, ⟨S i u, u⟩ S i` has the eigenvector `u`, with eigenvalue `|u|²`. -/
theorem moment_mulVec (hS : IsSymmSystem S) (hι : Fintype.card ι = 9)
    (hn : Fintype.card n = 16) (u : n → ℝ) : moment S u *ᵥ u = (u ⬝ᵥ u) • u := by
  have h1 : u ⬝ᵥ moment S u *ᵥ u = (u ⬝ᵥ u) ^ 2 := by
    rw [← hS.sum_sq hι hn u]
    exact (dotProduct_comb_mulVec S (fun i => u ⬝ᵥ S i *ᵥ u) u u).trans
      (Finset.sum_congr rfl fun i _ => (pow_two _).symm)
  have h2 : (moment S u *ᵥ u) ⬝ᵥ (moment S u *ᵥ u) = (u ⬝ᵥ u) ^ 2 * (u ⬝ᵥ u) := by
    rw [← dotProduct_mulVec_of_symm (hS.moment_symm u), mulVec_mulVec, hS.moment_sq hι hn,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← sub_eq_zero, ← dotProduct_self_eq_zero, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    h2]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (moment S u *ᵥ u) u, h1]
  ring

end IsSymmSystem

end QuaternionicCayleyMERigidity.Lib.Taut.Cayley
