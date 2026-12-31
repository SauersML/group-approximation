/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Dimension.Matrix

/-!
# The dimension argument of Step 4

A projection `Q` below the cohomology projection `R`, with `Q A_n R' → 0` in rank, vanishes when the
cutoff maps `A_n`, `B_n` are chain maps and homotopy inverses up to rank errors tending to zero.
The rank is the von Neumann rank `mrank` of matrices over a tracial von Neumann algebra
(ported from `constantterm/gln`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Dim

open Filter Topology Matrix

variable {N : Type} [TracialVonNeumannAlgebra N]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Multiplying by isometries on both sides preserves the rank. -/
theorem mrank_isometry [DecidableEq ι] [DecidableEq κ] {a : Matrix μ ι N} {b : Matrix μ κ N}
    (h : aᴴ * a = 1) (k : bᴴ * b = 1) (f : Matrix ι κ N) : mrank (a * f * bᴴ) = mrank f := by
  refine le_antisymm ((mrank_mul_le_left _ _).trans (mrank_mul_le_right _ _)) ?_
  have e : aᴴ * (a * f * bᴴ) * b = f := by
    simp only [Matrix.mul_assoc, k, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  calc mrank f = mrank (aᴴ * (a * f * bᴴ) * b) := by rw [e]
    _ ≤ mrank (a * f * bᴴ) := (mrank_mul_le_left _ _).trans (mrank_mul_le_right _ _)

/-- The rank is subadditive. -/
theorem mrank_add_le (f g : Matrix ι κ N) : mrank (f + g) ≤ mrank f + mrank g := by
  classical
  have a : (fromRows 1 0 : Matrix (ι ⊕ κ) ι N)ᴴ * (fromRows 1 0 : Matrix (ι ⊕ κ) ι N) = 1 := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have b : (fromRows 0 1 : Matrix (ι ⊕ κ) κ N)ᴴ * (fromRows 0 1 : Matrix (ι ⊕ κ) κ N) = 1 := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have s (x y : Matrix (ι ⊕ κ) (ι ⊕ κ) N) : mrank (x + y) ≤ mrank x + mrank y := by
    rw [mrank_eq_rank, mrank_eq_rank, mrank_eq_rank]
    exact rank_add_le (CStarMatrix.ofMatrix x) (CStarMatrix.ofMatrix y)
  rw [← mrank_isometry a b (f + g), ← mrank_isometry a b f, ← mrank_isometry a b g,
    Matrix.mul_add, Matrix.add_mul]
  exact s _ _

section Sequences

variable {p q r : ℕ → Type} [∀ n, Fintype (p n)] [∀ n, Fintype (q n)] [∀ n, Fintype (r n)]

/-- Two sequences of matrices agree up to a rank tending to zero. -/
def Approx (S T : ∀ n, Matrix (p n) (q n) N) : Prop :=
  Tendsto (fun n => mrank (S n - T n)) atTop (𝓝 0)

/-- A sequence whose rank tends to zero. -/
def Small (S : ∀ n, Matrix (p n) (q n) N) : Prop := Tendsto (fun n => mrank (S n)) atTop (𝓝 0)

theorem Small.of_le {S : ∀ n, Matrix (p n) (q n) N} {t : ℕ → ℝ} (h : ∀ n, mrank (S n) ≤ t n)
    (ht : Tendsto t atTop (𝓝 0)) : Small S :=
  squeeze_zero (fun n => mrank_nonneg _) h ht

theorem Small.add {S T : ∀ n, Matrix (p n) (q n) N} (hS : Small S) (hT : Small T) :
    Small fun n => S n + T n :=
  Small.of_le (fun n => mrank_add_le _ _) (by simpa using Tendsto.add hS hT)

theorem Small.mul_left {S : ∀ n, Matrix (p n) (q n) N} (hS : Small S)
    (T : ∀ n, Matrix (r n) (p n) N) : Small fun n => T n * S n :=
  Small.of_le (fun n => mrank_mul_le_right _ _) hS

theorem Small.mul_right {S : ∀ n, Matrix (p n) (q n) N} (hS : Small S)
    (T : ∀ n, Matrix (q n) (r n) N) : Small fun n => S n * T n :=
  Small.of_le (fun n => mrank_mul_le_left _ _) hS

end Sequences

/-- A constant sequence with rank tending to zero is zero. -/
theorem eq_zero_of_small {Q : Matrix ι κ N} (h : Small fun _ : ℕ => Q) : Q = 0 :=
  mrank_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h)

/-- The rank of `y` on the range of `fᴴ` is the rank of `f * y`. -/
theorem mrank_rangeProjection_adjoint_mul (f : Matrix ι κ N) (y : Matrix κ μ N) :
    mrank (matrixRangeProjection fᴴ * y) = mrank (f * y) := by
  rw [← mrank_star, conjTranspose_mul, star_matrixRangeProjection,
    mrank_mul_matrixRangeProjection, ← conjTranspose_mul, mrank_star]

/-- **The end of Step 4.** `δ₀, δ₁` and `δ₀', δ₁'` are the coboundaries into and out of the degree
in question, `R` and `R'` the projections onto reduced cohomology, `A` and `B` the cutoff chain maps,
`U` and `W` the cutoff homotopy. A matrix `Q = Q R` with `Q A_n R' → 0` in rank is zero. -/
theorem eq_zero_of_approx_inverse {j k l : Type} {j' k' l' : ℕ → Type} [Fintype j] [Fintype k] [Fintype l]
    [∀ n, Fintype (j' n)] [∀ n, Fintype (k' n)] [∀ n, Fintype (l' n)] [DecidableEq k]
    [∀ n, DecidableEq (k' n)]
    {δ₀ : Matrix k j N} {δ₁ : Matrix l k N} {δ₀' : ∀ n, Matrix (k' n) (j' n) N} {δ₁' : ∀ n, Matrix (l' n) (k' n) N}
    {e R Q : Matrix k k N} {e' R' : ∀ n, Matrix (k' n) (k' n) N}
    {A : ∀ n, Matrix k (k' n) N} {Aprev : ∀ n, Matrix j (j' n) N} {B : ∀ n, Matrix (k' n) k N}
    {Bnext : ∀ n, Matrix (l' n) l N} {U : ℕ → Matrix j k N} {W : ℕ → Matrix k l N}
    (hRδ : R * δ₀ = 0) (hδR : δ₁ * R = 0) (hQR : Q * R = Q)
    (heR : e * R = R) (hAe : ∀ n, A n * e' n = A n)
    (hR' : ∀ n, R' n = e' n - matrixRangeProjection (δ₀' n) - matrixRangeProjection (δ₁' n)ᴴ)
    (hA : Approx (fun n => δ₀ * Aprev n) (fun n => A n * δ₀' n))
    (hB : Approx (fun n => δ₁' n * B n) (fun n => Bnext n * δ₁))
    (hAB : Approx (fun n => A n * B n) (fun n => e + δ₀ * U n + W n * δ₁))
    (hQA : Small fun n => Q * A n * R' n) : Q = 0 := by
  have hQδ : Q * δ₀ = 0 := by rw [← hQR, Matrix.mul_assoc, hRδ, Matrix.mul_zero]
  -- the part of `Q A B R` through the closure of the coboundaries
  have hE : Small fun n => Q * A n * matrixRangeProjection (δ₀' n) := by
    have h1 : Small fun n => Q * (A n * δ₀' n) := by
      refine Small.of_le (fun n => ?_) hA
      have h2 : Q * (A n * δ₀' n) = (-Q) * (δ₀ * Aprev n - A n * δ₀' n) := by
        rw [Matrix.neg_mul, Matrix.mul_sub, ← Matrix.mul_assoc Q δ₀, hQδ, Matrix.zero_mul,
          zero_sub, neg_neg]
      rw [h2]
      exact mrank_mul_le_right _ _
    refine Small.of_le (fun n => le_of_eq ?_) h1
    rw [mrank_mul_matrixRangeProjection, Matrix.mul_assoc]
  -- the part orthogonal to the cocycles
  have hC : Small fun n => matrixRangeProjection (δ₁' n)ᴴ * (B n * R) := by
    refine Small.of_le (fun n => ?_) hB
    rw [mrank_rangeProjection_adjoint_mul]
    have h2 : δ₁' n * (B n * R) = (δ₁' n * B n - Bnext n * δ₁) * R := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (Bnext n), hδR, Matrix.mul_zero, sub_zero,
        Matrix.mul_assoc]
    rw [h2]
    exact mrank_mul_le_left _ _
  have h0 : Small fun n => Q * (A n * B n - (e + δ₀ * U n + W n * δ₁)) * (-R) :=
    (Small.mul_left hAB fun _ => Q).mul_right fun _ => -R
  have h1 := ((h0.add (hQA.mul_right fun n => B n * R)).add
    ((hE.mul_right fun n => B n * R).add (hC.mul_left fun n => Q * A n)))
  refine eq_zero_of_small (Small.of_le (fun n => le_of_eq (congrArg mrank ?_)) h1)
  have h2 : Q * (e + δ₀ * U n + W n * δ₁) * R = Q := by
    have h7 : Q * e * R = Q := by rw [Matrix.mul_assoc, heR, hQR]
    rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc Q δ₀, hQδ,
      Matrix.zero_mul, add_zero, Matrix.add_mul, h7, Matrix.mul_assoc Q, Matrix.mul_assoc (W n),
      hδR, Matrix.mul_zero, Matrix.mul_zero, add_zero]
  have h3 : A n = A n * R' n + A n * matrixRangeProjection (δ₀' n) +
      A n * matrixRangeProjection (δ₁' n)ᴴ := by
    rw [← Matrix.mul_add, ← Matrix.mul_add, hR']
    have h4 : e' n - matrixRangeProjection (δ₀' n) - matrixRangeProjection (δ₁' n)ᴴ +
        matrixRangeProjection (δ₀' n) + matrixRangeProjection (δ₁' n)ᴴ = e' n := by abel
    rw [h4, hAe]
  have h5 : Q * (A n * B n) * R = Q * A n * R' n * (B n * R) +
      (Q * A n * matrixRangeProjection (δ₀' n) * (B n * R) +
        Q * A n * (matrixRangeProjection (δ₁' n)ᴴ * (B n * R))) := by
    conv_lhs => rw [h3]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
  have h6 : Q * (A n * B n - (e + δ₀ * U n + W n * δ₁)) * (-R) = Q - Q * (A n * B n) * R := by
    rw [Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul, h2, neg_sub]
  rw [h6, h5]
  abel

end RankOneMERigidity.Lib.Dim
