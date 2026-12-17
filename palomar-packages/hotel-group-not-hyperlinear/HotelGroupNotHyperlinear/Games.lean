/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices
public import HotelGroupNotHyperlinear.Models

/-!
# The game: the later one wins

The members of a list have labels, which are numbers from `0` to `M`.  Two lists play: a member `v` of `X` and a member `u` of `Z`
are drawn with probability `|(σ u) v| ^ 2`, and the later label wins.  `Labels.duel` is what `Z` gains on average.

* `completion_spec`, `Hotel.fill`: one more member makes a bounded symmetric list full;
* `covSet_compact`, `covSet_convex`: the covariances of the full lists that are moved little form a compact convex set;
* `Labels.Honest`: a weight is honest for a list if a member drawn with a fixed matrix has on average at most the weight `1`;
* `Labels.duelC_swap`: the game is fair;
* `Labels.exists_forms`: all positive forms are the forms of a list;
* `Labels.half`: the two parts of a matrix for a check, which are perpendicular;
* `Labels.gain_sub_le`, `Labels.le_gain_fill`: the average gain changes little if a list changes little or is filled up.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## Completing a list -/

section

open scoped ComplexOrder Matrix

open Matrix

namespace HotelGroupNotHyperlinear.Proof

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- A Hermitian matrix above `η > 0` has a Hermitian square root above `√η`. -/
theorem exists_sqrt {N : Mat d} (hN : N.IsHermitian) {η : ℝ} (hη : 0 ≤ η) (h : (N - (η : ℂ) • 1).PosSemidef) :
    ∃ P : Mat d, Pᴴ = P ∧ P * P = N ∧ (P - ((√η : ℝ) : ℂ) • 1).PosSemidef := by
  set U : Mat d := (hN.eigenvectorUnitary : Mat d) with hU
  have hUU : U * Uᴴ = 1 := coe_mul_conjTranspose hN.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := coe_conjTranspose_mul hN.eigenvectorUnitary
  have hspec : N = U * diagonal (fun i => (hN.eigenvalues i : ℂ)) * Uᴴ := hN.spectral_theorem
  have hev : ∀ i, η ≤ hN.eigenvalues i := by
    intro i
    have h1 := h.conjTranspose_mul_mul_same U
    have h2 : Uᴴ * (N - (η : ℂ) • 1) * U = diagonal (fun i => ((hN.eigenvalues i - η : ℝ) : ℂ)) := by
      have : Uᴴ * N * U = diagonal (fun i => (hN.eigenvalues i : ℂ)) := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc, hUU', Matrix.mul_one]
        rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul, this, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hUU',
        smul_one_eq_diagonal, diagonal_sub]
      congr 1; ext i; push_cast; rfl
    rw [h2] at h1
    have h3 := posSemidef_diagonal_iff.1 h1 i
    have h4 : (0 : ℝ) ≤ hN.eigenvalues i - η := by exact_mod_cast h3
    linarith
  refine ⟨U * diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ)) * Uᴴ, ?_, ?_, ?_⟩
  · have : (diagonal fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ))ᴴ = diagonal fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ) := by
      rw [diagonal_conjTranspose]; congr 1; ext i; simp
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, this, Matrix.mul_assoc]
  · conv_rhs => rw [hspec]
    have : diagonal (fun i => (hN.eigenvalues i : ℂ)) = diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ))
        * diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]; congr 1; ext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hη.trans (hev i))]
    rw [this]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
  · have : U * diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ)) * Uᴴ - ((√η : ℝ) : ℂ) • 1
        = U * diagonal (fun i => ((√(hN.eigenvalues i) - √η : ℝ) : ℂ)) * Uᴴ := by
      have e : diagonal (fun i => ((√(hN.eigenvalues i) - √η : ℝ) : ℂ))
          = diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ)) - ((√η : ℝ) : ℂ) • 1 := by
        rw [smul_one_eq_diagonal, diagonal_sub]; congr 1; ext i; push_cast; rfl
      rw [e, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hUU]
    rw [this]
    refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.2 fun i => ?_) U
    have : (0 : ℝ) ≤ √(hN.eigenvalues i) - √η := sub_nonneg.2 (Real.sqrt_le_sqrt (hev i))
    exact_mod_cast this

/-- The square root is `1/(2√η)`-Lipschitz above `η`, without choosing eigenbases. -/
theorem msq_sqrt_sub_le {P R : Mat d} {t : ℝ} (hP : Pᴴ = P) (hR : Rᴴ = R)
    (hPt : (P - (t : ℂ) • 1).PosSemidef) (hRt : (R - (t : ℂ) • 1).PosSemidef) (ht : 0 ≤ t) :
    (2 * t) ^ 2 * msq (P - R) ≤ msq (P * P - R * R) := by
  obtain ⟨X, hX⟩ : ∃ X, X = P - R := ⟨_, rfl⟩
  rw [← hX]
  have hXh : Xᴴ = X := by rw [hX, conjTranspose_sub, hP, hR]
  -- the pairing of `X` with `P² - R² = P X + X R`
  have e : P * P - R * R = P * X + X * R := by rw [hX]; noncomm_ring
  have h1 : t * msq X ≤ ntr (X * (P * X)) := by
    have := ntr_nonneg (hPt.conjTranspose_mul_mul_same X)
    rw [Matrix.mul_sub, Matrix.sub_mul, map_sub, hXh, mul_smul_comm, Matrix.mul_one, smul_mul_assoc] at this
    have h2 : ntr ((t : ℂ) • (X * X)) = t * msq X := by
      rw [msq_eq_ntr, hXh, show ((t : ℂ) • (X * X)) = t • (X * X) by ext; simp, map_smul, smul_eq_mul]
    rw [h2, Matrix.mul_assoc] at this; linarith
  have h2 : t * msq X ≤ ntr (X * (X * R)) := by
    have := ntr_nonneg (hRt.mul_mul_conjTranspose_same X)
    rw [Matrix.mul_sub, Matrix.sub_mul, map_sub, hXh, mul_smul_comm, Matrix.mul_one, smul_mul_assoc] at this
    have h2 : ntr ((t : ℂ) • (X * X)) = t * msq X := by
      rw [msq_eq_ntr, hXh, show ((t : ℂ) • (X * X)) = t • (X * X) by ext; simp, map_smul, smul_eq_mul]
    rw [h2, ntr_mul_comm] at this; linarith
  have h3 : 2 * t * msq X ≤ ntr (X * (P * P - R * R)) := by rw [e, Matrix.mul_add, map_add]; linarith
  -- Cauchy--Schwarz by completing the square
  have h4 : ∀ Y : Mat d, Yᴴ = Y → 2 * (2 * t) * ntr (X * Y) ≤ (2 * t) ^ 2 * msq X + msq Y := by
    intro Y hY
    have h5 := msq_nonneg (((2 * t : ℝ) : ℂ) • X - Y)
    have h6 : msq (((2 * t : ℝ) : ℂ) • X - Y) = (2 * t) ^ 2 * msq X - 2 * (2 * t) * ntr (X * Y) + msq Y := by
      have h7 : ((2 * t : ℝ) : ℂ) • X = (2 * t) • X := by ext; simp
      rw [h7, msq_eq_ntr, conjTranspose_sub, conjTranspose_smul, hXh, hY, star_trivial, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, map_sub, map_sub, map_sub, smul_mul_smul_comm, map_smul, smul_mul_assoc, map_smul, mul_smul_comm,
        map_smul, ntr_mul_comm Y X, msq_eq_ntr X, msq_eq_ntr Y, hXh, hY]
      simp only [smul_eq_mul]; ring
    rw [h6] at h5; linarith
  have h5 := h4 (P * P - R * R) (by simp [conjTranspose_sub, conjTranspose_mul, hP, hR])
  nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * (2 * t) by positivity)]

theorem lnorm_unit_sq (x : Mat d) : lsq (fun _ : Unit => x) = msq x := by simp [lsq]

theorem rsmul_eq (c : ℝ) (x : Mat d) : c • x = (c : ℂ) • x := by ext; simp

theorem ntr_conjTranspose (x : Mat d) : ntr xᴴ = ntr x := by
  rw [ntr_apply, trace_conjTranspose, Complex.star_def, Complex.conj_re, ntr_apply]

theorem two_ntr_le (x y : Mat d) : 2 * ntr (xᴴ * y) ≤ msq x + msq y := by
  have h1 := msq_nonneg (x - y)
  have h2 : ntr (yᴴ * x) = ntr (xᴴ * y) := by
    rw [← ntr_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have h3 : msq (x - y) = msq x + msq y - 2 * ntr (xᴴ * y) := by
    rw [msq_eq_ntr, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, map_sub, map_sub, map_sub, h2,
      msq_eq_ntr x, msq_eq_ntr y]; ring
  linarith

/-- Pairing a list with a contracting column. -/
theorem msq_sum_mul_le {A : ι → Mat d} (B : ι → Mat d) (hA : (1 - gramR A).PosSemidef) :
    msq (∑ i, (A i)ᴴ * B i) ≤ lsq B := by
  set S := ∑ i, (A i)ᴴ * B i with hS
  have h1 : msq S = ∑ i, ntr ((A i * S)ᴴ * B i) := by
    rw [msq_eq_ntr]
    conv_lhs => rw [hS]
    rw [← hS, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul, Matrix.mul_assoc]
  have h2 : 2 * msq S ≤ lsq (fun i => A i * S) + lsq B := by
    rw [h1, Finset.mul_sum, lsq, lsq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => two_ntr_le _ _
  linarith [lsq_mul_right_le S hA]

/-- The marginal is 2-Lipschitz on bounded lists. -/
theorem mnorm_gramR_sub_le {X Y : ι → Mat d} (hX : Bdd X) (hY : Bdd Y) :
    msq (gramR X - gramR Y) ≤ 4 * lsq (X - Y) := by
  have e : gramR X - gramR Y = (∑ i, (X i)ᴴ * (X - Y) i) + (∑ i, (Y i)ᴴ * (X - Y) i)ᴴ := by
    simp only [gramR, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Pi.sub_apply, conjTranspose_sub,
      Matrix.mul_sub, Finset.sum_sub_distrib]
    abel
  have h1 := msq_sum_mul_le (X - Y) hX.1
  have h2 := msq_sum_mul_le (X - Y) hY.1
  have h3 : ∀ x y : Mat d, msq (x + y) ≤ 2 * msq x + 2 * msq y := by
    intro x y
    have h4 := two_ntr_le x y
    have h5 : ntr (yᴴ * x) = ntr (xᴴ * y) := by
      rw [← ntr_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    have h6 : msq (x + y) = msq x + msq y + 2 * ntr (xᴴ * y) := by
      rw [msq_eq_ntr, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, map_add, map_add, map_add, h5,
        msq_eq_ntr x, msq_eq_ntr y]; ring
    linarith
  rw [e]
  refine (h3 _ _).trans ?_
  rw [msq_conjTranspose]; linarith

/-- The matrix that completes a bounded list. -/
theorem exists_root {Z : ι → Mat d} (hB : Bdd Z) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ P : Mat d, Pᴴ = P ∧ P * P = 1 - (1 - η) • gramR Z ∧ (P - ((√η : ℝ) : ℂ) • 1).PosSemidef := by
  have hη1 : 0 ≤ 1 - η := by linarith
  set N : Mat d := 1 - (1 - η) • gramR Z with hN
  have hNη : N - (η : ℂ) • 1 = (1 - η) • (1 - gramR Z) := by
    rw [hN, ← rsmul_eq, smul_sub, sub_smul (1 : ℝ) η (1 : Mat d), one_smul]; abel
  have hpos : (N - (η : ℂ) • 1).PosSemidef := by rw [hNη]; exact posSemidef_rsmul hB.1 hη1
  have hNh : N.IsHermitian := by
    have h2 : (gramR Z)ᴴ = gramR Z := by simp [gramR, conjTranspose_sum]
    rw [IsHermitian, hN, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial, h2]
  exact exists_sqrt hNh h0 hpos

/-- Completion of a symmetric bounded list to a symmetric full one, by the matrix `P` of `exists_root`. -/
theorem completion_spec {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {P : Mat d}
    (hP : Pᴴ = P) (hPM : P * P = 1 - (1 - η) • gramR Z) (hPη : (P - ((√η : ℝ) : ℂ) • 1).PosSemidef) :
    Full (Sum.elim (√(1 - η) • Z) fun _ : Unit => P) ∧ LSym (Sum.elim (√(1 - η) • Z) fun _ : Unit => P)
      ∧ lsq (Sum.elim (√(1 - η) • Z) (fun _ : Unit => P) - Sum.elim Z 0) ≤ 1 - lsq Z + 2 * η
      ∧ ∀ u : UMat d, lsq (lconj u (Sum.elim (√(1 - η) • Z) fun _ : Unit => P) - Sum.elim (√(1 - η) • Z) fun _ : Unit => P)
          ≤ η⁻¹ * lsq (lconj u Z - Z) := by
  have hη1 : 0 ≤ 1 - η := by linarith
  set r := √(1 - η) with hr
  have hr2 : r ^ 2 = 1 - η := Real.sq_sqrt hη1
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrη : 1 - η ≤ r := by nlinarith
  set N : Mat d := 1 - (1 - η) • gramR Z with hN
  have hPN : P * P = N := hPM
  have hgP : gramR (fun _ : Unit => P) = N := by simp [gramR, hP, hPN]
  have hgP' : gramL (fun _ : Unit => P) = N := by simp [gramL, hP, hPN]
  refine ⟨⟨?_, ?_⟩, (hs.rsmul r).sum (LSym.herm hP), ?_, fun u => ?_⟩
  · rw [gramR_sum, gramR_rsmul, hr2, hgP, hN]; abel
  · rw [gramL_sum, gramL_rsmul, hr2, hgP', hs.gram_eq, hN]; abel
  · have e : Sum.elim (r • Z) (fun _ : Unit => P) - Sum.elim Z 0 = Sum.elim ((r - 1) • Z) fun _ : Unit => P := by
      ext (i | i) : 1
      · simp [sub_smul]
      · simp
    have h2 : lsq (fun _ : Unit => P) ≤ 1 - (1 - η) * lsq Z := by
      rw [lsq_eq_gramR, hgP, hN, map_sub, map_smul, smul_eq_mul, ← lsq_eq_gramR]; linarith [ntr_one_le (d := d)]
    rw [e, lsq_sum, lsq_rsmul]
    have h3 := lsq_nonneg Z
    have h4 := hB.lsq_le
    have h5 : (r - 1) ^ 2 * lsq Z = (2 - η - 2 * r) * lsq Z := by rw [show (r - 1) ^ 2 = 2 - η - 2 * r by nlinarith]
    rw [h5]; nlinarith
  · set L := lsq (lconj u Z - Z) with hL
    have hL0 : 0 ≤ L := lsq_nonneg _
    set R : Mat d := (u : Mat d) * P * (u : Mat d)ᴴ with hR
    have hRh : Rᴴ = R := by rw [hR]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP, Matrix.mul_assoc]
    have hRR : R * R = (u : Mat d) * N * (u : Mat d)ᴴ := by
      rw [hR, ← hPN]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
    have hRη : (R - ((√η : ℝ) : ℂ) • 1).PosSemidef := by
      have h2 := hPη.mul_mul_conjTranspose_same (u : Mat d)
      rwa [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, coe_mul_conjTranspose] at h2
    have h2 := msq_sqrt_sub_le hRh hP hRη hPη (Real.sqrt_nonneg η)
    have h3 : R * R - P * P = -((1 - η) • (gramR (lconj u Z) - gramR Z)) := by
      rw [hRR, hPN, hN, gramR_lconj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, coe_mul_conjTranspose, mul_smul_comm,
        smul_mul_assoc, smul_sub]; abel
    have h4 : msq (R * R - P * P) = (1 - η) ^ 2 * msq (gramR (lconj u Z) - gramR Z) := by
      rw [h3, ← lnorm_unit_sq, ← lnorm_unit_sq]
      rw [show (fun _ : Unit => -((1 - η) • (gramR (lconj u Z) - gramR Z)))
        = (-(1 - η)) • fun _ : Unit => gramR (lconj u Z) - gramR Z from funext fun _ => (neg_smul (1 - η) _).symm, lsq_rsmul, neg_sq]
    have h5 := mnorm_gramR_sub_le (hB.lconj u) hB
    rw [h4, mul_pow, Real.sq_sqrt h0.le] at h2
    have h6 : msq (R - P) ≤ (1 - η) ^ 2 * L / η := by
      rw [le_div_iff₀ h0]
      have h7 : (1 - η) ^ 2 * msq (gramR (lconj u Z) - gramR Z) ≤ (1 - η) ^ 2 * (4 * L) := by gcongr
      linarith
    have e : lconj u (Sum.elim (r • Z) fun _ : Unit => P) - (Sum.elim (r • Z) fun _ : Unit => P)
        = Sum.elim (r • (lconj u Z - Z)) fun _ : Unit => R - P := by
      ext (i | i) : 1
      · simp [lconj, smul_sub]
      · simp [lconj, hR]
    rw [e, lsq_sum, lsq_rsmul, hr2, lnorm_unit_sq]
    calc (1 - η) * L + msq (R - P) ≤ (1 - η) * L + (1 - η) ^ 2 * L / η := by linarith
      _ = (1 - η) * (η⁻¹ * L) := by field_simp; ring
      _ ≤ 1 * (η⁻¹ * L) := by gcongr; linarith
      _ = η⁻¹ * L := one_mul _

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## The set of the covariances -/

section

namespace HotelGroupNotHyperlinear.Proof

open Matrix

open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- covariances of symmetric full lists -/
def fullSet (d : ℕ) : Set (Matrix (Vx d) (Vx d) ℂ) :=
  {C | C.PosSemidef ∧ (∀ p q : Vx d, C q.swap p.swap = C p q) ∧
    (∀ a b, ∑ c, C (c, b) (c, a) = (1 : Mat d) a b) ∧
    ∀ a b, ∑ c, C (a, c) (b, c) = (1 : Mat d) a b}

/-- displacement by the conjugation with `u`, as a matrix -/
def dispMat (u : UMat d) : Matrix (Vx d) (Vx d) ℂ := Lm (u : Mat d) * Rm (u : Mat d)ᴴ - 1

/-- total squared displacement read off the covariance, plain norm -/
def enC (g : σ → UMat d) (C : Matrix (Vx d) (Vx d) ℂ) : ℝ := ∑ s, rcost (dispMat (g s)) C 0 0

/-- covariances of good lists -/
def covSet (g : σ → UMat d) (α : ℝ) : Set (Matrix (Vx d) (Vx d) ℂ) :=
  {C | C ∈ fullSet d ∧ enC g C ≤ d * α ^ 2}

theorem mem_fullSet {X : ι → Mat d} : cov X ∈ fullSet d ↔ LSym X ∧ Full X := by
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · change cov (ladj X) = cov X
      ext p q; rw [cov_ladj]; exact h1 p q
    · ext a b; rw [gramR_eq_cov]; exact h2 a b
    · ext a b; rw [gramL_eq_cov]; exact h3 a b
  · rintro ⟨h1, h2, h3⟩
    have h1' : cov (ladj X) = cov X := h1
    refine ⟨cov_posSemidef X, fun p q => ?_, fun a b => ?_, fun a b => ?_⟩
    · rw [← cov_ladj, h1']
    · rw [← gramR_eq_cov, h2]
    · rw [← gramL_eq_cov, h3]

theorem enC_cov (g : σ → UMat d) (X : ι → Mat d) : enC g (cov X) = d * esq g X := by
  rw [enC, esq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rcost, sub_zero, zero_mul, add_zero, ← fsq_mul_col, ← sum_fsq_eq, ← fsq_col]
  congr 1
  rw [dispMat, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Rm_mul_col, Lm_mul_col]
  ext p i
  simp only [Matrix.sub_apply, colMat_apply, Pi.sub_apply, lconj, Matrix.mul_assoc]

theorem good_iff {g : σ → UMat d} {α : ℝ} (hα : 0 ≤ α) {X : ι → Mat d} :
    Good g α X ↔ cov X ∈ covSet g α := by
  have key : energy g X ≤ α ↔ enC g (cov X) ≤ d * α ^ 2 := by
    rw [enC_cov, energy, Real.sqrt_le_left hα]
    constructor
    · exact fun h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
    · intro h
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        have : esq g X = 0 := by simp [esq, lsq, msq]
        rw [this]; positivity
      · exact le_of_mul_le_mul_left h (by exact_mod_cast hd)
  rw [covSet, Set.mem_setOf_eq, mem_fullSet, ← key]
  exact and_assoc.symm

section

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem exists_factor {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℂ}
    (hC : C.PosSemidef) : ∃ B : Matrix n n ℂ, C = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  exact ⟨B, hB⟩

end

theorem exists_cov {C : Matrix (Vx d) (Vx d) ℂ} (hC : C.PosSemidef) :
    ∃ X : Vx d → Mat d, cov X = C := by
  obtain ⟨B, hB⟩ := exists_factor hC
  refine ⟨fun i => Matrix.of fun a b => star (B i (a, b)), ?_⟩
  ext p q
  rw [hB]
  simp [cov, Matrix.mul_apply]

theorem fullSet_convex (d : ℕ) : Convex ℝ (fullSet d) := by
  rintro C ⟨h1, h2, h3, h4⟩ C' ⟨h1', h2', h3', h4'⟩ s t hs ht hst
  have hst' : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
  refine ⟨posSemidef_combo h1 h1' hs ht, fun p q => ?_, fun a b => ?_, fun a b => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, h2 p q, h2' p q]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h3 a b, h3' a b]
    rw [← add_mul, hst', one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h4 a b, h4' a b]
    rw [← add_mul, hst', one_mul]

theorem covSet_convex (g : σ → UMat d) (α : ℝ) : Convex ℝ (covSet g α) := by
  rintro C ⟨h1, h2⟩ C' ⟨h1', h2'⟩ s t hs ht hst
  refine ⟨fullSet_convex d h1 h1' hs ht hst, ?_⟩
  have h3 : enC g (s • C + t • C') = s * enC g C + t * enC g C' := by
    rw [enC, enC, enC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rcost_affine _ _ _ _ _ hst
  rw [h3]
  calc s * enC g C + t * enC g C' ≤ s * (d * α ^ 2) + t * (d * α ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hs) (mul_le_mul_of_nonneg_left h2' ht)
    _ = d * α ^ 2 := by rw [← add_mul, hst, one_mul]

theorem isClosed_posSemidef {n : Type*} [Fintype n] :
    IsClosed {C : Matrix n n ℂ | C.PosSemidef} := by
  have e : {C : Matrix n n ℂ | C.PosSemidef}
      = {C | Cᴴ = C} ∩ ⋂ x : n → ℂ, {C | 0 ≤ star x ⬝ᵥ (C *ᵥ x)} := by
    ext C
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact posSemidef_iff_dotProduct_mulVec
  rw [e]
  have h1 : IsClosed {C : Matrix n n ℂ | Cᴴ = C} :=
    isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  have h2 : ∀ x : n → ℂ, IsClosed {C : Matrix n n ℂ | 0 ≤ star x ⬝ᵥ (C *ᵥ x)} := fun x =>
    isClosed_le continuous_const (by fun_prop)
  exact h1.inter (isClosed_iInter h2)

theorem fullSet_closed (d : ℕ) : IsClosed (fullSet d) := by
  have hent : ∀ p q : Vx d, Continuous fun C : Matrix (Vx d) (Vx d) ℂ => C p q := fun p q =>
    continuous_id.matrix_elem p q
  have e : fullSet d = {C | C.PosSemidef} ∩ ((⋂ p : Vx d, ⋂ q : Vx d, {C | C q.swap p.swap = C p q}) ∩
      ((⋂ a, ⋂ b, {C | ∑ c, C (c, b) (c, a) = (1 : Mat d) a b}) ∩
        ⋂ a, ⋂ b, {C | ∑ c, C (a, c) (b, c) = (1 : Mat d) a b})) := by
    ext C
    simp only [fullSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine isClosed_posSemidef.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_eq (hent _ _) (hent _ _)
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_finsetSum _ fun c _ => hent _ _) continuous_const
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_finsetSum _ fun c _ => hent _ _) continuous_const

theorem fullSet_bounded {C : Matrix (Vx d) (Vx d) ℂ} (hC : C ∈ fullSet d) (p q : Vx d) :
    ‖C p q‖ ≤ d := by
  have hpos : C.PosSemidef := by obtain ⟨h1, -⟩ := hC; exact h1
  obtain ⟨X, rfl⟩ := exists_cov hpos
  have hfull := (mem_fullSet.1 hC).2
  have hent : ∀ i (r : Vx d), ‖X i r.1 r.2‖ ^ 2 ≤ fsq (X i) := fun i r =>
    (Finset.single_le_sum (f := fun b => ‖X i r.1 b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ r.2)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖X i a b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r.1))
  calc ‖cov X p q‖ ≤ ∑ i, ‖X i p.1 p.2 * star (X i q.1 q.2)‖ := norm_sum_le _ _
    _ ≤ ∑ i, fsq (X i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_star]
        nlinarith [hent i p, hent i q, sq_nonneg (‖X i p.1 p.2‖ - ‖X i q.1 q.2‖)]
    _ = d := hfull.sum_fsq

theorem covSet_compact (g : σ → UMat d) (α : ℝ) : IsCompact (covSet g α) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Vx d => Set.pi Set.univ fun _ : Vx d =>
      Metric.closedBall (0 : ℂ) (d : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hbox : @IsCompact (Matrix (Vx d) (Vx d) ℂ) _ (Set.pi Set.univ fun _ : Vx d =>
      Set.pi Set.univ fun _ : Vx d => Metric.closedBall (0 : ℂ) (d : ℝ)) := h1
  refine IsCompact.of_isClosed_subset hbox ?_ ?_
  · have hcont : Continuous fun C : Matrix (Vx d) (Vx d) ℂ => enC g C := by
      unfold enC
      exact continuous_finsetSum _ fun s _ => rcost_continuous _ _ _
    exact (fullSet_closed d).inter (isClosed_le hcont continuous_const)
  · intro C hC p _ q _
    obtain ⟨h2, -⟩ := hC
    exact mem_closedBall_zero_iff.2 (fullSet_bounded h2 p q)

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Honest weights -/

section

open Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The square of an inner product -/

/-- `|⟨u, r⟩|²`, where `⟨u, r⟩` is the average of the diagonal entries of `u* r`. -/
def hit (u r : Mat d) : ℝ := ‖trace (uᴴ * r) / (d : ℂ)‖ ^ 2

theorem hit_nonneg (u r : Mat d) : 0 ≤ hit u r := sq_nonneg _

theorem hit_rsmul (c : ℝ) (u r : Mat d) : hit (c • u) r = c ^ 2 * hit u r := by
  rw [hit, hit, conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_div_assoc, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]

theorem hit_mul_right (u v r : Mat d) : hit (u * v) r = hit u (r * vᴴ) := by
  rw [hit, hit, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

theorem hit_mul_left (u v r : Mat d) : hit (u * v) r = hit v (uᴴ * r) := by
  rw [hit, hit, conjTranspose_mul, Matrix.mul_assoc]

theorem msq_zero : msq (0 : Mat d) = 0 := by simp [msq]

theorem hit_zero_left (r : Mat d) : hit 0 r = 0 := by
  rw [hit, conjTranspose_zero, Matrix.zero_mul, trace_zero, zero_div, norm_zero, zero_pow two_ne_zero]

/-- The inner product as a sum over the coordinates. -/
theorem trace_eq (u r : Mat d) : trace (uᴴ * r) = ∑ p : Fin d × Fin d, star (u p.1 p.2) * r p.1 p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]

/-- The inequality of Cauchy and Schwarz. -/
theorem hit_le (u r : Mat d) : hit u r ≤ msq u * msq r := by
  have h1 : ‖trace (uᴴ * r)‖ ≤ ∑ p : Fin d × Fin d, ‖u p.1 p.2‖ * ‖r p.1 p.2‖ := by
    rw [trace_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => le_of_eq ?_)
    rw [norm_mul, norm_star]
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin d × Fin d => ‖u p.1 p.2‖) fun p => ‖r p.1 p.2‖)
  simp only [Fintype.sum_prod_type] at h2
  have h3 : hit u r = ‖trace (uᴴ * r)‖ ^ 2 / ((d : ℝ) * d) := by
    rw [hit, norm_div, div_pow, Complex.norm_natCast, sq (d : ℝ)]
  rw [h3, msq, msq, div_mul_div_comm]
  exact div_le_div_of_nonneg_right h2 (by positivity)

theorem msq_real_smul (c : ℝ) (x : Mat d) : msq (c • x) = c ^ 2 * msq x := by
  have h := lsq_rsmul c (fun _ : Unit => x)
  rw [lsq, lsq, Fintype.sum_unique, Fintype.sum_unique] at h
  exact h

/-! ### Honest weights -/

/-- The weights `w` are honest for the list `Z`. -/
def Honest (Z : ι → Mat d) (w : ι → ℝ) : Prop := ∀ r : Mat d, ∑ i, w i * hit (Z i) r ≤ msq r

theorem msq_conj' (u : UMat d) (r : Mat d) : msq ((u : Mat d)ᴴ * r * (u : Mat d)) = msq r := by
  have h := msq_conj u⁻¹ r
  rwa [coe_inv_eq, conjTranspose_conjTranspose] at h

theorem honest_lconj {Z : ι → Mat d} {w : ι → ℝ} (h : Honest Z w) (u : UMat d) : Honest (lconj u Z) w := fun r => by
  have e : ∀ i, hit (lconj u Z i) r = hit (Z i) ((u : Mat d)ᴴ * r * (u : Mat d)) := fun i => by
    show hit ((u : Mat d) * Z i * (u : Mat d)ᴴ) r = _
    rw [hit_mul_right, hit_mul_left, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [e]
  exact (h _).trans_eq (msq_conj' u r)

theorem honest_mulu {Z : ι → Mat d} {w : ι → ℝ} (h : Honest Z w) (u : UMat d) :
    Honest (fun i => Z i * (u : Mat d)) w := fun r => by
  simp only [hit_mul_right]
  refine (h _).trans_eq ?_
  have h1 := msq_mul_unitary r u⁻¹
  rwa [coe_inv_eq] at h1

/-- In a product with a bounded list on the right, the weights of the left factor stay honest. -/
theorem honest_lmul_left {X : ι → Mat d} {Y : κ → Mat d} {w : ι → ℝ} (h : Honest X w) (hY : Bdd Y) :
    Honest (lmul X Y) fun p => w p.1 := fun r => by
  calc ∑ p : ι × κ, w p.1 * hit (lmul X Y p) r = ∑ j, ∑ i, w i * hit (X i) (r * (Y j)ᴴ) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        show w i * hit (X i * Y j) r = _
        rw [hit_mul_right]
    _ ≤ ∑ j, msq (r * (Y j)ᴴ) := Finset.sum_le_sum fun j _ => h _
    _ = lsq fun j => r * ladj Y j := rfl
    _ ≤ msq r := lsq_mul_left_le r hY.ladj.2

/-- In a product with a bounded list on the left, the weights of the right factor stay honest. -/
theorem honest_lmul_right {X : ι → Mat d} {Y : κ → Mat d} {w : κ → ℝ} (h : Honest Y w) (hX : Bdd X) :
    Honest (lmul X Y) fun p => w p.2 := fun r => by
  calc ∑ p : ι × κ, w p.2 * hit (lmul X Y p) r = ∑ i, ∑ j, w j * hit (Y j) ((X i)ᴴ * r) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        show w j * hit (X i * Y j) r = _
        rw [hit_mul_left]
    _ ≤ ∑ i, msq ((X i)ᴴ * r) := Finset.sum_le_sum fun i _ => h _
    _ = lsq fun i => ladj X i * r := rfl
    _ ≤ msq r := lsq_mul_right_le r hX.ladj.1

/-- Averages keep honest weights. -/
theorem honest_convex_sum {γ : Type*} (s : Finset γ) (c : γ → ℝ) (hc : ∀ g ∈ s, 0 ≤ c g) (h1 : ∑ g ∈ s, c g = 1)
    {X : γ → ι → Mat d} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hX : ∀ g, Honest (X g) w) :
    Honest (∑ g ∈ s, c g • X g) w := fun r => by
  have e : ∀ i, hit ((∑ g ∈ s, c g • X g) i) r ≤ ∑ g ∈ s, c g * hit (X g i) r := fun i => by
    have e1 : trace (((∑ g ∈ s, c g • X g) i)ᴴ * r) / (d : ℂ)
        = ∑ g ∈ s, c g • (trace ((X g i)ᴴ * r) / (d : ℂ)) := by
      rw [Finset.sum_apply, conjTranspose_sum, Finset.sum_mul, trace_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Pi.smul_apply, conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_div_assoc]
    have e2 : ‖∑ g ∈ s, c g • (trace ((X g i)ᴴ * r) / (d : ℂ))‖
        ≤ ∑ g ∈ s, c g • ‖trace ((X g i)ᴴ * r) / (d : ℂ)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => le_of_eq ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc g hg), smul_eq_mul]
    have e3 := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le hc h1
      (p := fun g => ‖trace ((X g i)ᴴ * r) / (d : ℂ)‖) fun g _ => Set.mem_Ici.2 (norm_nonneg _)
    rw [hit, e1]
    exact (pow_le_pow_left₀ (norm_nonneg _) e2 2).trans e3
  calc ∑ i, w i * hit ((∑ g ∈ s, c g • X g) i) r ≤ ∑ i, w i * ∑ g ∈ s, c g * hit (X g i) r :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (hw i)
    _ = ∑ g ∈ s, c g * ∑ i, w i * hit (X g i) r := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ g ∈ s, c g * msq r := Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hX g r) (hc g hg)
    _ = msq r := by rw [← Finset.sum_mul, h1, one_mul]

/-- The averages `Λ_i` keep honest weights. -/
theorem honest_act {G : Type} [Group G] {ι : Type} [Fintype ι] {a : MonoidAlgebra ℝ G} (h : IsAvg a) (φ : G → UMat d)
    {Z : ι → Mat d} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hZ : Honest Z w) : Honest (act φ Z a) w := by
  obtain ⟨h1, h2⟩ := h.convex
  rw [act_apply]
  refine honest_convex_sum _ _ (fun g _ => h1 g) ?_ hw fun g => honest_lconj hZ _
  rw [MonoidAlgebra.lift_apply] at h2
  simpa [Finsupp.sum] using h2

end

end HotelGroupNotHyperlinear.Proof.Labels

end

/-! ## The game -/

section

open Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Labels

set_option linter.unusedSectionVars false

noncomputable section

variable {d M : ℕ} {σ ι κ : Type*} [Fintype σ] [Fintype ι] [Fintype κ]

/-! ### Labels -/

/-- What the label `b` gains against the label `a`: the higher label wins. -/
def win (a b : Fin (M + 1)) : ℝ := if a < b then 1 else if b < a then -1 else 0

theorem win_swap (a b : Fin (M + 1)) : win b a = -win a b := by
  unfold win
  rcases lt_trichotomy a b with h | h | h
  · rw [if_pos h, if_neg h.asymm, if_pos h]
  · subst h
    rw [if_neg (lt_irrefl a), if_neg (lt_irrefl a), neg_zero]
  · rw [if_pos h, if_neg h.asymm, if_pos h, neg_neg]

theorem abs_win_le (a b : Fin (M + 1)) : |win a b| ≤ 1 := by
  unfold win
  split_ifs <;> norm_num

section Pick

variable {Λ Λ' : Type*} [DecidableEq Λ] [DecidableEq Λ']

/-- The members with the label `a`; the other members are replaced by `0`. -/
def pick (l : ι → Λ) (a : Λ) (Z : ι → Mat d) (i : ι) : Mat d := if l i = a then Z i else 0

theorem pick_self {l : ι → Λ} {a : Λ} {Z : ι → Mat d} {i : ι} (h : l i = a) :
    pick l a Z i = Z i := if_pos h

theorem pick_ne {l : ι → Λ} {a : Λ} {Z : ι → Mat d} {i : ι} (h : l i ≠ a) :
    pick l a Z i = 0 := if_neg h

theorem ladj_pick (l : ι → Λ) (a : Λ) (Z : ι → Mat d) : ladj (pick l a Z) = pick l a (ladj Z) := by
  funext i
  by_cases h : l i = a
  · rw [pick_self h]
    show (pick l a Z i)ᴴ = (Z i)ᴴ
    rw [pick_self h]
  · rw [pick_ne h]
    show (pick l a Z i)ᴴ = 0
    rw [pick_ne h, conjTranspose_zero]

/-- A sum over the members of a list is a sum over the labels, and over the members with each label. -/
theorem sum_pick [Fintype Λ] (l : ι → Λ) (Z : ι → Mat d) {f : Mat d → ℝ} (h0 : f 0 = 0) (g : Λ → ℝ) :
    ∑ a, g a * ∑ i, f (pick l a Z i) = ∑ i, g (l i) * f (Z i) := by
  calc ∑ a, g a * ∑ i, f (pick l a Z i) = ∑ a, ∑ i, g a * f (pick l a Z i) :=
        Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    _ = ∑ i, ∑ a, g a * f (pick l a Z i) := Finset.sum_comm
    _ = ∑ i, g (l i) * f (Z i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (l i)]
        · rw [pick_self rfl]
        · intro a _ ha
          rw [pick_ne ha.symm, h0, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h

theorem sum_cov_pick [Fintype Λ] (l : ι → Λ) (Z : ι → Mat d) : ∑ a, cov (pick l a Z) = cov Z := by
  ext p q
  rw [Matrix.sum_apply]
  show ∑ a, ∑ i, pick l a Z i p.1 p.2 * star (pick l a Z i q.1 q.2) = ∑ i, Z i p.1 p.2 * star (Z i q.1 q.2)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (l i)]
  · rw [pick_self rfl]
  · intro a _ ha
    rw [pick_ne ha.symm, Matrix.zero_apply, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Pick

/-! ### Quiet lists -/

/-- With `u` the list contains also `u*`, equally often and with the same label. -/
def LabSym (l : ι → Fin (M + 1)) (Z : ι → Mat d) : Prop := ∀ a, LSym (pick l a Z)

theorem LabSym.lsym {l : ι → Fin (M + 1)} {Z : ι → Mat d} (h : LabSym l Z) : LSym Z := by
  have h1 : ∀ a, cov (pick l a (ladj Z)) = cov (pick l a Z) := fun a => by
    rw [← ladj_pick]
    exact h a
  show cov (ladj Z) = cov Z
  rw [← sum_cov_pick l (ladj Z), ← sum_cov_pick l Z]
  exact Finset.sum_congr rfl fun a _ => h1 a

/-- What `Z` gains on average against `X`: the pair `v ∈ X`, `u ∈ Z` is drawn with probability `|(σ u) v|²`, and the
higher label wins.  Here `s` is the matrix of `σ`. -/
def duel (s : UMat d) (l : ι → Fin (M + 1)) (X : ι → Mat d) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) : ℝ :=
  ∑ i, ∑ j, win (l i) (l' j) * msq (lconj s Z j * X i)

/-! ### Forms -/

/-- The covariances of the members with each label. -/
def forms (l : ι → Fin (M + 1)) (Z : ι → Mat d) : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ := fun a => cov (pick l a Z)

/-- The sum of `|⟨u, r⟩|²` over the members of a list, as a linear function of the covariance. -/
def hitC (r : Mat d) : Matrix (Vx d) (Vx d) ℂ →ₗ[ℝ] ℝ where
  toFun C := (∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * C p q * r q.1 q.2).re / (d : ℝ) ^ 2
  map_add' C C' := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re, add_div]
  map_smul' c C := by
    simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, Complex.smul_re, smul_eq_mul,
      mul_div_assoc, RingHom.id_apply]

theorem hitC_cov (Z : ι → Mat d) (r : Mat d) : hitC r (cov Z) = ∑ i, hit (Z i) r := by
  have e1 : ∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * cov Z p q * r q.1 q.2
      = ∑ i, star (∑ q : Vx d, star (Z i q.1 q.2) * r q.1 q.2) * ∑ q : Vx d, star (Z i q.1 q.2) * r q.1 q.2 := by
    calc ∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * cov Z p q * r q.1 q.2
        = ∑ p : Vx d, ∑ q : Vx d, ∑ i, star (r p.1 p.2) * (Z i p.1 p.2 * star (Z i q.1 q.2)) * r q.1 q.2 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have h : cov Z p q = ∑ i, Z i p.1 p.2 * star (Z i q.1 q.2) := rfl
          rw [h, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ p : Vx d, ∑ i, ∑ q : Vx d, star (r p.1 p.2) * (Z i p.1 p.2 * star (Z i q.1 q.2)) * r q.1 q.2 :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ i, ∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * (Z i p.1 p.2 * star (Z i q.1 q.2)) * r q.1 q.2 :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [star_mul', star_star]
          ring
  show (∑ p : Vx d, ∑ q : Vx d, star (r p.1 p.2) * cov Z p q * r q.1 q.2).re / (d : ℝ) ^ 2 = _
  rw [e1, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hit, trace_eq, norm_div, div_pow, Complex.norm_natCast, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The marginal `∑ u u*` as a linear function of the covariance. -/
def marg : Matrix (Vx d) (Vx d) ℂ →ₗ[ℝ] Mat d where
  toFun C := Matrix.of fun a b => ∑ c, C (a, c) (b, c)
  map_add' C C' := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' t C := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum, RingHom.id_apply]

theorem marg_cov (Z : ι → Mat d) : marg (cov Z) = gramL Z := by
  ext a b
  rw [gramL_eq_cov]
  rfl

/-- The average gain, computed from the forms `Q` of `X` and the forms `P` of `Z`. -/
def duelC (s : UMat d) (Q P : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) : ℝ :=
  ∑ a, ∑ b, win a b * ntr ((s : Mat d) * marg (P b) * (s : Mat d)ᴴ * marg (Q a))

theorem lsq_lmul (A : ι → Mat d) (B : κ → Mat d) : lsq (lmul A B) = ntr (gramR A * gramL B) := by
  rw [lsq_eq_gramL, gramL_lmul, map_sum, gramR, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ntr_mul_comm, Matrix.mul_assoc]

theorem duel_eq (s : UMat d) (l : ι → Fin (M + 1)) (X : ι → Mat d) {l' : κ → Fin (M + 1)} {Z : κ → Mat d}
    (hZ : LabSym l' Z) : duel s l X l' Z = duelC s (forms l X) (forms l' Z) := by
  have h1 : ∀ a b, ntr ((s : Mat d) * marg (forms l' Z b) * (s : Mat d)ᴴ * marg (forms l X a))
      = ∑ j, ∑ i, msq ((s : Mat d) * pick l' b Z j * (s : Mat d)ᴴ * pick l a X i) := fun a b => by
    have e1 : forms l' Z b = cov (pick l' b Z) := rfl
    have e2 : forms l X a = cov (pick l a X) := rfl
    rw [e1, e2, marg_cov, marg_cov, (hZ b).gram_eq, ← gramR_lconj, ← lsq_lmul, lsq, Fintype.sum_prod_type]
    rfl
  have h2 : ∀ a, ∑ b, win a b * ∑ j, ∑ i, msq ((s : Mat d) * pick l' b Z j * (s : Mat d)ᴴ * pick l a X i)
      = ∑ j, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i) := fun a =>
    sum_pick l' Z (f := fun z => ∑ i, msq ((s : Mat d) * z * (s : Mat d)ᴴ * pick l a X i))
      (Finset.sum_eq_zero fun i _ => by
        rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
        exact msq_zero) (win a)
  have h3 : ∀ j, ∑ a, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i)
      = ∑ i, win (l i) (l' j) * msq (lconj s Z j * X i) := fun j =>
    sum_pick l X (f := fun x => msq (lconj s Z j * x))
      (by
        show msq (lconj s Z j * 0) = 0
        rw [Matrix.mul_zero]
        exact msq_zero) fun a => win a (l' j)
  have h4 : duelC s (forms l X) (forms l' Z)
      = ∑ a, ∑ j, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i) := by
    unfold duelC
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h2 a]
    exact Finset.sum_congr rfl fun b _ => by rw [h1]
  calc duel s l X l' Z = ∑ j, ∑ i, win (l i) (l' j) * msq (lconj s Z j * X i) := Finset.sum_comm
    _ = ∑ j, ∑ a, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i) :=
        Finset.sum_congr rfl fun j _ => (h3 j).symm
    _ = ∑ a, ∑ j, win a (l' j) * ∑ i, msq (lconj s Z j * pick l a X i) := Finset.sum_comm
    _ = duelC s (forms l X) (forms l' Z) := h4.symm

/-- **The game is fair.** -/
theorem duelC_swap {s : UMat d} (hs : s * s = 1) (Q P : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) :
    duelC s P Q = -duelC s Q P := by
  have h1 : (s : Mat d)ᴴ = (s : Mat d) := by
    rw [← coe_inv_eq, inv_eq_of_mul_eq_one_left hs]
  have h2 : ∀ x y : Mat d, ntr ((s : Mat d) * x * (s : Mat d)ᴴ * y) = ntr ((s : Mat d) * y * (s : Mat d)ᴴ * x) := by
    intro x y
    rw [h1]
    calc ntr ((s : Mat d) * x * (s : Mat d) * y) = ntr ((s : Mat d) * x * ((s : Mat d) * y)) := by
          rw [Matrix.mul_assoc ((s : Mat d) * x)]
      _ = ntr ((s : Mat d) * y * ((s : Mat d) * x)) := ntr_mul_comm _ _
      _ = ntr ((s : Mat d) * y * (s : Mat d) * x) := by rw [Matrix.mul_assoc ((s : Mat d) * y)]
  unfold duelC
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [win_swap a b, h2 (marg (Q a)) (marg (P b))]
  ring

/-- The average gain is linear in the forms of each player. -/
def duelL (s : UMat d) : (Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) →ₗ[ℝ] (Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (duelC s)
    (fun Q Q' P => by
      simp only [duelC, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib])
    (fun c Q P => by
      simp only [duelC, Pi.smul_apply, map_smul, Matrix.mul_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
    (fun Q P P' => by
      simp only [duelC, Pi.add_apply, map_add, Matrix.add_mul, mul_add, Finset.sum_add_distrib])
    (fun c Q P => by
      simp only [duelC, Pi.smul_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

/-! ### The set of the forms of quiet lists -/

/-- All nonnegative forms are the forms of a list. -/
theorem exists_forms {Q : Fin (M + 1) → Matrix (Vx d) (Vx d) ℂ} (hQ : ∀ a, (Q a).PosSemidef) :
    ∃ Z : Fin (M + 1) × Vx d → Mat d, forms Prod.fst Z = Q := by
  choose X hX using fun a => exists_cov (hQ a)
  refine ⟨fun p => X p.1 p.2, funext fun a => ?_⟩
  rw [← hX a]
  ext p q
  show ∑ r : Fin (M + 1) × Vx d, pick Prod.fst a (fun p => X p.1 p.2) r p.1 p.2
      * star (pick Prod.fst a (fun p => X p.1 p.2) r q.1 q.2) = ∑ i, X a i p.1 p.2 * star (X a i q.1 q.2)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e : pick Prod.fst a (fun p : Fin (M + 1) × Vx d => X p.1 p.2) (a, i) = X a i :=
      pick_self (l := Prod.fst) (i := (a, i)) rfl
    rw [e]
  · intro b _ hb
    refine Finset.sum_eq_zero fun i _ => ?_
    have e : pick Prod.fst a (fun p : Fin (M + 1) × Vx d => X p.1 p.2) (b, i) = 0 :=
      pick_ne (l := Prod.fst) (i := (b, i)) hb
    rw [e, Matrix.zero_apply, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

end HotelGroupNotHyperlinear.Proof.Labels

end

/-! ## The average gain -/

section

open Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d M : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### One higher than the best of six -/

/-- One label higher, but at most the highest label. -/
def up (a : Fin (M + 1)) : Fin (M + 1) := ⟨min M ((a : ℕ) + 1), by omega⟩

theorem lt_up {a b : Fin (M + 1)} (h : a ≤ b) (ha : a ≠ Fin.last M) : a < up b := by
  have h1 : (a : ℕ) ≤ (b : ℕ) := h
  have h2 : (a : ℕ) ≠ M := fun e => ha (Fin.ext e)
  have h3 := a.isLt
  show (a : ℕ) < min M ((b : ℕ) + 1)
  omega

/-- What `Z` gains on average against `X`, if the pair `v ∈ X`, `u ∈ Z` is drawn with probability `|u v|²`. -/
def gain (l : ι → Fin (M + 1)) (X : ι → Mat d) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) : ℝ :=
  ∑ i, ∑ j, win (l i) (l' j) * msq (Z j * X i)

theorem duel_eq_gain (s : UMat d) (l : ι → Fin (M + 1)) (X : ι → Mat d) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) :
    duel s l X l' Z = gain l X l' (lconj s Z) := rfl

/-! ### Full lists and honest lists -/

theorem lsq_full (hd : 0 < d) {Z : ι → Mat d} (h : Full Z) : lsq Z = 1 := by
  rw [lsq_eq_gramR, h.1, ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re,
    div_self (Nat.cast_ne_zero.2 hd.ne')]

theorem sum_msq_full {X : κ → Mat d} (hX : gramR X = 1) (m : Mat d) : ∑ p, msq (X p * m) = msq m := by
  have h := lsq_mul_right m X
  rw [hX, Matrix.mul_one, ← msq_eq_ntr] at h
  exact h

theorem msq_single (a b : Fin d) : msq (Matrix.single a b (1 : ℂ)) = 1 / d := by
  have h1 : ∑ j, ‖Matrix.single a b (1 : ℂ) a j‖ ^ 2 = 1 := by
    have h2 : ∀ j ∈ Finset.univ, j ≠ b → ‖Matrix.single a b (1 : ℂ) a j‖ ^ 2 = 0 := fun j _ hj => by
      rw [Matrix.single_apply, if_neg (show ¬(a = a ∧ b = j) from fun h => hj h.2.symm), norm_zero,
        zero_pow two_ne_zero]
    rw [Finset.sum_eq_single b h2 fun h => absurd (Finset.mem_univ _) h, Matrix.single_apply,
      if_pos (show a = a ∧ b = b from ⟨rfl, rfl⟩), norm_one, one_pow]
  have h3 : ∀ i ∈ Finset.univ, i ≠ a → ∑ j, ‖Matrix.single a b (1 : ℂ) i j‖ ^ 2 = 0 := fun i _ hi =>
    Finset.sum_eq_zero fun j _ => by
      rw [Matrix.single_apply, if_neg (show ¬(a = i ∧ b = j) from fun h => hi h.1.symm), norm_zero,
        zero_pow two_ne_zero]
  rw [msq, Finset.sum_eq_single a h3 fun h => absurd (Finset.mem_univ _) h, h1]

theorem hit_single (u : Mat d) (a b : Fin d) : hit u (Matrix.single a b (1 : ℂ)) = ‖u a b‖ ^ 2 / (d : ℝ) ^ 2 := by
  have h1 : ∀ p ∈ Finset.univ, p ≠ (a, b) → star (u p.1 p.2) * Matrix.single a b (1 : ℂ) p.1 p.2 = 0 := fun p _ hp => by
    rw [Matrix.single_apply, if_neg (show ¬(a = p.1 ∧ b = p.2) from fun h => hp (Prod.ext h.1.symm h.2.symm)),
      mul_zero]
  have h2 : ∑ p : Fin d × Fin d, star (u p.1 p.2) * Matrix.single a b (1 : ℂ) p.1 p.2 = star (u a b) := by
    rw [Finset.sum_eq_single (a, b) h1 fun h => absurd (Finset.mem_univ _) h, Matrix.single_apply,
      if_pos (show a = (a, b).1 ∧ b = (a, b).2 from ⟨rfl, rfl⟩), mul_one]
  rw [hit, trace_eq, h2, norm_div, div_pow, norm_star, Complex.norm_natCast]

/-- The inequality of an honest list, added up over an orthogonal basis of matrices. -/
theorem sum_weight_le (hd : 0 < d) {Z : ι → Mat d} {w : ι → ℝ} (h : Honest Z w) :
    ∑ i, w i * msq (Z i) ≤ (d : ℝ) ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h1 : ∀ a b : Fin d, ∑ i, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) ≤ 1 / d := fun a b => by
    have h2 := h (Matrix.single a b 1)
    rw [msq_single] at h2
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h2
    rw [hit_single]
  have h3 : ∑ a : Fin d, ∑ b : Fin d, ∑ i, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) = (∑ i, w i * msq (Z i)) / d := by
    calc ∑ a : Fin d, ∑ b : Fin d, ∑ i, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2)
        = ∑ a : Fin d, ∑ i, ∑ b : Fin d, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ a : Fin d, ∑ b : Fin d, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) := Finset.sum_comm
      _ = ∑ i, w i * msq (Z i) / d := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← Finset.mul_sum, ← Finset.sum_div]
          rw [msq]
          ring
      _ = (∑ i, w i * msq (Z i)) / d := (Finset.sum_div _ _ _).symm
  have h4 : ∑ a : Fin d, ∑ b : Fin d, ∑ i, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) ≤ ∑ _a : Fin d, ∑ _b : Fin d, 1 / (d : ℝ) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
  have h5 : ∑ _a : Fin d, ∑ _b : Fin d, 1 / (d : ℝ) = d := by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      mul_one_div_cancel hd'.ne', mul_one]
  rw [h3, h5, div_le_iff₀ hd'] at h4
  rw [sq]
  exact h4

end

end HotelGroupNotHyperlinear.Proof.Labels

end

/-! ## The two parts for a check -/

section

open Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### One check -/

/-- The sign of an answer: `-1` for `true`, and `1` for `false`. -/
def sign (θ : Bool) : ℝ := if θ then -1 else 1

theorem sign_sq (θ : Bool) : sign θ ^ 2 = 1 := by cases θ <;> norm_num [sign]

/-- The part of `m` that the check `w` turns into its negative (`θ = true`) or leaves alone (`θ = false`). -/
def half (θ : Bool) (w : UMat d) : Mat d →ₗ[ℂ] Mat d where
  toFun m := (1 / 2 : ℝ) • (m + sign θ • ((w : Mat d) * m * (w : Mat d)ᴴ))
  map_add' m n := by
    show (1 / 2 : ℝ) • (m + n + sign θ • ((w : Mat d) * (m + n) * (w : Mat d)ᴴ))
      = (1 / 2 : ℝ) • (m + sign θ • ((w : Mat d) * m * (w : Mat d)ᴴ))
        + (1 / 2 : ℝ) • (n + sign θ • ((w : Mat d) * n * (w : Mat d)ᴴ))
    rw [Matrix.mul_add, Matrix.add_mul]
    module
  map_smul' c m := by
    show (1 / 2 : ℝ) • (c • m + sign θ • ((w : Mat d) * (c • m) * (w : Mat d)ᴴ))
      = c • ((1 / 2 : ℝ) • (m + sign θ • ((w : Mat d) * m * (w : Mat d)ᴴ)))
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm (sign θ) c, ← smul_add, smul_comm (1 / 2 : ℝ) c]

theorem half_apply (θ : Bool) (w : UMat d) (m : Mat d) :
    half θ w m = (1 / 2 : ℝ) • (m + sign θ • ((w : Mat d) * m * (w : Mat d)ᴴ)) := rfl

theorem half_list (θ : Bool) (w : UMat d) (Z : ι → Mat d) :
    (fun i => half θ w (Z i)) = (1 / 2 : ℝ) • (Z + sign θ • lconj w Z) := rfl

/-- The two parts are perpendicular, and their squares add up. -/
theorem msq_half (w : UMat d) (r : Mat d) : msq (half true w r) + msq (half false w r) = msq r := by
  obtain ⟨n, hn⟩ : ∃ n, n = (w : Mat d) * r * (w : Mat d)ᴴ := ⟨_, rfl⟩
  have h1 : msq n = msq r := by rw [hn, msq_conj]
  have h2 : msq (r - n) + msq (r + n) = 2 * msq r + 2 * msq n := by
    rw [msq_eq_fsq, msq_eq_fsq, msq_eq_fsq, msq_eq_fsq, fsq_add, fsq_sub]
    ring
  have h3 : half true w r = (1 / 2 : ℝ) • (r - n) := by
    rw [half_apply, ← hn, sign, if_pos rfl, neg_one_smul, sub_eq_add_neg]
  have h4 : half false w r = (1 / 2 : ℝ) • (r + n) := by
    rw [half_apply, ← hn, sign, if_neg Bool.false_ne_true, one_smul]
  rw [h3, h4, msq_real_smul, msq_real_smul]
  linarith

theorem hit_half (θ : Bool) {w : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) (m r : Mat d) :
    hit (half θ w m) r = hit m (half θ w r) := by
  have e1 : trace (((w : Mat d) * m * (w : Mat d)ᴴ)ᴴ * r) = trace (mᴴ * ((w : Mat d) * r * (w : Mat d)ᴴ)) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hw]
    calc trace ((w : Mat d) * (mᴴ * (w : Mat d)) * r) = trace ((w : Mat d) * (mᴴ * (w : Mat d) * r)) := by
          rw [Matrix.mul_assoc]
      _ = trace (mᴴ * (w : Mat d) * r * (w : Mat d)) := trace_mul_comm _ _
      _ = trace (mᴴ * ((w : Mat d) * r * (w : Mat d))) := by simp only [Matrix.mul_assoc]
  have e2 : trace ((half θ w m)ᴴ * r) = trace (mᴴ * half θ w r) := by
    rw [half_apply, half_apply, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, trace_smul,
      trace_smul, trace_add, trace_add, trace_smul, trace_smul, e1]
  rw [hit, hit, e2]

theorem half_star (θ : Bool) (w : UMat d) (m : Mat d) : (half θ w m)ᴴ = half θ w mᴴ := by
  have e : ((w : Mat d) * m * (w : Mat d)ᴴ)ᴴ = (w : Mat d) * mᴴ * (w : Mat d)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [half_apply, half_apply, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_smul, star_trivial, e]

theorem bdd_half (θ : Bool) (w : UMat d) {Z : ι → Mat d} (hZ : Bdd Z) : Bdd fun i => half θ w (Z i) := by
  have h1 : Bdd (sign θ • lconj w Z) := by
    have h := hZ.lconj w
    exact ⟨by rw [gramR_rsmul, sign_sq, one_smul]; exact h.1, by rw [gramL_rsmul, sign_sq, one_smul]; exact h.2⟩
  have h2 := Bdd.convex_sum (Finset.univ : Finset Bool) (fun _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
    (by rw [Fintype.sum_bool]; norm_num) (X := fun b => if b then Z else sign θ • lconj w Z) (fun b => by
      cases b
      · rw [if_neg Bool.false_ne_true]
        exact h1
      · rw [if_pos rfl]
        exact hZ)
  have h3 : (1 / 2 : ℝ) • (Z + sign θ • lconj w Z)
      = ∑ b : Bool, (1 / 2 : ℝ) • (if b then Z else sign θ • lconj w Z) := by
    rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, ← smul_add]
  rw [half_list, h3]
  exact h2

end

end HotelGroupNotHyperlinear.Proof.Labels

end

/-! ## Filling up -/

section

open Matrix

open scoped ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem lnorm_full (hd : d ≠ 0) {Z : ι → Mat d} (h : Full Z) : lnorm Z = 1 := by
  have h1 : lsq Z = 1 := by
    rw [lsq_eq_gramR, h.1, ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re]
    exact div_self (Nat.cast_ne_zero.2 hd)
  rw [lnorm, h1, Real.sqrt_one]

/-! ### The square root -/

open Classical in
/-- The positive square root of `1 - (1 - η) M`. -/
def root (η : ℝ) (M : Mat d) : Mat d :=
  if h : ∃ P : Mat d, Pᴴ = P ∧ P * P = 1 - (1 - η) • M ∧ (P - ((√η : ℝ) : ℂ) • 1).PosSemidef then h.choose else 0

theorem root_spec {Z : ι → Mat d} (hB : Bdd Z) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (root η (gramR Z))ᴴ = root η (gramR Z) ∧ root η (gramR Z) * root η (gramR Z) = 1 - (1 - η) • gramR Z ∧
      (root η (gramR Z) - ((√η : ℝ) : ℂ) • 1).PosSemidef := by
  have h := exists_root hB h0 h1
  have e : root η (gramR Z) = h.choose := by rw [root, dif_pos h]
  rw [e]
  exact h.choose_spec

/-! ### The full list -/

/-- **Filling up.** -/
def fill (η : ℝ) (Z : ι → Mat d) : ι ⊕ Unit → Mat d := Sum.elim (√(1 - η) • Z) fun _ => root η (gramR Z)

variable {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1)

include h0 h1

theorem full_fill {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) : Full (fill η Z) := by
  obtain ⟨a1, a2, a3⟩ := root_spec hB h0.le h1
  exact (completion_spec hB hs h0 h1 a1 a2 a3).1

/-- Filling up costs at most a factor `1 / η` in the energy. -/
theorem esq_fill_le {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) {S : Type*} [Fintype S] (u : S → UMat d) :
    esq u (fill η Z) ≤ η⁻¹ * esq u Z := by
  obtain ⟨a1, a2, a3⟩ := root_spec hB h0.le h1
  have h := (completion_spec hB hs h0 h1 a1 a2 a3).2.2.2
  calc esq u (fill η Z) ≤ ∑ t, η⁻¹ * lsq (lconj (u t) Z - Z) := Finset.sum_le_sum fun t _ => h (u t)
    _ = η⁻¹ * esq u Z := by rw [← Finset.mul_sum, esq]

end

end HotelGroupNotHyperlinear.Proof.Hotel

end

/-! ## The gain after small changes -/

section

open Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d M : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Symmetric lists -/

section Fine

variable {Λ : Type*} [DecidableEq Λ]

theorem pick_map (l : ι → Λ) (c : Λ) {f : Mat d → Mat d} (h0 : f 0 = 0) (Z : ι → Mat d) :
    pick l c (fun i => f (Z i)) = fun i => f (pick l c Z i) := by
  funext i
  by_cases h : l i = c
  · rw [pick_self h, pick_self h]
  · rw [pick_ne h, pick_ne h, h0]

end Fine

theorem LabSym.lconj {l : ι → Fin (M + 1)} {Z : ι → Mat d} (h : LabSym l Z) (u : UMat d) : LabSym l (lconj u Z) := by
  intro a
  have h0 : (u : Mat d) * 0 * (u : Mat d)ᴴ = 0 := by rw [Matrix.mul_zero, Matrix.zero_mul]
  have e : pick l a (Proof.lconj u Z) = Proof.lconj u (pick l a Z) :=
    pick_map l a (f := fun m => (u : Mat d) * m * (u : Mat d)ᴴ) h0 Z
  rw [e]
  exact LSym.lconj (h a) u

/-! ### Filling up -/

theorem sum_unit (f : Unit → ℝ) : ∑ i, f i = f () := Fintype.sum_unique f

/-- The labels of the filled list: the new matrix gets the lowest label. -/
def fillLab (l : ι → Fin (M + 1)) : ι ⊕ Unit → Fin (M + 1) := Sum.elim l fun _ => 0

/-- The length of the new matrix. -/
theorem msq_root (hd : 0 < d) {Z : ι → Mat d} (hB : Bdd Z) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    msq (root η (gramR Z)) = 1 - (1 - η) * lsq Z := by
  obtain ⟨a1, a2, -⟩ := root_spec hB h0 h1
  have e1 : ntr (1 : Mat d) = 1 := by
    rw [ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re, div_self (Nat.cast_ne_zero.2 hd.ne')]
  rw [msq_eq_ntr, a1, a2, map_sub, map_smul, e1, ← lsq_eq_gramR, smul_eq_mul]

/-! ### The average gain -/

theorem abs_msq_sub_le (x y : Mat d) : |msq x - msq y| ≤ mnorm (x - y) * mnorm x + mnorm (x - y) * mnorm y := by
  have h1 : mnorm x ≤ mnorm y + mnorm (x - y) := by
    have h := mnorm_add_le y (x - y)
    rwa [add_sub_cancel] at h
  have h2 : mnorm y ≤ mnorm x + mnorm (x - y) := by
    have h := mnorm_add_le x (y - x)
    rwa [add_sub_cancel, mnorm_sub_rev y x] at h
  have h3 : |mnorm x - mnorm y| ≤ mnorm (x - y) := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : msq x - msq y = (mnorm x - mnorm y) * (mnorm x + mnorm y) := by
    rw [← mnorm_sq x, ← mnorm_sq y]
    ring
  have h5 : 0 ≤ mnorm x + mnorm y := add_nonneg (mnorm_nonneg x) (mnorm_nonneg y)
  rw [h4, abs_mul, abs_of_nonneg h5, ← mul_add]
  exact mul_le_mul_of_nonneg_right h3 h5

/-- The inequality of Cauchy and Schwarz, for the squares of two lists that are close to each other. -/
theorem sum_abs_msq_sub_le (P Q : κ → Mat d) :
    ∑ k, |msq (P k) - msq (Q k)| ≤ lnorm (P - Q) * (lnorm P + lnorm Q) := by
  have h1 : ∀ Z : κ → Mat d, √(∑ k, mnorm (Z k) ^ 2) = lnorm Z := fun Z => by
    rw [lnorm, lsq]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mnorm_sq (Z k)
  have h2 : ∀ Z : κ → Mat d, ∑ k, mnorm (P k - Q k) * mnorm (Z k) ≤ lnorm (P - Q) * lnorm Z := fun Z => by
    rw [← h1 (P - Q), ← h1 Z]
    exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => mnorm (P k - Q k)) fun k => mnorm (Z k)
  calc ∑ k, |msq (P k) - msq (Q k)|
      ≤ ∑ k, (mnorm (P k - Q k) * mnorm (P k) + mnorm (P k - Q k) * mnorm (Q k)) :=
        Finset.sum_le_sum fun k _ => abs_msq_sub_le _ _
    _ ≤ lnorm (P - Q) * (lnorm P + lnorm Q) := by
        rw [Finset.sum_add_distrib, mul_add]
        exact add_le_add (h2 P) (h2 Q)

theorem lnorm_lmul_full (Z : κ → Mat d) {X : ι → Mat d} (hX : Full X) : lnorm (lmul Z X) = lnorm Z := by
  rw [lnorm, lsq_lmul, hX.2, Matrix.mul_one, ← lsq_eq_gramR, lnorm]

/-- If the list `Z` changes a little and keeps its labels, the average gain changes little, however long the lists are. -/
theorem gain_sub_le (l : ι → Fin (M + 1)) {X : ι → Mat d} (hX : Full X) (l' : κ → Fin (M + 1)) (Z Z' : κ → Mat d) :
    gain l X l' Z' - gain l X l' Z ≤ lnorm (Z - Z') * (lnorm Z + lnorm Z') := by
  have e : ∀ W : κ → Mat d, gain l X l' W = ∑ p : κ × ι, win (l p.2) (l' p.1) * msq (lmul W X p) := fun W => by
    rw [gain, Finset.sum_comm, Fintype.sum_prod_type]
    rfl
  have e2 : lmul Z X - lmul Z' X = lmul (Z - Z') X := by
    funext p
    show Z p.1 * X p.2 - Z' p.1 * X p.2 = (Z p.1 - Z' p.1) * X p.2
    rw [Matrix.sub_mul]
  have h1 := sum_abs_msq_sub_le (lmul Z X) (lmul Z' X)
  rw [e2, lnorm_lmul_full _ hX, lnorm_lmul_full _ hX, lnorm_lmul_full _ hX] at h1
  refine le_trans ?_ h1
  rw [e, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_sub]
  calc win (l p.2) (l' p.1) * (msq (lmul Z' X p) - msq (lmul Z X p))
      ≤ |win (l p.2) (l' p.1) * (msq (lmul Z' X p) - msq (lmul Z X p))| := le_abs_self _
    _ = |win (l p.2) (l' p.1)| * |msq (lmul Z X p) - msq (lmul Z' X p)| := by rw [abs_mul, abs_sub_comm (msq _)]
    _ ≤ |msq (lmul Z X p) - msq (lmul Z' X p)| := mul_le_of_le_one_left (abs_nonneg _) (abs_win_le _ _)

/-- What the filled list gains, against what the list itself gains. -/
theorem le_gain_fill (l : ι → Fin (M + 1)) {X : ι → Mat d} (hX : Full X) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) {η : ℝ}
    (h1 : η ≤ 1) (u : UMat d) : (1 - η) * gain l X l' (lconj u Z) - msq (root η (gramR Z))
      ≤ gain l X (fillLab l') (lconj u (fill η Z)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = (u : Mat d) * root η (gramR Z) * (u : Mat d)ᴴ := ⟨_, rfl⟩
  have h2 : ∀ i, ∑ j, win (l i) (fillLab l' j) * msq (lconj u (fill η Z) j * X i)
      = (1 - η) * ∑ j, win (l i) (l' j) * msq (lconj u Z j * X i) + win (l i) 0 * msq (y * X i) := fun i => by
    rw [Fintype.sum_sum_type, sum_unit, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have e : lconj u (fill η Z) (Sum.inl j) * X i = √(1 - η) • (lconj u Z j * X i) := by
        show (u : Mat d) * (√(1 - η) • Z j) * (u : Mat d)ᴴ * X i = √(1 - η) • ((u : Mat d) * Z j * (u : Mat d)ᴴ * X i)
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
      rw [e, msq_real_smul, Real.sq_sqrt (by linarith)]
      show win (l i) (l' j) * ((1 - η) * msq (lconj u Z j * X i)) = _
      ring
    · rw [hy]
      rfl
  have h3 : ∑ i, msq (y * X i) = msq y := by
    have h := lsq_mul_left y X
    rw [hX.2, Matrix.mul_one, ← msq_eq_ntr'] at h
    exact h
  have h4 : msq y = msq (root η (gramR Z)) := by rw [hy, msq_conj]
  have h5 : -msq y ≤ ∑ i, win (l i) 0 * msq (y * X i) := by
    rw [← h3, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right (abs_le.1 (abs_win_le (l i) 0)).1 (msq_nonneg (y * X i))
    linarith
  have h6 : gain l X (fillLab l') (lconj u (fill η Z))
      = (1 - η) * gain l X l' (lconj u Z) + ∑ i, win (l i) 0 * msq (y * X i) := by
    calc gain l X (fillLab l') (lconj u (fill η Z))
        = ∑ i, ((1 - η) * ∑ j, win (l i) (l' j) * msq (lconj u Z j * X i) + win (l i) 0 * msq (y * X i)) :=
          Finset.sum_congr rfl fun i _ => h2 i
      _ = (1 - η) * gain l X l' (lconj u Z) + ∑ i, win (l i) 0 * msq (y * X i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
  rw [h6, ← h4]
  linarith

variable {τ : Type*} [Fintype τ]

/-- `|(p u) v| = |u (p v)|` if `p` is a swap. -/
theorem gain_move (l : ι → Fin (M + 1)) (X : ι → Mat d) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) {r : UMat d}
    (hr : r * r = 1) : gain l X l' (lconj r Z) = gain l (lconj r X) l' Z := by
  have h1 : (r : Mat d) * (r : Mat d) = 1 := congrArg Subtype.val hr
  have h2 : (r : Mat d)ᴴ = (r : Mat d) := by
    rw [← coe_inv_eq, inv_eq_of_mul_eq_one_left hr]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : lconj r Z j * X i = (r : Mat d) * (Z j * lconj r X i) * (r : Mat d)ᴴ := by
    show (r : Mat d) * Z j * (r : Mat d)ᴴ * X i = (r : Mat d) * (Z j * ((r : Mat d) * X i * (r : Mat d)ᴴ)) * (r : Mat d)ᴴ
    rw [h2]
    calc (r : Mat d) * Z j * (r : Mat d) * X i = (r : Mat d) * Z j * (r : Mat d) * X i * ((r : Mat d) * (r : Mat d)) := by
          rw [h1, Matrix.mul_one]
      _ = (r : Mat d) * (Z j * ((r : Mat d) * X i * (r : Mat d))) * (r : Mat d) := by simp only [Matrix.mul_assoc]
  rw [e, msq_conj]

end

end HotelGroupNotHyperlinear.Proof.Labels

end
