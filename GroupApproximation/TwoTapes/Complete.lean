import GroupApproximation.TwoTapes.Energy
import Mathlib.Analysis.Matrix.PosDef

/-!
# Restoring the lost mass

A symmetric bounded list `Z` with `|Z|` close to `1` is completed to a symmetric full list by scaling it by `r = √(1-η)` and adding one Hermitian entry,
the positive square root of `1 - r² ∑ zᵢ* zᵢ`.  This entry moves little under conjugation because the square root is Lipschitz above `η`.
-/

open scoped ComplexOrder Matrix
open Matrix

namespace GroupApproximation.TwoTapes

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

/-- Completion of a symmetric bounded list to a symmetric full one. -/
theorem exists_completion {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    ∃ P : Mat d, Full (Sum.elim (√(1 - η) • Z) fun _ : Unit => P) ∧ LSym (Sum.elim (√(1 - η) • Z) fun _ : Unit => P)
      ∧ lsq (Sum.elim (√(1 - η) • Z) (fun _ : Unit => P) - Sum.elim Z 0) ≤ 1 - lsq Z + 2 * η
      ∧ ∀ u : UMat d, lsq (lconj u (Sum.elim (√(1 - η) • Z) fun _ : Unit => P) - Sum.elim (√(1 - η) • Z) fun _ : Unit => P)
          ≤ η⁻¹ * lsq (lconj u Z - Z) := by
  obtain ⟨P, hP, hPM, hPη⟩ := exists_root hB h0.le h1
  exact ⟨P, completion_spec hB hs h0 h1 hP hPM hPη⟩

end

end GroupApproximation.TwoTapes
