import GroupApproximation.TwoTapes.Mix

/-!
# Energies and good lists

For a finite family `u` of unitaries, `energy u Z` is the root of the sum of the squared displacements `|uₛ Z uₛ* - Z|²`.
It is subadditive on products of bounded lists and averages in squares over mixtures, so no estimate sees the number of entries.
-/

open scoped ComplexOrder Matrix
open Matrix

namespace GroupApproximation.TwoTapes

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {σ ι κ : Type*} [Fintype σ] [Fintype ι] [Fintype κ]

/-- Squared energy of a list. -/
def esq (u : σ → UMat d) (Z : ι → Mat d) : ℝ := ∑ s, lsq (lconj (u s) Z - Z)
/-- Energy of a list. -/
def energy (u : σ → UMat d) (Z : ι → Mat d) : ℝ := √(esq u Z)
/-- The list of all displacements. -/
def edisp (u : σ → UMat d) (Z : ι → Mat d) : σ × ι → Mat d := lcat fun s => lconj (u s) Z - Z

/-- Symmetric full lists of energy at most `α`. -/
def Good (u : σ → UMat d) (α : ℝ) (Z : ι → Mat d) : Prop := LSym Z ∧ Full Z ∧ energy u Z ≤ α

/-- The test list `D = mix(Y, Y², Y³, Y Q Y)`. -/
def testList (Y : ι → Mat d) (B : UMat d) :
    ι ⊕ (ι × ι) ⊕ ((ι × ι) × ι) ⊕ ((ι × (Unit ⊕ Unit)) × ι) → Mat d :=
  lmix4 Y (lmul Y Y) (lmul (lmul Y Y) Y) (lmul (lmul Y (pairQ B)) Y)

theorem esq_eq (u : σ → UMat d) (Z : ι → Mat d) : esq u Z = lsq (edisp u Z) := (lsq_lcat _).symm
theorem energy_eq (u : σ → UMat d) (Z : ι → Mat d) : energy u Z = lnorm (edisp u Z) := by
  rw [energy, esq_eq, lnorm]
theorem esq_nonneg (u : σ → UMat d) (Z : ι → Mat d) : 0 ≤ esq u Z := Finset.sum_nonneg fun _ _ => lsq_nonneg _
theorem energy_nonneg (u : σ → UMat d) (Z : ι → Mat d) : 0 ≤ energy u Z := Real.sqrt_nonneg _
theorem energy_sq (u : σ → UMat d) (Z : ι → Mat d) : energy u Z ^ 2 = esq u Z := Real.sq_sqrt (esq_nonneg u Z)

theorem edisp_sub (u : σ → UMat d) (X Y : ι → Mat d) : edisp u X - edisp u Y = edisp u (X - Y) := by
  ext p : 1; simp only [edisp, lcat, Pi.sub_apply, lconj_sub]; abel

theorem lnorm_disp_le (u : UMat d) (X : ι → Mat d) : lnorm (lconj u X - X) ≤ 2 * lnorm X := by
  have := lnorm_add_le (lconj u X) (-X)
  rw [lnorm_neg, lnorm_lconj, ← sub_eq_add_neg] at this; linarith

/-- Energy is Lipschitz, with a constant depending only on the number of generators. -/
theorem energy_le_add (u : σ → UMat d) (X Y : ι → Mat d) :
    energy u X ≤ energy u Y + 2 * Fintype.card σ * lnorm (X - Y) := by
  have h1 : energy u X ≤ energy u Y + energy u (X - Y) := by
    simp only [energy_eq, ← edisp_sub]; exact lnorm_le_add _ _
  have h2 : energy u (X - Y) ≤ 2 * Fintype.card σ * lnorm (X - Y) := by
    refine Real.sqrt_le_iff.2 ⟨by have := lnorm_nonneg (X - Y); positivity, ?_⟩
    have : esq u (X - Y) ≤ Fintype.card σ * (2 * lnorm (X - Y)) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
      rw [← lnorm_sq]; exact pow_le_pow_left₀ (lnorm_nonneg _) (lnorm_disp_le _ _) 2
    refine this.trans ?_
    have hc : (Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    calc (Fintype.card σ : ℝ) * (2 * lnorm (X - Y)) ^ 2 ≤ (Fintype.card σ : ℝ) ^ 2 * (2 * lnorm (X - Y)) ^ 2 := by gcongr
      _ = (2 * Fintype.card σ * lnorm (X - Y)) ^ 2 := by ring
  linarith

/-! ## Products -/

theorem energy_lmul_le (u : σ → UMat d) {X : ι → Mat d} {Y : κ → Mat d} (hX : Bdd X) (hY : Bdd Y) :
    energy u (lmul X Y) ≤ energy u X + energy u Y := by
  have e : edisp u (lmul X Y) = lcat (fun s => lmul (lconj (u s) X - X) (lconj (u s) Y))
      + lcat (fun s => lmul X (lconj (u s) Y - Y)) := by
    ext p : 1
    simp only [edisp, lcat, lconj_lmul, Pi.add_apply, Pi.sub_apply, lmul, Matrix.sub_mul, Matrix.mul_sub]; abel
  have h1 : lnorm (lcat fun s => lmul (lconj (u s) X - X) (lconj (u s) Y)) ≤ energy u X := by
    refine Real.sqrt_le_sqrt ?_
    rw [lsq_lcat]; exact Finset.sum_le_sum fun s _ => lsq_lmul_le_left _ (hY.lconj _)
  have h2 : lnorm (lcat fun s => lmul X (lconj (u s) Y - Y)) ≤ energy u Y := by
    refine Real.sqrt_le_sqrt ?_
    rw [lsq_lcat]; exact Finset.sum_le_sum fun s _ => lsq_lmul_le_right _ hX
  rw [energy_eq, e]
  exact (lnorm_add_le _ _).trans (add_le_add h1 h2)

/-! ## Mixtures -/

theorem esq_rsmul (u : σ → UMat d) (c : ℝ) (Z : ι → Mat d) : esq u (c • Z) = c ^ 2 * esq u Z := by
  simp only [esq, Finset.mul_sum, lconj_rsmul, ← smul_sub, lsq_rsmul]
theorem esq_sum (u : σ → UMat d) (X : ι → Mat d) (Y : κ → Mat d) : esq u (Sum.elim X Y) = esq u X + esq u Y := by
  rw [esq, esq, esq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← lsq_sum]; congr 1; ext (i | i) : 1 <;> rfl
theorem esq_lcat (u : σ → UMat d) (X : κ → ι → Mat d) : esq u (lcat X) = ∑ k, esq u (X k) := by
  simp only [esq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← lsq_lcat]; rfl
theorem esq_ladj (u : σ → UMat d) (Z : ι → Mat d) : esq u (ladj Z) = esq u Z := by
  simp only [esq, lconj_ladj, ← ladj_sub, lsq_ladj]

theorem energy_lsymm (u : σ → UMat d) (Z : ι → Mat d) : energy u (lsymm Z) = energy u Z := by
  rw [energy, lsymm, esq_rsmul, esq_sum, esq_ladj, inv_sqrt_two_sq, energy]; congr 1; ring

theorem energy_lavg_le (u : σ → UMat d) {X : κ → ι → Mat d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ k, energy u (X k) ≤ r) :
    energy u (lavg X) ≤ r := by
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [lavg, esq_rsmul, inv_sqrt_card_sq, esq_lcat]
  have h1 : ∑ k, esq u (X k) ≤ Fintype.card κ * r ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    rw [← energy_sq]; exact pow_le_pow_left₀ (energy_nonneg _ _) (h k) 2
  calc _ ≤ (Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ * r ^ 2) := by gcongr
    _ = ((Fintype.card κ : ℝ)⁻¹ * Fintype.card κ) * r ^ 2 := by ring
    _ ≤ 1 * r ^ 2 := by gcongr; exact inv_mul_le_one
    _ = r ^ 2 := one_mul _

section Four
variable {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
  {A A' : ι₁ → Mat d} {B B' : ι₂ → Mat d} {C C' : ι₃ → Mat d} {D D' : ι₄ → Mat d}

theorem energy_lmix4_le (u : σ → UMat d) {r : ℝ} (hr : 0 ≤ r) (hA : energy u A ≤ r) (hB : energy u B ≤ r)
    (hC : energy u C ≤ r) (hD : energy u D ≤ r) : energy u (lmix4 A B C D) ≤ r := by
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [lmix4, esq_rsmul, esq_sum, esq_sum, esq_sum]
  simp only [← energy_sq]
  have := pow_le_pow_left₀ (energy_nonneg u A) hA 2
  have := pow_le_pow_left₀ (energy_nonneg u B) hB 2
  have := pow_le_pow_left₀ (energy_nonneg u C) hC 2
  have := pow_le_pow_left₀ (energy_nonneg u D) hD 2
  linarith

theorem lnorm_lmix4_sub_le {r : ℝ} (hr : 0 ≤ r) (hA : lnorm (A - A') ≤ r) (hB : lnorm (B - B') ≤ r)
    (hC : lnorm (C - C') ≤ r) (hD : lnorm (D - D') ≤ r) : lnorm (lmix4 A B C D - lmix4 A' B' C' D') ≤ r := by
  have e : lmix4 A B C D - lmix4 A' B' C' D' = lmix4 (A - A') (B - B') (C - C') (D - D') := by
    rw [lmix4, lmix4, ← smul_sub, lmix4]; congr 1; ext (i | i | i | i) : 1 <;> rfl
  rw [e]
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [lsq_lmix4]
  simp only [← lnorm_sq]
  have := pow_le_pow_left₀ (lnorm_nonneg _) hA 2
  have := pow_le_pow_left₀ (lnorm_nonneg _) hB 2
  have := pow_le_pow_left₀ (lnorm_nonneg _) hC 2
  have := pow_le_pow_left₀ (lnorm_nonneg _) hD 2
  linarith

theorem lconj_lmix4 (v : UMat d) : lconj v (lmix4 A B C D) = lmix4 (lconj v A) (lconj v B) (lconj v C) (lconj v D) := by
  rw [lmix4, lconj_rsmul, lmix4]; congr 1; ext (i | i | i | i) : 1 <;> rfl
end Four

theorem lnorm_lsymm_sub (X Y : ι → Mat d) : lnorm (lsymm X - lsymm Y) = lnorm (X - Y) := by
  have e : lsymm X - lsymm Y = lsymm (X - Y) := by
    rw [lsymm, lsymm, ← smul_sub, lsymm, ladj_sub]; congr 1; ext (i | i) : 1 <;> rfl
  rw [e, lnorm, lsq_lsymm, lnorm]
theorem lconj_lsymm (v : UMat d) (X : ι → Mat d) : lconj v (lsymm X) = lsymm (lconj v X) := by
  rw [lsymm, lconj_rsmul, lsymm, ← lconj_ladj]; congr 1; ext (i | i) : 1 <;> rfl

/-! ## Good lists -/

theorem esq_congr (u : σ → UMat d) {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : esq u X = esq u Y := by
  refine Finset.sum_congr rfl fun s _ => lsq_congr ?_
  exact cov_map_congr (conjLin (u s) - LinearMap.id) h
theorem LSym.congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) (hX : LSym X) : LSym Y := by
  ext p q; rw [cov_ladj, ← h, ← cov_ladj, hX]
theorem Good.congr {u : σ → UMat d} {α : ℝ} {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) (hX : Good u α X) :
    Good u α Y :=
  ⟨hX.1.congr h, ⟨by rw [← gramR_congr h, hX.2.1.1], by rw [← gramL_congr h, hX.2.1.2]⟩,
    by rw [energy, ← esq_congr u h]; exact hX.2.2⟩
theorem Good.one (u : σ → UMat d) {α : ℝ} (hα : 0 ≤ α) : Good u α (fun _ : Unit => (1 : Mat d)) := by
  refine ⟨LSym.herm conjTranspose_one, by simpa using Full.unit (1 : UMat d), ?_⟩
  have : esq u (fun _ : Unit => (1 : Mat d)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have : lconj (u s) (fun _ : Unit => (1 : Mat d)) - (fun _ => 1) = 0 := by
      ext i : 1; simp [lconj, coe_mul_conjTranspose]
    rw [this, ← lnorm_sq, lnorm_zero]; norm_num
  rw [energy, this, Real.sqrt_zero]; exact hα

theorem LSym.pairQ (B : UMat d) : LSym (pairQ B) := LSym.lsymm _
theorem LSym.testList {Y : ι → Mat d} (h : LSym Y) (B : UMat d) : LSym (testList Y B) :=
  LSym.lmix4 h h.mul_self (h.mul_mul h) (h.mul_mul (LSym.pairQ B))
theorem Full.testList {Y : ι → Mat d} (h : Full Y) (B : UMat d) : Full (testList Y B) :=
  Full.lmix4 h (h.lmul h) ((h.lmul h).lmul h) ((h.lmul (Full.pairQ B)).lmul h)

end

end GroupApproximation.TwoTapes
