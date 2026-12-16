import GroupApproximation.TwoTapes.Complete

/-!
# Leave one room out, inside one model

`leave_core` is the estimate behind Lemma "leave", for one matrix size and explicit constants.  It takes as input two averaging operations `LA`, `LD`
on lists with their smoothing and drift bounds, and produces the symmetric full list of small energy near the pulled back test list.
No group appears.  The operations are arbitrary functions with the stated properties, for all label types at once.
-/

open scoped ComplexOrder Matrix
open Matrix

namespace GroupApproximation.TwoTapes

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {σ ι κ τ : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype τ]

/-- The test polynomial `mix(Y, Y², Y³, Y Q Y)` for an arbitrary list `Q`. -/
def mixT (Y : ι → Mat d) (Q : κ → Mat d) : ι ⊕ (ι × ι) ⊕ ((ι × ι) × ι) ⊕ ((ι × κ) × ι) → Mat d :=
  lmix4 Y (lmul Y Y) (lmul (lmul Y Y) Y) (lmul (lmul Y Q) Y)

theorem testList_eq (Y : ι → Mat d) (B : UMat d) : testList Y B = mixT Y (pairQ B) := rfl

theorem Bdd.mixT {Y : ι → Mat d} {Q : κ → Mat d} (hY : Bdd Y) (hQ : Bdd Q) : Bdd (mixT Y Q) :=
  Bdd.lmix4 hY (hY.lmul hY) ((hY.lmul hY).lmul hY) ((hY.lmul hQ).lmul hY)
theorem Full.mixT {Y : ι → Mat d} {Q : κ → Mat d} (hY : Full Y) (hQ : Full Q) : Full (mixT Y Q) :=
  Full.lmix4 hY (hY.lmul hY) ((hY.lmul hY).lmul hY) ((hY.lmul hQ).lmul hY)
theorem LSym.mixT {Y : ι → Mat d} {Q : κ → Mat d} (hY : LSym Y) (hQ : LSym Q) : LSym (mixT Y Q) :=
  LSym.lmix4 hY hY.mul_self (hY.mul_mul hY) (hY.mul_mul hQ)

theorem energy_mixT_le (u : σ → UMat d) {Y : ι → Mat d} {Q : κ → Mat d} (hY : Bdd Y) (hQ : Bdd Q) {r : ℝ}
    (hYr : energy u Y ≤ r) (hQr : energy u Q ≤ r) : energy u (mixT Y Q) ≤ 3 * r := by
  have hr : 0 ≤ r := (energy_nonneg u Y).trans hYr
  have h2 := energy_lmul_le u hY hY
  have h3 := energy_lmul_le u (hY.lmul hY) hY
  have h4 := energy_lmul_le u hY hQ
  have h5 := energy_lmul_le u (hY.lmul hQ) hY
  exact energy_lmix4_le u (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem lnorm_mixT_sub_le {Y Y' : ι → Mat d} {Q Q' : κ → Mat d} (hY : Bdd Y) (hY' : Bdd Y') (hQ : Bdd Q) (hQ' : Bdd Q')
    {r : ℝ} (hYr : lnorm (Y - Y') ≤ r) (hQr : lnorm (Q - Q') ≤ r) : lnorm (mixT Y Q - mixT Y' Q') ≤ 3 * r := by
  have hr : 0 ≤ r := (lnorm_nonneg _).trans hYr
  have h2 := lnorm_lmul_sub_le hY' hY (X := Y) (Y' := Y')
  have h3 := lnorm_lmul_sub_le (hY'.lmul hY') hY (X := lmul Y Y) (Y' := Y')
  have h4 := lnorm_lmul_sub_le hY' hQ (X := Y) (Y' := Q')
  have h5 := lnorm_lmul_sub_le (hY'.lmul hQ') hY (X := lmul Y Q) (Y' := Y')
  exact lnorm_lmix4_sub_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem lconj_mixT (v : UMat d) (Y : ι → Mat d) (Q : κ → Mat d) : lconj v (mixT Y Q) = mixT (lconj v Y) (lconj v Q) := by
  rw [mixT, lconj_lmix4, mixT]; simp only [lconj_lmul]

/-- Symmetrise and complete a bounded list close to a symmetric full one. -/
theorem exists_good_near (hd : d ≠ 0) (u : σ → UMat d) {W₀ W₁ : ι → Mat d} (hF : Full W₀) (hS : LSym W₀) (hB : Bdd W₁)
    {η α : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hα : 0 ≤ α) (hdist : lnorm (W₀ - W₁) ≤ η) (hen : energy u W₁ ≤ √η * α) :
    ∃ E W : (ι ⊕ ι) ⊕ Unit → Mat d, cov E = cov W₀ ∧ Good u α W ∧ lnorm (E - W) ≤ η + 2 * √η := by
  obtain ⟨P, hPF, hPS, hPd, hPe⟩ := exists_completion hB.lsymm (LSym.lsymm W₁) h0 h1
  set W := Sum.elim (√(1 - η) • lsymm W₁) fun _ : Unit => P with hW
  refine ⟨Sum.elim (lsymm W₀) 0, W, ?_, ⟨hPS, hPF, ?_⟩, ?_⟩
  · rw [cov_sum, cov_zero, add_zero, cov_lsymm hS]
  · refine Real.sqrt_le_iff.2 ⟨hα, ?_⟩
    calc esq u W ≤ ∑ x, η⁻¹ * lsq (lconj (u x) (lsymm W₁) - lsymm W₁) := Finset.sum_le_sum fun x _ => hPe (u x)
      _ = η⁻¹ * energy u W₁ ^ 2 := by rw [← Finset.mul_sum, ← energy_lsymm, energy_sq, esq]
      _ ≤ η⁻¹ * (√η * α) ^ 2 := by gcongr; exact energy_nonneg _ _
      _ = α ^ 2 := by rw [mul_pow, Real.sq_sqrt h0.le]; field_simp
  · have e1 : lnorm (Sum.elim (lsymm W₀) (0 : Unit → Mat d) - Sum.elim (lsymm W₁) 0) ≤ η := by
      have : Sum.elim (lsymm W₀) (0 : Unit → Mat d) - Sum.elim (lsymm W₁) 0 = Sum.elim (lsymm W₀ - lsymm W₁) 0 := by
        ext (i | i) : 1 <;> simp
      rw [this, lnorm, lsq_sum, show lsq (0 : Unit → Mat d) = 0 by rw [← lnorm_sq, lnorm_zero]; norm_num, add_zero,
        ← lnorm, lnorm_lsymm_sub]
      exact hdist
    have e2 : lnorm (Sum.elim (lsymm W₁) (0 : Unit → Mat d) - W) ≤ 2 * √η := by
      have h2 : lsq W₀ = 1 := by
        rw [lsq_eq_gramR, hF.1, ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re]
        exact div_self (Nat.cast_ne_zero.2 hd)
      have h3 : 1 - η ≤ lnorm W₁ := by
        have := lnorm_le_add W₀ W₁
        rw [show lnorm W₀ = 1 by rw [lnorm, h2, Real.sqrt_one]] at this; linarith
      have h4 : 1 - 2 * η ≤ lsq W₁ := by
        rw [← lnorm_sq]; nlinarith [lnorm_nonneg W₁, sq_nonneg η]
      rw [lnorm_sub_rev]
      refine Real.sqrt_le_iff.2 ⟨by positivity, hPd.trans ?_⟩
      rw [lsq_lsymm, mul_pow, Real.sq_sqrt h0.le]; linarith
    linarith [lnorm_sub_le (Sum.elim (lsymm W₀) (0 : Unit → Mat d)) (Sum.elim (lsymm W₁) 0) W]

/-- An operation on lists, for all finite label types at once. -/
abbrev ListOp (d : ℕ) := ∀ (ι : Type) [Fintype ι], (ι → Mat d) → ι → Mat d

/-- **Leave one room out**, for one matrix size.  `uA`, `uD` generate the two halves, `VA`, `VD` are the magnifiers, `g t` the charts seen from the
omitted room and `v t` the literal unitaries they approximate.  The label `t : Option τ` is `none` for room zero. -/
theorem leave_core {σ ι κ τ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype τ] [Nonempty τ] (hd : d ≠ 0)
    (uA uD : σ → UMat d) (LA LD : ListOp d) (VA VD : UMat d) (g v : Option τ → UMat d)
    {ρ ε₁ C₁ C₂ η α : ℝ} (hρ0 : 0 ≤ ρ) (hε₁ : 0 ≤ ε₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (h0 : 0 < η) (h1 : η ≤ 1) (hα : 0 ≤ α)
    (hLA : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd (LA ι Z))
    (hLD : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd (LD ι Z))
    (hSA : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → energy uA (LA ι Z) ≤ ρ * energy uA Z + ε₁)
    (hSD : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → energy uD (LD ι Z) ≤ ρ * energy uD Z + ε₁)
    (hDA : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm (LA ι Z - lconj VA Z) ≤ C₂ * energy uA Z + ε₁)
    (hDD : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm (LD ι Z - lconj VD Z) ≤ C₂ * energy uD Z + ε₁)
    (hg : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → energy uD (lconj (g t) Z) ≤ C₁ * energy uA Z + ε₁)
    (hv : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm (lconj (v t) Z - lconj VD (lconj (g t) (lconj VA Z))) ≤ ε₁)
    (hnum1 : 3 * ρ * (C₁ * (ρ * α + ε₁) + ε₁) + ε₁ ≤ √η * α)
    (hnum2 : 3 * (C₂ * α + 2 * ε₁) + (C₂ * (3 * (C₁ * (ρ * α + ε₁) + ε₁)) + ε₁) ≤ η)
    {X : ι → Mat d} (hX : Good uA α X) {Q : κ → Mat d} (hQ : Good uA α Q) :
    ∃ (μ : Type) (_ : Fintype μ) (E W : μ → Mat d),
      cov E = cov (mixT (lavg fun t : τ => lconj (v (some t)) X) (lconj (v none) Q)) ∧ Good uD α W ∧ lnorm (E - W) ≤ η + 2 * √η := by
  set e₁ := C₁ * (ρ * α + ε₁) + ε₁ with he₁
  have he₁0 : 0 ≤ e₁ := by positivity
  -- one factor: exact version, smoothed version, energy and distance
  have hone : ∀ {ν : Type} [Fintype ν] {Z : ν → Mat d}, Good uA α Z → ∀ t,
      Bdd (lconj (g t) (LA ν Z)) ∧ energy uD (lconj (g t) (LA ν Z)) ≤ e₁
        ∧ lnorm (lconj (v t) Z - lconj VD (lconj (g t) (LA ν Z))) ≤ C₂ * α + 2 * ε₁ := by
    intro ν _ Z hZ t
    have hZb := hZ.2.1.bdd
    refine ⟨(hLA ν Z hZb).lconj _, ?_, ?_⟩
    · have h2 := hg t ν _ (hLA ν Z hZb)
      have h3 := hSA ν Z hZb
      have h4 : energy uA (LA ν Z) ≤ ρ * α + ε₁ := h3.trans (by gcongr; exact hZ.2.2)
      exact h2.trans (by rw [he₁]; gcongr)
    · have h2 := hv t ν Z hZb
      have h3 : lnorm (lconj VD (lconj (g t) (lconj VA Z)) - lconj VD (lconj (g t) (LA ν Z))) ≤ C₂ * α + ε₁ := by
        rw [← lconj_sub, ← lconj_sub, lnorm_lconj, lnorm_lconj, lnorm_sub_rev]
        exact (hDA ν Z hZb).trans (by gcongr; exact hZ.2.2)
      linarith [lnorm_sub_le (lconj (v t) Z) (lconj VD (lconj (g t) (lconj VA Z))) (lconj VD (lconj (g t) (LA ν Z)))]
  have he₂0 : 0 ≤ C₂ * α + 2 * ε₁ := by positivity
  -- the two inner lists
  set Y₀ := lavg fun t : τ => lconj (v (some t)) X with hY₀
  set Q₀ := lconj (v none) Q with hQ₀
  set Y₁ := lavg fun t : τ => lconj (g (some t)) (LA ι X) with hY₁
  set Q₁ := lconj (g none) (LA κ Q) with hQ₁
  have hY₀F : Full Y₀ := Full.lavg fun t => hX.2.1.lconj _
  have hQ₀F : Full Q₀ := hQ.2.1.lconj _
  have hY₁B : Bdd Y₁ := Bdd.lavg fun t => (hone hX (some t)).1
  have hQ₁B : Bdd Q₁ := (hone hQ none).1
  have hTB : Bdd (mixT Y₁ Q₁) := hY₁B.mixT hQ₁B
  have hTe : energy uD (mixT Y₁ Q₁) ≤ 3 * e₁ :=
    energy_mixT_le uD hY₁B hQ₁B (energy_lavg_le uD he₁0 fun t => (hone hX (some t)).2.1) (hone hQ none).2.1
  have hTd : lnorm (mixT Y₀ Q₀ - lconj VD (mixT Y₁ Q₁)) ≤ 3 * (C₂ * α + 2 * ε₁) := by
    rw [lconj_mixT]
    refine lnorm_mixT_sub_le hY₀F.bdd (hY₁B.lconj _) hQ₀F.bdd (hQ₁B.lconj _) ?_ (hone hQ none).2.2
    rw [hY₁, lconj_lavg]
    exact lnorm_lavg_sub_le he₂0 fun t => (hone hX (some t)).2.2
  -- smooth the whole product
  have hen : energy uD (LD _ (mixT Y₁ Q₁)) ≤ √η * α := by
    refine (hSD _ _ hTB).trans (le_trans ?_ hnum1)
    have : ρ * energy uD (mixT Y₁ Q₁) ≤ ρ * (3 * e₁) := by gcongr
    linarith
  have hdist : lnorm (mixT Y₀ Q₀ - LD _ (mixT Y₁ Q₁)) ≤ η := by
    have h2 := hDD _ _ hTB
    have h3 : C₂ * energy uD (mixT Y₁ Q₁) ≤ C₂ * (3 * e₁) := by gcongr
    rw [lnorm_sub_rev] at h2
    linarith [lnorm_sub_le (mixT Y₀ Q₀) (lconj VD (mixT Y₁ Q₁)) (LD _ (mixT Y₁ Q₁))]
  obtain ⟨E, W, hE, hW, hEW⟩ := exists_good_near hd uD (hY₀F.mixT hQ₀F)
    ((LSym.lavg fun t => hX.1.lconj _).mixT (hQ.1.lconj _)) (hLD _ _ hTB) h0 h1 hα hdist hen
  exact ⟨_, inferInstance, E, W, hE, hW, hEW⟩

end

end GroupApproximation.TwoTapes
