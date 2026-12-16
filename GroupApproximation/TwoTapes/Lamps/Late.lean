import GroupApproximation.TwoTapes.LeaveOneOut
import GroupApproximation.TwoTapes.Lamps.Control

/-!
# From exact representations to approximate models, for any finite family

The estimates of `Control.lean` hold in good enough models for all bounded lists at once.

* `late_of_exact`: an estimate by the displacement in all actions by isometries passes to models;
* `late_energy_le`: the same for the displacement of an image, by another family;
* `late_near_le`: the same for the distance of an image from a single translate.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Lamps

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G] {σ : Type} [Fintype σ]

/-- The unitaries of a family in the model `M`. -/
def fam (M : Model G) (u : σ → G) : σ → UMat M.1 := fun x => M.2 (u x)

/-- Formal displacement by a family. -/
def fdisp (u : σ → G) (a : MonoidAlgebra ℝ G) : σ → MonoidAlgebra ℝ G := fun x => gl (u x) * a - a

theorem en_eq (u : σ → G) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (a : MonoidAlgebra ℝ G) (v : H) :
    ∑ x, ‖Φ (fdisp u a x) v‖ ^ 2 = en u Φ (Φ a v) := by
  simp only [fdisp, en, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply]

/-- Formal and literal energies agree up to `ε`. -/
theorem late_energy_act (u : σ → G) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (edisp (fam M u) (act M.2 Z a) - lcat fun x => act M.2 Z (fdisp u a x)) ≤ ε := by
  have hc : (0 : ℝ) < Fintype.card σ + 1 := by positivity
  have h := (eventually_all (ι := σ)).2 fun x => late_act_mul (u x) a (div_pos hε hc)
  filter_upwards [h] with M hM ι _ Z hZ
  have e : edisp (fam M u) (act M.2 Z a) - (lcat fun x => act M.2 Z (fdisp u a x))
      = lcat fun x => lconj (M.2 (u x)) (act M.2 Z a) - act M.2 Z (gl (u x) * a) := by
    ext p : 1; simp only [edisp, lcat, Pi.sub_apply, fdisp, map_sub, fam]; abel
  rw [e]
  refine (lnorm_lcat_le _).trans ?_
  calc _ ≤ ∑ _x : σ, ε / (Fintype.card σ + 1) := Finset.sum_le_sum fun x _ => by
        rw [lnorm_sub_rev]; exact hM x ι Z hZ
    _ = Fintype.card σ * (ε / (Fintype.card σ + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ + 1) * (ε / (Fintype.card σ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem late_energy_one (u : σ → G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun x => act M.2 Z (fdisp u 1 x)) ≤ energy (fam M u) Z + ε := by
  have hc : (0 : ℝ) < 2 * Fintype.card σ + 1 := by positivity
  filter_upwards [late_energy_act u 1 (half_pos hε), late_act_one (G := G) (div_pos (half_pos hε) hc)]
    with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  have h4 := lnorm_le_add (lcat fun x => act M.2 Z (fdisp u 1 x)) (edisp (fam M u) (act M.2 Z 1))
  rw [lnorm_sub_rev, ← energy_eq] at h4
  have h5 := energy_le_add (fam M u) (act M.2 Z 1) Z
  have h6 : 2 * Fintype.card σ * lnorm (act M.2 Z 1 - Z) ≤ ε / 2 := by
    calc _ ≤ 2 * Fintype.card σ * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; exact h2 ι Z hZ
      _ ≤ (2 * Fintype.card σ + 1) * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  linarith

/-- An estimate by the root displacement in all exact representations passes to bounded lists. -/
theorem late_of_exact {κ : Type} [Fintype κ] (u : σ → G) (a : κ → MonoidAlgebra ℝ G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ C ^ 2 * en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * energy (fam M u) Z + ε := by
  have h1 := transfer a (fdisp u 1) (C ^ 2) (fun H _ _ Φ hΦ v => by
    rw [en_eq, map_one, Module.End.one_apply]; exact h H Φ hΦ v) (sq_pos_of_pos (half_pos hε))
  have hc : 0 < C + 1 := by linarith
  filter_upwards [h1, late_energy_one u (div_pos (half_pos hε) hc)] with M hM h2 ι _ Z hZ
  have h3 := hM ι Z hZ
  rw [← lsq_lcat, ← lsq_lcat] at h3
  set x := lnorm (lcat fun l => act M.2 Z (fdisp u 1 l)) with hx
  have hx0 : 0 ≤ x := lnorm_nonneg _
  have h4 : lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * x + ε / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h3.trans ?_⟩
    rw [← lnorm_sq (lcat fun l => act M.2 Z (fdisp u 1 l)), ← hx]
    have : 0 ≤ C * x * ε := by positivity
    nlinarith
  have h5 : C * x ≤ C * energy (fam M u) Z + ε / 2 := by
    calc C * x ≤ C * (energy (fam M u) Z + ε / 2 / (C + 1)) := by gcongr; exact h2 ι Z hZ
      _ = C * energy (fam M u) Z + C * (ε / 2 / (C + 1)) := by ring
      _ ≤ C * energy (fam M u) Z + (C + 1) * (ε / 2 / (C + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  linarith

/-- The displacement of an image under the family `u'`, by the displacement under the family `u`. -/
theorem late_energy_le (u u' : σ → G) (a : MonoidAlgebra ℝ G) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v, en u' Φ (Φ a v) ≤ r ^ 2 * en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (fam M u') (act M.2 Z a) ≤ r * energy (fam M u) Z + ε := by
  filter_upwards [late_of_exact u (fdisp u' a) hr
    (fun H _ _ Φ hΦ v => by rw [en_eq]; exact h H Φ hΦ v) (half_pos hε),
    late_energy_act u' a (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := lnorm_le_add (edisp (fam M u') (act M.2 Z a)) (lcat fun x => act M.2 Z (fdisp u' a x))
  rw [energy_eq]
  linarith [h1 ι Z hZ, h2 ι Z hZ]

/-- The distance of an image from the translate by `g`. -/
theorem late_near_le (u : σ → G) (a : MonoidAlgebra ℝ G) (g : G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ‖Φ a v - Φ (gl g) v‖ ^ 2 ≤ C ^ 2 * en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z a - lconj (M.2 g) Z) ≤ C * energy (fam M u) Z + ε := by
  filter_upwards [late_of_exact u (fun _ : Unit => a - gl g) hC
    (fun H _ _ Φ hΦ v => by
      rw [Fintype.sum_unique, map_sub, LinearMap.sub_apply]; exact h H Φ hΦ v) hε] with M h1 ι _ Z hZ
  have h2 := h1 ι Z hZ
  rwa [lnorm_lcat_unit, map_sub, gl, act_single, one_smul] at h2

/-- A controlled group element moves bounded lists by at most a constant times their energy. -/
theorem late_ctl {u : σ → G} {g : G} {C : ℝ} (hC : 0 ≤ C) (h : Ctl u (gl g) C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (M.2 g) Z - Z) ≤ C * energy (fam M u) Z + ε := by
  filter_upwards [late_near_le u (gl g) 1 hC (fun H _ _ Φ hΦ v => by
      rw [gl_apply_one]; exact h.sq_le Φ hΦ v) (half_pos hε), late_lconj_one (G := G) (half_pos hε)]
    with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  rw [gl, act_single, one_smul] at h3
  linarith [lnorm_sub_le (lconj (M.2 g) Z) (lconj (M.2 1) Z) Z, h2 ι Z hZ]

end

end GroupApproximation.TwoTapes.Lamps
