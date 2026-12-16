import GroupApproximation.TwoTapes.Transfer
import GroupApproximation.TwoTapes.Smooth

/-!
# Smoothing in approximate models

The exact estimates of `Smooth.lean` for bounded lists in good enough models.  All error terms are uniform in the list.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes

set_option linter.unusedSectionVars false

noncomputable section

theorem lnorm_lcat_le {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (X : κ → ι → Mat d) :
    lnorm (lcat X) ≤ ∑ k, lnorm (X k) := by
  classical
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => lnorm_nonneg _, ?_⟩
  rw [lsq_lcat]
  simp only [← lnorm_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => lnorm_nonneg _

theorem lnorm_lcat_unit {d : ℕ} {ι : Type*} [Fintype ι] (X : ι → Mat d) : lnorm (lcat fun _ : Unit => X) = lnorm X := by
  rw [lnorm, lsq_lcat]; simp [lnorm]

variable {G : Type} [Group G] (D : HalfData G) {σ : Type} [Fintype σ] (s : σ → G)

/-- The generators of the half `b` in the model `M`. -/
def genU (M : Model G) (b : Bool) : σ → UMat M.1 := fun x => M.2 (D.half b (s x))

/-- Formal displacement by the generators of the half `b`. -/
def fdisp (b : Bool) (a : MonoidAlgebra ℝ G) : σ → MonoidAlgebra ℝ G := fun x => gl (D.half b (s x)) * a - a

theorem xen_eq (b : Bool) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (a : MonoidAlgebra ℝ G) (v : H) :
    ∑ x, ‖Φ (fdisp D s b a x) v‖ ^ 2 = xen D s b Φ (Φ a v) := by
  simp only [fdisp, xen, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply]

/-- Formal and literal energies agree up to `ε`. -/
theorem late_energy_act (b : Bool) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (edisp (genU D s M b) (act M.2 Z a) - lcat fun x => act M.2 Z (fdisp D s b a x)) ≤ ε := by
  have hc : (0 : ℝ) < Fintype.card σ + 1 := by positivity
  have h := (eventually_all (ι := σ)).2 fun x => late_act_mul (D.half b (s x)) a (div_pos hε hc)
  filter_upwards [h] with M hM ι _ Z hZ
  have e : edisp (genU D s M b) (act M.2 Z a) - (lcat fun x => act M.2 Z (fdisp D s b a x))
      = lcat fun x => lconj (M.2 (D.half b (s x))) (act M.2 Z a) - act M.2 Z (gl (D.half b (s x)) * a) := by
    ext p : 1; simp only [edisp, lcat, Pi.sub_apply, fdisp, map_sub, genU]; abel
  rw [e]
  refine (lnorm_lcat_le _).trans ?_
  calc _ ≤ ∑ _x : σ, ε / (Fintype.card σ + 1) := Finset.sum_le_sum fun x _ => by
        rw [lnorm_sub_rev]; exact hM x ι Z hZ
    _ = Fintype.card σ * (ε / (Fintype.card σ + 1)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ + 1) * (ε / (Fintype.card σ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem late_energy_one (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun x => act M.2 Z (fdisp D s b 1 x)) ≤ energy (genU D s M b) Z + ε := by
  have hc : (0 : ℝ) < 2 * Fintype.card σ + 1 := by positivity
  filter_upwards [late_energy_act D s b 1 (half_pos hε), late_act_one (G := G) (div_pos (half_pos hε) hc)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  have h4 := lnorm_le_add (lcat fun x => act M.2 Z (fdisp D s b 1 x)) (edisp (genU D s M b) (act M.2 Z 1))
  rw [lnorm_sub_rev, ← energy_eq] at h4
  have h5 := energy_le_add (genU D s M b) (act M.2 Z 1) Z
  have h6 : 2 * Fintype.card σ * lnorm (act M.2 Z 1 - Z) ≤ ε / 2 := by
    calc _ ≤ 2 * Fintype.card σ * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; exact h2 ι Z hZ
      _ ≤ (2 * Fintype.card σ + 1) * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  linarith

/-- An estimate by the root energy in all exact representations passes to bounded lists. -/
theorem late_of_exact {κ : Type} [Fintype κ] (b : Bool) (a : κ → MonoidAlgebra ℝ G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H),
      IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ C ^ 2 * xen D s b Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * energy (genU D s M b) Z + ε := by
  have h1 := transfer a (fdisp D s b 1) (C ^ 2) (fun H _ _ Φ hΦ v => by
    rw [xen_eq, map_one, Module.End.one_apply]; exact h H Φ hΦ v) (sq_pos_of_pos (half_pos hε))
  have hc : 0 < C + 1 := by linarith
  filter_upwards [h1, late_energy_one D s b (div_pos (half_pos hε) hc)] with M hM h2 ι _ Z hZ
  have h3 := hM ι Z hZ
  rw [← lsq_lcat, ← lsq_lcat] at h3
  set x := lnorm (lcat fun l => act M.2 Z (fdisp D s b 1 l)) with hx
  have hx0 : 0 ≤ x := lnorm_nonneg _
  have h4 : lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * x + ε / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h3.trans ?_⟩
    rw [← lnorm_sq (lcat fun l => act M.2 Z (fdisp D s b 1 l)), ← hx]
    have : 0 ≤ C * x * ε := by positivity
    nlinarith
  have h5 : C * x ≤ C * energy (genU D s M b) Z + ε / 2 := by
    calc C * x ≤ C * (energy (genU D s M b) Z + ε / 2 / (C + 1)) := by gcongr; exact h2 ι Z hZ
      _ = C * energy (genU D s M b) Z + C * (ε / 2 / (C + 1)) := by ring
      _ ≤ C * energy (genU D s M b) Z + (C + 1) * (ε / 2 / (C + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  linarith

variable (hs : ∀ x, s x * s x = 1)

theorem IsAvg.uavg {κ : Type} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} (h : ∀ k, IsAvg (f k)) : IsAvg (uavg f) :=
  IsAvg.avg h
theorem IsAvg.pow {a : MonoidAlgebra ℝ G} (h : IsAvg a) (k : ℕ) : IsAvg (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IsAvg.single 1
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem isAvg_smoothL [Nonempty σ] (b : Bool) (m p : ℕ) : IsAvg (smoothL D hs b m p) :=
  IsAvg.uavg fun _ => (IsAvg.single _).mul (IsAvg.uavg fun _ => (IsAvg.uavg fun _ => IsAvg.uavg fun _ => IsAvg.single _).pow _)

variable [Nonempty σ] (hgen : Subgroup.closure (Set.range s) = ⊤)
include hgen

/-- Smoothing for bounded lists: one pair `m`, `p` for both halves. -/
theorem late_smooth {ρ : ℝ} (hρ : 0 < ρ) : ∃ m p : ℕ, ∀ (b : Bool) (ε : ℝ), 0 < ε →
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (genU D s M b) (act M.2 Z (smoothL D hs b m p)) ≤ ρ * energy (genU D s M b) Z + ε := by
  obtain ⟨m, p, h⟩ := exists_smooth D hs hgen (sq_pos_of_pos hρ)
  refine ⟨m, p, fun b ε hε => ?_⟩
  filter_upwards [late_of_exact D s b (fdisp D s b (smoothL D hs b m p)) hρ.le
    (fun H _ _ Φ hΦ v => by rw [xen_eq]; exact h b H Φ hΦ v) (half_pos hε),
    late_energy_act D s b (smoothL D hs b m p) (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := lnorm_le_add (edisp (genU D s M b) (act M.2 Z (smoothL D hs b m p)))
    (lcat fun x => act M.2 Z (fdisp D s b (smoothL D hs b m p) x))
  rw [energy_eq]
  linarith [h1 ι Z hZ, h2 ι Z hZ]

/-- Drift for bounded lists. -/
theorem late_drift (m p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (ε : ℝ), 0 < ε →
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z (smoothL D hs b m p) - lconj (M.2 (D.mag b m)) Z) ≤ C * energy (genU D s M b) Z + ε := by
  obtain ⟨C, hC, h⟩ := exists_drift D hs hgen m p
  refine ⟨C, hC, fun b ε hε => ?_⟩
  filter_upwards [late_of_exact D s b (fun _ : Unit => smoothL D hs b m p - gl (D.mag b m)) hC
    (fun H _ _ Φ hΦ v => by
      rw [Fintype.sum_unique, map_sub, LinearMap.sub_apply, ← Real.sq_sqrt (xen_nonneg D s b Φ v), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h b H Φ hΦ v) 2) hε] with M h1 ι _ Z hZ
  have h2 := h1 ι Z hZ
  rwa [lnorm_lcat_unit, map_sub, gl, act_single, one_smul] at h2

/-- A fixed element that conjugates the generators of the half `!b` into the half `b` turns small `b`-energy into small `!b`-energy. -/
theorem late_chart (b : Bool) (g : G) (hg : ∀ h, ∃ h', g⁻¹ * D.half (!b) h * g = D.half b h') : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (genU D s M (!b)) (lconj (M.2 g) Z) ≤ C * energy (genU D s M b) Z + ε := by
  choose g' hg' using hg
  obtain ⟨C, hC, h⟩ := exists_unif (κ := σ) (P := fun x C => Ctl D s b (gl (D.half b (g' (s x)))) C)
    (fun _ _ _ hC h => h.mono hC) fun x => exists_ctl_half hgen b _
  refine ⟨Fintype.card σ * C, by positivity, fun ε hε => ?_⟩
  have key : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H),
      IsIso Φ → ∀ v, ∑ x, ‖Φ (fdisp D s (!b) (gl g) x) v‖ ^ 2 ≤ (Fintype.card σ * C) ^ 2 * xen D s b Φ v := by
    intro H _ _ Φ hΦ v
    have h1 : ∀ x, ‖Φ (fdisp D s (!b) (gl g) x) v‖ ^ 2 ≤ C ^ 2 * xen D s b Φ v := by
      intro x
      have h2 : ‖Φ (fdisp D s (!b) (gl g) x) v‖ = ‖Φ (gl (D.half b (g' (s x)))) v - v‖ := by
        have e1 : g * D.half b (g' (s x)) = D.half (!b) (s x) * g := by rw [← hg']; group
        rw [← hΦ g (Φ (gl (D.half b (g' (s x)))) v - v), map_sub, gl_apply_mul, e1, fdisp, map_sub, gl_mul,
          LinearMap.sub_apply]
      rw [h2, ← Real.sq_sqrt (xen_nonneg D s b Φ v), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h x H Φ hΦ v).2 2
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
    have h3 : (Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
    have h4 : 0 ≤ C ^ 2 * xen D s b Φ v := mul_nonneg (sq_nonneg _) (xen_nonneg D s b Φ v)
    nlinarith
  filter_upwards [late_of_exact D s b (fdisp D s (!b) (gl g)) (by positivity) key (half_pos hε),
    late_energy_act D s (!b) (gl g) (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := lnorm_le_add (edisp (genU D s M (!b)) (act M.2 Z (gl g))) (lcat fun x => act M.2 Z (fdisp D s (!b) (gl g) x))
  have h4 : act M.2 Z (gl g) = lconj (M.2 g) Z := by rw [gl, act_single, one_smul]
  rw [← h4, energy_eq]
  linarith [h1 ι Z hZ, h2 ι Z hZ]

/-- Every fixed element of the half `b` moves a bounded list by at most a constant times its energy. -/
theorem late_half (b : Bool) (g : G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (M.2 (D.half b g)) Z - Z) ≤ C * energy (genU D s M b) Z + ε := by
  obtain ⟨C, hC, h⟩ := exists_ctl_half (D := D) hgen b g
  refine ⟨C, hC, fun ε hε => ?_⟩
  filter_upwards [late_of_exact D s b (fun _ : Unit => gl (D.half b g) - 1) hC
    (fun H _ _ Φ hΦ v => by
      rw [Fintype.sum_unique, map_sub, LinearMap.sub_apply, map_one, Module.End.one_apply,
        ← Real.sq_sqrt (xen_nonneg D s b Φ v), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h H Φ hΦ v).2 2) (half_pos hε),
    late_act_one (G := G) (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  rw [lnorm_lcat_unit, map_sub, gl, act_single, one_smul] at h3
  linarith [lnorm_sub_le (lconj (M.2 (D.half b g)) Z) (act M.2 Z 1) Z, h2 ι Z hZ]

end

end GroupApproximation.TwoTapes
