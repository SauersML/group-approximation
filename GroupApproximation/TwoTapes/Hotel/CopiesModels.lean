import GroupApproximation.TwoTapes.Hotel.AvgLin
import GroupApproximation.TwoTapes.Hotel.Copies
import GroupApproximation.TwoTapes.Hotel.OpNorm

/-!
# Copies are free, for both norms

The lemma of this name in the text, once for bounded lists (average norm) and for single matrices (operator
norm).  The proof for actions by isometries is `copies_free` in `Copies.lean`; here it passes to models, by
`Approx.transfer`, which serves both cases.  The text carries the errors through the proof instead; the averages
`Λ_i = D.Lam q i` and the statement are the same.

* `Approx.copies_free`: `∑ E_i (Λ_i Z) ^ 2 ≤ K E(Z) ^ 2 + ε`, where `K` does not depend on `n`;
* `Approx.near_Lam`: `Λ_i` moves `Z` by at most `C E(Z) + ε`;
* `op_copies_free`: both statements for every single matrix `v` in a model that is good in operator norm, with
  the errors `ε |v| ^ 2` and `ε |v|`;
* `op_ctl`, `op_eq`: what else is used about single matrices.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {S G : Type} [Fintype S] [Group G]

/-! ### For both norms -/

/-- Averages do not lengthen lists. -/
theorem lnorm_act_avg_le {d : ℕ} (φ : G → UMat d) {ι : Type} [Fintype ι] (Z : ι → Mat d) {a : MonoidAlgebra ℝ G}
    (h : IsAvg a) : lnorm (act φ Z a) ≤ lnorm Z := by
  obtain ⟨h1, h2⟩ := h.convex
  rw [MonoidAlgebra.lift_apply] at h2
  have h3 : ∑ g ∈ a.coeff.support, a.coeff g = 1 := by simpa [Finsupp.sum] using h2
  have h4 : wt a = 1 := by
    rw [wt, ← h3]
    exact Finset.sum_congr rfl fun g _ => abs_of_nonneg (h1 g)
  have h5 := lnorm_act_le_wt φ Z a
  rwa [h4, one_mul] at h5

theorem energy_le_of_lnorm {d : ℕ} {σ ι : Type} [Fintype σ] [Fintype ι] (u : σ → UMat d) {Z : ι → Mat d}
    (hZ : lnorm Z ≤ 1) : energy u Z ≤ 2 * Fintype.card σ := by
  have h0 : energy u (0 : ι → Mat d) = 0 := by
    have h1 := esq_rsmul u 0 (0 : ι → Mat d)
    rw [smul_zero, zero_pow two_ne_zero, zero_mul] at h1
    rw [energy, h1, Real.sqrt_zero]
  have h2 := energy_le_add u Z 0
  rw [h0, sub_zero, zero_add] at h2
  have h3 : 2 * (Fintype.card σ : ℝ) * lnorm Z ≤ 2 * Fintype.card σ * 1 :=
    mul_le_mul_of_nonneg_left hZ (by positivity)
  linarith

/-- **Copies are free, in models.**  `K` does not depend on `n`, and `ε` does not depend on the list. -/
theorem Approx.copies_free (T : Approx G) (D : Hotel S G) (hS : Nonempty S) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∃ q : ℕ,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      ∑ i : Fin n, esq (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i))
        ≤ K * esq (Lamps.fam M D.s) Z + ε := by
  obtain ⟨K, hK, h⟩ := D.copies_free
  refine ⟨K, hK, fun n => ?_⟩
  obtain ⟨q, hq⟩ := h n
  refine ⟨q, fun ε hε => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * Fintype.card S + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hc : 0 < 2 * (2 * B * (K + n) + 1) := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (2 * (2 * B * (K + n) + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (div_pos hε hc)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδε : 2 * B * (K + n) * δ ≤ ε / 2 := by
    have h1 : δ * (2 * (2 * B * (K + n) + 1)) ≤ ε := (le_div_iff₀ hc).1 (hδ ▸ min_le_right _ _)
    linarith
  have h1 := T.transfer (κ := Fin n × S) (μ := S)
    (fun k => Lamps.fdisp (fun t => D.copy k.1 (D.s t)) (D.Lam q k.1) k.2) (Lamps.fdisp D.s 1) K
    (fun H _ _ Φ hΦ v => by
      simp only [Fintype.sum_prod_type, Lamps.en_eq, map_one, Module.End.one_apply]
      exact hq H Φ hΦ v) (half_pos hε)
  have h2 := (eventually_all (ι := Fin n)).2 fun i =>
    T.energy_act (fun t => D.copy i (D.s t)) (D.Lam q i) hδ0
  filter_upwards [h1, h2, T.energy_one D.s hδ0] with M h1 h2 h3 ι _ Z hZ
  have hZ1 := T.le_one M ι Z hZ
  -- the energies of the images
  have h4 : ∀ i : Fin n, esq (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i))
      ≤ ∑ t, lsq (act M.2 Z (Lamps.fdisp (fun t => D.copy i (D.s t)) (D.Lam q i) t)) + 2 * B * δ := by
    intro i
    have h5 := h2 i ι Z hZ
    have h6 := lnorm_le_add (edisp (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 Z (D.Lam q i)))
      (lcat fun t => act M.2 Z (Lamps.fdisp (fun t => D.copy i (D.s t)) (D.Lam q i) t))
    rw [← energy_eq] at h6
    have h7 := energy_le_of_lnorm (Lamps.fam M fun t => D.copy i (D.s t))
      ((lnorm_act_avg_le M.2 Z (D.isAvg_Lam q i hS)).trans hZ1)
    have h8 := sq_le_sq_add (B := B) (energy_nonneg _ _) (lnorm_nonneg _) hδ0.le
      (h6.trans (add_le_add le_rfl h5)) (h7.trans (by rw [hB]; linarith))
    rwa [energy_sq, lnorm_sq, lsq_lcat] at h8
  -- the energy of the list
  have h5 : ∑ t, lsq (act M.2 Z (Lamps.fdisp D.s 1 t)) ≤ esq (Lamps.fam M D.s) Z + 2 * B * δ := by
    have h6 := h3 ι Z hZ
    have h7 := energy_le_of_lnorm (Lamps.fam M D.s) hZ1
    have h8 := sq_le_sq_add (B := B) (lnorm_nonneg _) (energy_nonneg _ _) hδ0.le h6
      (h6.trans (by rw [hB]; linarith))
    rwa [energy_sq, lnorm_sq, lsq_lcat] at h8
  have h6 := h1 ι Z hZ
  simp only [Fintype.sum_prod_type] at h6
  have h7 := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => h4 i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  have h8 := mul_le_mul_of_nonneg_left h5 hK
  have h9 : 2 * B * (K + n) * δ = K * (2 * B * δ) + n * (2 * B * δ) := by ring
  rw [mul_add] at h8
  linarith

/-- `Λ_i Z` is close to `Z` if the energy of `Z` is small. -/
theorem Approx.near_Lam (T : Approx G) (D : Hotel S G) (hS : Nonempty S) (n q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M in T.F, ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (act M.2 Z (D.Lam q i) - Z) ≤ C * energy (Lamps.fam M D.s) Z + ε := by
  obtain ⟨C, hC, h⟩ := D.exists_ctl_Lam n q hS
  exact ⟨C, hC, fun ε hε => (eventually_all (ι := Fin n)).2 fun i => T.near_le hC (h i) hε⟩

/-! ### Single matrices -/

/-- The square of the energy of a single matrix. -/
def esqOne {d : ℕ} {σ : Type} [Fintype σ] (u : σ → UMat d) (v : Mat d) : ℝ := ∑ t, msq (conjLin (u t) v - v)

section One

variable {d : ℕ} {σ : Type} [Fintype σ]

theorem esqOne_nonneg (u : σ → UMat d) (v : Mat d) : 0 ≤ esqOne u v := Finset.sum_nonneg fun _ _ => msq_nonneg _

theorem esqOne_eq (u : σ → UMat d) (v : Mat d) : esq u (fun _ : Unit => v) = esqOne u v :=
  Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _

theorem esqOne_rsmul (u : σ → UMat d) (c : ℝ) (v : Mat d) : esqOne u (c • v) = c ^ 2 * esqOne u v := by
  rw [← esqOne_eq u (c • v), ← esqOne_eq u v]
  exact esq_rsmul u c fun _ : Unit => v

theorem mnorm_rsmul (c : ℝ) (v : Mat d) : mnorm (c • v) = |c| * mnorm v := by
  rw [← lnorm_unit (c • v), ← lnorm_unit v]
  exact lnorm_rsmul c fun _ : Unit => v

theorem eq_zero_of_mnorm {v : Mat d} (h : mnorm v = 0) : v = 0 := by
  have h1 : msq v = 0 := by rw [← mnorm_sq, h, zero_pow two_ne_zero]
  ext i j
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  rw [msq, div_eq_zero_iff, or_iff_left hd] at h1
  have hn : ∀ a ∈ (Finset.univ : Finset (Fin d)), 0 ≤ ∑ b, ‖v a b‖ ^ 2 := fun a _ =>
    Finset.sum_nonneg fun b _ => sq_nonneg _
  have h2 : ∑ b, ‖v i b‖ ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 h1 i (Finset.mem_univ i)
  have hm : ∀ b ∈ (Finset.univ : Finset (Fin d)), 0 ≤ ‖v i b‖ ^ 2 := fun b _ => sq_nonneg _
  have h3 : ‖v i j‖ ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg hm).1 h2 j (Finset.mem_univ j)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)

/-- Every matrix is a multiple of one of length at most `1`. -/
theorem exists_unit (v : Mat d) : ∃ (r : ℝ) (y : Mat d), 0 ≤ r ∧ mnorm y ≤ 1 ∧ mnorm v = r ∧ v = r • y := by
  rcases (mnorm_nonneg v).eq_or_lt with h | h
  · refine ⟨mnorm v, 0, mnorm_nonneg v, ?_, rfl, ?_⟩
    · have h1 : mnorm ((0 : ℝ) • v) = |0| * mnorm v := mnorm_rsmul 0 v
      rw [zero_smul, abs_zero, zero_mul] at h1
      rw [h1]
      exact zero_le_one
    · rw [smul_zero]; exact eq_zero_of_mnorm h.symm
  · refine ⟨mnorm v, (mnorm v)⁻¹ • v, mnorm_nonneg v, ?_, rfl, ?_⟩
    · rw [mnorm_rsmul (mnorm v)⁻¹ v, abs_of_pos (inv_pos.2 h), inv_mul_cancel₀ h.ne']
    · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

end One

variable (D : Hotel S G)

/-- **Copies are free, for single matrices.**  `K` does not depend on `n`. -/
theorem op_copies_free (hS : Nonempty S) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∃ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ M in lateOp G, ∀ v : Mat M.1,
      ∑ i : Fin n, esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) v)
          ≤ K * esqOne (Lamps.fam M D.s) v + ε * msq v ∧
        ∀ i : Fin n, mnorm (avgLin M.2 (D.Lam q i) v - v)
          ≤ C * √(esqOne (Lamps.fam M D.s) v) + ε * mnorm v := by
  obtain ⟨K, hK, h⟩ := (allLists G).copies_free D hS
  refine ⟨K, hK, fun n => ?_⟩
  obtain ⟨q, hq⟩ := h n
  obtain ⟨C, hC, hn⟩ := (allLists G).near_Lam D hS n q
  refine ⟨q, C, hC, fun ε hε => ?_⟩
  filter_upwards [hq ε hε, hn ε hε] with M h1 h2 v
  obtain ⟨r, y, hr, hy, hvr, rfl⟩ := exists_unit v
  have hs : msq (r • y) = r ^ 2 := by rw [← mnorm_sq, hvr]
  have hP : lnorm (fun _ : Unit => y) ≤ 1 := (lnorm_unit y).trans_le hy
  constructor
  · have h3 := h1 Unit (fun _ => y) hP
    have e1 : ∀ i : Fin n, esq (Lamps.fam M fun t => D.copy i (D.s t)) (act M.2 (fun _ : Unit => y) (D.Lam q i))
        = esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) y) := fun i => by
      rw [act_eq]; exact esqOne_eq _ _
    have e2 : ∀ i : Fin n, esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) (r • y))
        = r ^ 2 * esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) y) := fun i => by
      rw [avgLin_rsmul, esqOne_rsmul]
    rw [Finset.sum_congr rfl fun i _ => e1 i, esqOne_eq (Lamps.fam M D.s) y] at h3
    rw [Finset.sum_congr rfl fun i _ => e2 i, ← Finset.mul_sum, hs, esqOne_rsmul (Lamps.fam M D.s) r y]
    exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg r)).trans_eq (by ring)
  · intro i
    have h3 := h2 i Unit (fun _ => y) hP
    have e1 : lnorm (act M.2 (fun _ : Unit => y) (D.Lam q i) - fun _ => y) = mnorm (avgLin M.2 (D.Lam q i) y - y) := by
      rw [act_eq]; exact lnorm_unit (avgLin M.2 (D.Lam q i) y - y)
    have e2 : energy (Lamps.fam M D.s) (fun _ : Unit => y) = √(esqOne (Lamps.fam M D.s) y) := by
      rw [energy, esqOne_eq]
    rw [e1, e2] at h3
    rw [avgLin_rsmul, ← smul_sub, mnorm_rsmul r (avgLin M.2 (D.Lam q i) y - y), abs_of_nonneg hr, hvr,
      esqOne_rsmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
    exact (mul_le_mul_of_nonneg_left h3 hr).trans_eq (by ring)

/-- A program moves a matrix by at most a constant times its energy. -/
theorem op_ctl {g : G} (hg : g ∈ D.A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in lateOp G, ∀ v : Mat M.1,
    mnorm (conjLin (M.2 g) v - v) ≤ C * √(esqOne (Lamps.fam M D.s) v) + ε * mnorm v := by
  obtain ⟨C, hC, h⟩ := Lamps.exists_ctl hg
  refine ⟨C, hC, fun ε hε => ?_⟩
  filter_upwards [(allLists G).ctl hC h hε] with M h1 v
  obtain ⟨r, y, hr, hy, hvr, rfl⟩ := exists_unit v
  have h3 := h1 Unit (fun _ => y) ((lnorm_unit y).trans_le hy)
  have e1 : lnorm (lconj (M.2 g) (fun _ : Unit => y) - fun _ => y) = mnorm (conjLin (M.2 g) y - y) :=
    lnorm_unit (conjLin (M.2 g) y - y)
  have e2 : energy (Lamps.fam M D.s) (fun _ : Unit => y) = √(esqOne (Lamps.fam M D.s) y) := by
    rw [energy, esqOne_eq]
  rw [e1, e2] at h3
  rw [conjLin_rsmul, ← smul_sub, mnorm_rsmul r (conjLin (M.2 g) y - y), abs_of_nonneg hr, hvr,
    esqOne_rsmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  exact (mul_le_mul_of_nonneg_left h3 hr).trans_eq (by ring)

/-- Products that are equal in the group act nearly equally on every matrix. -/
theorem op_eq {g k g' k' : G} (h : g * k = g' * k') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G, ∀ v : Mat M.1,
    mnorm (conjLin (M.2 g) (conjLin (M.2 k) v) - conjLin (M.2 g') (conjLin (M.2 k') v)) ≤ ε * mnorm v := by
  filter_upwards [(allLists G).eq_of_mul_eq h hε] with M h1 v
  obtain ⟨r, y, hr, hy, hvr, rfl⟩ := exists_unit v
  have h3 := h1 Unit (fun _ => y) ((lnorm_unit y).trans_le hy)
  have e1 : lnorm (lconj (M.2 g) (lconj (M.2 k) fun _ : Unit => y) - lconj (M.2 g') (lconj (M.2 k') fun _ => y))
      = mnorm (conjLin (M.2 g) (conjLin (M.2 k) y) - conjLin (M.2 g') (conjLin (M.2 k') y)) :=
    lnorm_unit (conjLin (M.2 g) (conjLin (M.2 k) y) - conjLin (M.2 g') (conjLin (M.2 k') y))
  rw [e1] at h3
  rw [conjLin_rsmul (M.2 k), conjLin_rsmul (M.2 g), conjLin_rsmul (M.2 k'), conjLin_rsmul (M.2 g'), ← smul_sub,
    mnorm_rsmul r (conjLin (M.2 g) (conjLin (M.2 k) y) - conjLin (M.2 g') (conjLin (M.2 k') y)), abs_of_nonneg hr, hvr]
  exact (mul_le_mul_of_nonneg_left h3 hr).trans_eq (by ring)

end

end GroupApproximation.TwoTapes.Hotel
