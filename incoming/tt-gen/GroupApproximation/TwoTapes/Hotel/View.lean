import GroupApproximation.TwoTapes.Hotel.Hidden

/-!
# Lists and mixtures

Everything here is about matrices of one size; no group is mentioned.

* `esq_hidden_le`, `lnorm_hidden_sub_le`: the list `H(Y)` moves at most six times as much as `Y`;
* `energy_carry`, `energy_family_le`: energies seen from another place, and for another family of unitaries;
* `energy_drop_le`: the mixture without the room `i` sees the other rooms only;
* `avg_le_sc_lavg`: the score of a mixture is at least the average score of its parts, since one rule must serve them all;
* `sc_lavg_le_avg`: for a mixture in the place of the first player the score is at most the average score.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

section lists

variable {d : ℕ} {ι ι' κ μ ν τ σ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype τ] [Fintype σ]

/-! ### The list with the hidden switches -/

/-- Unitaries that hardly move the switches move `H(Y)` at most six times as much as `Y`. -/
theorem esq_hidden_le (u : σ → UMat d) (x : κ → UMat d) {Y : ι → Mat d} (hY : Full Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t e, mnorm (((u t * x e * (u t)⁻¹ : UMat d) : Mat d) - (x e : Mat d)) ≤ δ) :
    esq u (hidden x Y) ≤ 45 * esq u Y + 5 * Fintype.card σ * δ ^ 2 := by
  have h1 : ∀ t, lsq (lconj (u t) (hidden x Y) - hidden x Y) ≤ 45 * lsq (lconj (u t) Y - Y) + 5 * δ ^ 2 := by
    intro t
    have h2 := hidden_close (hY.lconj (u t)).bdd hY.bdd hδ (h t)
    rw [← lconj_hidden] at h2
    have h3 := pow_le_pow_left₀ (lnorm_nonneg _) h2 2
    rw [lnorm_sq] at h3
    rw [← lnorm_sq (lconj (u t) Y - Y)]
    nlinarith [sq_nonneg (3 * lnorm (lconj (u t) Y - Y) - 2 * δ)]
  calc esq u (hidden x Y) ≤ ∑ t, (45 * lsq (lconj (u t) Y - Y) + 5 * δ ^ 2) := Finset.sum_le_sum fun t _ => h1 t
    _ = 45 * esq u Y + 5 * Fintype.card σ * δ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, esq]
        ring

/-- `H(Y)` is Lipschitz in the list `Y` that hangs in the rooms. -/
theorem lnorm_hidden_sub_le (x : κ → UMat d) {Y Y' : ι → Mat d} (hY : Full Y) (hY' : Full Y') :
    lnorm (hidden x Y - hidden x Y') ≤ 6 * lnorm (Y - Y') := by
  have h0 : mnorm (0 : Mat d) = 0 := by rw [mnorm, show msq (0 : Mat d) = 0 by simp [msq], Real.sqrt_zero]
  have h := hidden_close (x := x) (x' := x) hY.bdd hY'.bdd le_rfl fun e => by rw [sub_self, h0]
  rwa [zero_add] at h

/-! ### Energies seen from another place -/

/-- What `u` does to a list that was carried by `v`, `v⁻¹ u v` does to the list before. -/
theorem lsq_carry (u v : UMat d) (Z : ι → Mat d) :
    lsq (lconj u (lconj v Z) - lconj v Z) = lsq (lconj (v⁻¹ * u * v) Z - Z) := by
  have e : v * (v⁻¹ * u * v) = u * v := by group
  rw [← lsq_lconj v (lconj (v⁻¹ * u * v) Z - Z), lconj_sub, ← lconj_mul u v, ← lconj_mul v (v⁻¹ * u * v), e]

theorem lnorm_carry (u v : UMat d) (Z : ι → Mat d) :
    lnorm (lconj u (lconj v Z) - lconj v Z) = lnorm (lconj (v⁻¹ * u * v) Z - Z) :=
  congrArg Real.sqrt (lsq_carry u v Z)

theorem energy_carry (u : σ → UMat d) (v : UMat d) (Z : ι → Mat d) :
    energy u (lconj v Z) = energy (fun t => v⁻¹ * u t * v) Z := by
  have h : esq u (lconj v Z) = esq (fun t => v⁻¹ * u t * v) Z :=
    Finset.sum_congr rfl fun t _ => lsq_carry (u t) v Z
  rw [energy, energy, h]

/-- A unitary matrix moves two lists with the same covariance equally far. -/
theorem lnorm_move_congr (w : UMat d) {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) :
    lnorm (lconj w X - X) = lnorm (lconj w Y - Y) := by
  have h1 := esq_congr (fun _ : Unit => w) h
  simp only [esq, Fintype.sum_unique] at h1
  rw [lnorm, lnorm, h1]

/-- Two families of unitaries that act alike give nearly the same energy. -/
theorem energy_family_le (u v : σ → UMat d) (Z : ι → Mat d) {r : ℝ}
    (h : ∀ t, lnorm (lconj (u t) Z - lconj (v t) Z) ≤ r) :
    energy u Z ≤ energy v Z + Fintype.card σ * r := by
  have e : edisp u Z - edisp v Z = lcat fun t => lconj (u t) Z - lconj (v t) Z := by
    ext p : 1; simp only [edisp, lcat, Pi.sub_apply]; abel
  have h1 := lnorm_le_add (edisp u Z) (edisp v Z)
  rw [← energy_eq, ← energy_eq, e] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have h2 : lsq (lcat fun t => lconj (u t) Z - lconj (v t) Z) = 0 := by
      rw [lsq_lcat]; exact Finset.sum_eq_zero fun t _ => (hσ.false t).elim
    rw [lnorm, h2, Real.sqrt_zero, Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
  · obtain ⟨t₀⟩ := hσ
    have hr : 0 ≤ r := (lnorm_nonneg _).trans (h t₀)
    have hc : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.2 ⟨t₀⟩
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Nat.cast_nonneg _) hr, ?_⟩
    rw [lsq_lcat]
    calc ∑ t, lsq (lconj (u t) Z - lconj (v t) Z) ≤ ∑ _t : σ, r ^ 2 := Finset.sum_le_sum fun t _ => by
          rw [← lnorm_sq]; exact pow_le_pow_left₀ (lnorm_nonneg _) (h t) 2
      _ = Fintype.card σ * r ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card σ * Fintype.card σ) * r ^ 2 := by
          have h3 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Fintype.card σ := by nlinarith
          exact mul_le_mul_of_nonneg_right h3 (sq_nonneg r)
      _ = (Fintype.card σ * r) ^ 2 := by ring

/-- The energy of a mixture without the room `i` sees the other rooms only. -/
theorem energy_drop_le [DecidableEq κ] (u : σ → UMat d) (X : κ → ι → Mat d) (i : κ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, j ≠ i → energy u (X j) ≤ r) : energy u (wcat (dropAmp i) X) ≤ r := by
  rw [energy, esq_congr u (cov_drop X i)]
  exact energy_lavg_le u hr fun j => h j.1 j.2

/-- Rotating the lists rotates their mixture. -/
theorem cov_wcat_congr {c : κ → ℝ} {X : κ → ι → Mat d} {X' : κ → ι' → Mat d} (h : ∀ k, cov (X k) = cov (X' k)) :
    cov (wcat c X) = cov (wcat c X') := by
  rw [wcat, wcat, cov_lcat, cov_lcat]
  exact Finset.sum_congr rfl fun k _ => by rw [cov_rsmul, cov_rsmul, h k]

theorem cov_lavg_congr {X : κ → ι → Mat d} {X' : κ → ι' → Mat d} (h : ∀ k, cov (X k) = cov (X' k)) :
    cov (lavg X) = cov (lavg X') := by
  rw [cov_lavg, cov_lavg]
  exact Finset.sum_congr rfl fun k _ => by rw [h k]

theorem lsym_wcat {c : κ → ℝ} {X : κ → ι → Mat d} (h : ∀ k, LSym (X k)) : LSym (wcat c X) :=
  LSym.lcat fun k => (h k).rsmul (c k)

/-! ### Mixtures and the score -/

/-- One rule must serve all: the score of a mixture is at least the average score of its parts. -/
theorem avg_le_sc_lavg [Nonempty μ] {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (D : μ → ν → Mat d) :
    (Fintype.card μ : ℝ)⁻¹ * ∑ k, sc v a (cov (D k)) ≤ sc v a (cov (lavg D)) := by
  have hc : (0 : ℝ) < Fintype.card μ := Nat.cast_pos.2 Fintype.card_pos
  have hone : ∑ _k : μ, (Fintype.card μ : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h2 := (score_concave (R := fun i => Rm (v i)) hv.pos).le_map_sum (t := Finset.univ)
    (w := fun _ : μ => (Fintype.card μ : ℝ)⁻¹) (p := fun k => cov (D k))
    (fun _ _ => inv_nonneg.2 hc.le) hone fun k _ => cov_posSemidef (D k)
  simp only [smul_eq_mul] at h2
  rw [cov_lavg, Finset.mul_sum]
  exact h2

/-- For a mixture in the place of the first player the score is at most the average score. -/
theorem sc_lavg_le_avg [Nonempty μ] {X : μ → ι → Mat d} {a : ι → ℝ} (hX : ∀ k, IsOrth (X k) a)
    {v : ν → Mat d} {b : ν → ℝ} (hv : IsOrth v b) (hvX : cov v = cov (lavg X))
    {w : τ → Mat d} {c : τ → ℝ} (hw : IsOrth w c) :
    sc v b (cov w) ≤ (Fintype.card μ : ℝ)⁻¹ * ∑ k, sc (X k) a (cov w) := by
  have hc : (0 : ℝ) < Fintype.card μ := Nat.cast_pos.2 Fintype.card_pos
  have h1 := avg_le_sc_lavg hw X
  have h2 : ∀ k, sc w c (cov (X k)) = d - sc (X k) a (cov w) := fun k => by linarith [sc_recip (hX k) hw]
  simp only [h2] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ hc.ne'] at h1
  have h3 := sc_recip hv hw
  rw [hvX] at h3
  linarith

end lists

end

end GroupApproximation.TwoTapes.Hotel
