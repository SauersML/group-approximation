import GroupApproximation.TwoTapes.Hotel.CopiesModels

/-!
# Counting quiet matrices: the doubled space is quiet

Steps 3 and 4 of the proof that the group is not MF.  Let `E_i` be the energy in room `i`, `Λ_i` the averages of
"Copies are free", and `x'` the switch of another room `k`.  In a model that is good in operator norm:

* `op_doubled_quiet` (Step 3): if `Λ_i v` and `Λ_i w` are quiet in room `i`, then so is `Λ_i v + x' Λ_i w`.  Here
  `x'` is a factor on the left and does not act as a move;
* `op_look` (Step 4): what is quiet in room `i` is quiet for the programs, when we look at it from room `i`.
-/

open Filter Matrix
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### One model -/

section One

variable {d : ℕ}

theorem msq_add_le (x y : Mat d) : msq (x + y) ≤ 2 * msq x + 2 * msq y := by
  have h1 := pow_le_pow_left₀ (mnorm_nonneg _) (mnorm_add_le x y) 2
  rw [mnorm_sq] at h1
  rw [← mnorm_sq x, ← mnorm_sq y]
  linarith [two_mul_le_add_sq (mnorm x) (mnorm y), add_sq (mnorm x) (mnorm y)]

theorem mnorm_norm_mul_le (E X : Mat d) : mnorm (E * X) ≤ ‖E‖ * mnorm X := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (norm_nonneg _) (mnorm_nonneg _), ?_⟩
  rw [mul_pow, mnorm_sq]
  exact msq_norm_mul_le E X

theorem mnorm_conjLin (g : UMat d) (x : Mat d) : mnorm (conjLin g x) = mnorm x :=
  congrArg Real.sqrt (msq_conj g x)

/-- A move that nearly commutes with a unitary matrix `y` moves `y b` nearly as much as `b`. -/
theorem mnorm_move_mul_le (g y : UMat d) (b : Mat d) :
    mnorm (conjLin g ((y : Mat d) * b) - (y : Mat d) * b)
      ≤ mnorm (conjLin g b - b) + ‖(g : Mat d) * (y : Mat d) - (y : Mat d) * (g : Mat d)‖ * mnorm b := by
  obtain ⟨E, hE⟩ : ∃ E : Mat d, E = (g : Mat d) * (y : Mat d) - (y : Mat d) * (g : Mat d) := ⟨_, rfl⟩
  have e : conjLin g ((y : Mat d) * b) - (y : Mat d) * b
      = (y : Mat d) * (conjLin g b - b) + E * (b * (g : Mat d)ᴴ) := by
    show (g : Mat d) * ((y : Mat d) * b) * (g : Mat d)ᴴ - (y : Mat d) * b
      = (y : Mat d) * ((g : Mat d) * b * (g : Mat d)ᴴ - b) + E * (b * (g : Mat d)ᴴ)
    rw [hE]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h1 : mnorm ((y : Mat d) * (conjLin g b - b)) = mnorm (conjLin g b - b) :=
    congrArg Real.sqrt (msq_unitary_mul y _)
  have h2 : mnorm (b * (g : Mat d)ᴴ) = mnorm b := by
    rw [← coe_inv_eq]
    exact congrArg Real.sqrt (msq_mul_unitary b g⁻¹)
  have h3 := mnorm_norm_mul_le E (b * (g : Mat d)ᴴ)
  rw [h2] at h3
  rw [e, ← hE, ← h1]
  exact (mnorm_add_le _ _).trans (add_le_add le_rfl h3)

theorem mnorm_disp_le (g : UMat d) (b : Mat d) : mnorm (conjLin g b - b) ≤ 2 * mnorm b := by
  rw [← lnorm_unit (conjLin g b - b), ← lnorm_unit b]
  exact lnorm_disp_le g fun _ : Unit => b

/-- The square of a small change. -/
theorem sq_le_of_le_add {p r m ε : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hp2 : p ≤ 2 * m) (h : r ≤ p + ε * m) : r ^ 2 ≤ p ^ 2 + 5 * ε * m ^ 2 := by
  have h1 : r ^ 2 ≤ (p + ε * m) ^ 2 := pow_le_pow_left₀ hr h 2
  have h2 : p * (ε * m) ≤ 2 * m * (ε * m) := mul_le_mul_of_nonneg_right hp2 (mul_nonneg hε hm)
  have h3 : ε * (ε * m ^ 2) ≤ 1 * (ε * m ^ 2) :=
    mul_le_mul_of_nonneg_right hε1 (mul_nonneg hε (sq_nonneg m))
  calc r ^ 2 ≤ (p + ε * m) ^ 2 := h1
    _ = p ^ 2 + 2 * (p * (ε * m)) + ε * (ε * m ^ 2) := by ring
    _ ≤ p ^ 2 + 2 * (2 * m * (ε * m)) + 1 * (ε * m ^ 2) := by linarith
    _ = p ^ 2 + 5 * ε * m ^ 2 := by ring

variable {S : Type} [Fintype S]

/-- A unitary factor on the left that nearly commutes with the moves of a family changes the energy little. -/
theorem esqOne_mul_le (g : S → UMat d) (y : UMat d) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : ∀ t, ‖(g t : Mat d) * (y : Mat d) - (y : Mat d) * (g t : Mat d)‖ ≤ ε) (b : Mat d) :
    esqOne g ((y : Mat d) * b) ≤ esqOne g b + 5 * Fintype.card S * ε * msq b := by
  have h1 : ∀ t, msq (conjLin (g t) ((y : Mat d) * b) - (y : Mat d) * b)
      ≤ msq (conjLin (g t) b - b) + 5 * ε * msq b := fun t => by
    rw [← mnorm_sq (conjLin (g t) ((y : Mat d) * b) - (y : Mat d) * b), ← mnorm_sq (conjLin (g t) b - b),
      ← mnorm_sq b]
    exact sq_le_of_le_add (mnorm_nonneg _) (mnorm_nonneg _) hε hε1 (mnorm_disp_le _ _)
      ((mnorm_move_mul_le (g t) y b).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h t) (mnorm_nonneg _))))
  calc esqOne g ((y : Mat d) * b) ≤ ∑ t, (msq (conjLin (g t) b - b) + 5 * ε * msq b) :=
        Finset.sum_le_sum fun t _ => h1 t
    _ = esqOne g b + 5 * Fintype.card S * ε * msq b := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, esqOne]
        ring

theorem esqOne_add_le (g : S → UMat d) (a b : Mat d) : esqOne g (a + b) ≤ 2 * esqOne g a + 2 * esqOne g b := by
  rw [esqOne, esqOne, esqOne, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have e : conjLin (g t) (a + b) - (a + b) = (conjLin (g t) a - a) + (conjLin (g t) b - b) := by
    rw [map_add]; abel
  rw [e]
  exact msq_add_le _ _

/-- Averages do not lengthen matrices. -/
theorem msq_avgLin_le {G : Type} [Group G] (φ : G → UMat d) {a : MonoidAlgebra ℝ G} (h : IsAvg a) (v : Mat d) :
    msq (avgLin φ a v) ≤ msq v := by
  have h1 := lnorm_act_avg_le φ (fun _ : Unit => v) h
  rw [act_eq, lnorm_unit v] at h1
  have h2 : mnorm (avgLin φ a v) ≤ mnorm v := (lnorm_unit (avgLin φ a v)).symm.trans_le h1
  rw [← mnorm_sq (avgLin φ a v), ← mnorm_sq v]
  exact pow_le_pow_left₀ (mnorm_nonneg _) h2 2

end One

/-! ### Good models -/

variable {S G : Type} [Fintype S] [Group G] (D : Hotel S G)

/-- Elements that commute have matrices that nearly commute. -/
theorem lateOp_commute {g h : G} (hc : Commute g h) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G,
    ‖(M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1)‖ ≤ ε := by
  filter_upwards [lateOp_mul g h (half_pos hε), lateOp_mul h g (half_pos hε)] with M h1 h2
  rw [hc.eq, norm_sub_rev] at h1
  have e : (M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1)
      = ((M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 (h * g) : Mat M.1))
        + ((M.2 (h * g) : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1)) := by abel
  rw [e]
  linarith [norm_add_le ((M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 (h * g) : Mat M.1))
    ((M.2 (h * g) : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1))]

/-- **Step 3.**  The doubled space is quiet in room `i`.  The third hypothesis is the result of Step 2: the two
parts of `Λ_i v + x' Λ_i w` do not cancel. -/
theorem op_doubled_quiet (hS : Nonempty S) (n q k : ℕ) (hk : ∀ i : Fin n, k ≠ i) {l : ℝ} (hl : 0 < l) :
    ∀ᶠ M in lateOp G, ∀ (i : Fin n) (v w : Mat M.1),
      esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) v) ≤ l / 12 * msq v →
      esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) w) ≤ l / 12 * msq w →
      msq v + msq w ≤ 4 * msq (avgLin M.2 (D.Lam q i) v + (M.2 (D.sw k) : Mat M.1) * avgLin M.2 (D.Lam q i) w) →
      esqOne (Lamps.fam M fun t => D.copy i (D.s t))
          (avgLin M.2 (D.Lam q i) v + (M.2 (D.sw k) : Mat M.1) * avgLin M.2 (D.Lam q i) w)
        ≤ 3 / 4 * l * msq (avgLin M.2 (D.Lam q i) v + (M.2 (D.sw k) : Mat M.1) * avgLin M.2 (D.Lam q i) w) := by
  have hc : (0 : ℝ) < 480 * Fintype.card S + 1 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (l / (480 * Fintype.card S + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min one_pos (div_pos hl hc)
  have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have hεl : 480 * Fintype.card S * ε ≤ l := by
    have h1 : ε * (480 * Fintype.card S + 1) ≤ l := (le_div_iff₀ hc).1 (hε ▸ min_le_right _ _)
    linarith
  have h := (eventually_all (ι := Fin n × S)).2 fun p =>
    lateOp_commute (D.copy_comm_sw (hk p.1) (D.s_mem p.2)) hε0
  filter_upwards [h] with M hM i v w hv hw hvw
  obtain ⟨g, hg⟩ : ∃ g, g = Lamps.fam M fun t => D.copy i (D.s t) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = avgLin M.2 (D.Lam q i) v := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = avgLin M.2 (D.Lam q i) w := ⟨_, rfl⟩
  have hbw : msq b ≤ msq w := by rw [hb]; exact msq_avgLin_le M.2 (D.isAvg_Lam q i hS) w
  rw [← hg, ← ha] at hv
  rw [← hg, ← hb] at hw
  rw [← ha, ← hb] at hvw
  rw [← hg, ← ha, ← hb]
  have h1 := esqOne_mul_le g (M.2 (D.sw k)) hε0.le hε1 (fun t => by rw [hg]; exact hM (i, t)) b
  have h2 := esqOne_add_le g a ((M.2 (D.sw k) : Mat M.1) * b)
  have h3 : 5 * Fintype.card S * ε * msq b ≤ l / 96 * msq w :=
    mul_le_mul (by linarith) hbw (msq_nonneg _) (by positivity)
  have h4 := msq_nonneg v
  have h6 := mul_le_mul_of_nonneg_left hvw hl.le
  have h7 := mul_nonneg hl.le h4
  linarith

/-- **Step 4.**  Look from room `i`: what the program `s` does to `σ p_i u` is what its copy in room `i` does
to `u`. -/
theorem op_look (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G, ∀ (i : Fin n) (u : Mat M.1),
    esqOne (Lamps.fam M D.s) (conjLin (M.2 (D.σ * D.p i)) u)
      ≤ esqOne (Lamps.fam M fun t => D.copy i (D.s t)) u + ε * msq u := by
  have hc : (0 : ℝ) < 5 * Fintype.card S + 1 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (5 * Fintype.card S + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (div_pos hε hc)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδε : Fintype.card S * (5 * δ) ≤ ε := by
    have h1 : δ * (5 * Fintype.card S + 1) ≤ ε := (le_div_iff₀ hc).1 (hδ ▸ min_le_right _ _)
    linarith
  have h := (eventually_all (ι := Fin n × S)).2 fun p => op_eq (D.view p.1 (D.s p.2)) hδ0
  filter_upwards [h] with M hM i u
  have h1 : ∀ t, msq (conjLin (M.2 (D.s t)) (conjLin (M.2 (D.σ * D.p i)) u) - conjLin (M.2 (D.σ * D.p i)) u)
      ≤ msq (conjLin (M.2 (D.copy i (D.s t))) u - u) + 5 * δ * msq u := fun t => by
    have h2 : mnorm (conjLin (M.2 (D.s t)) (conjLin (M.2 (D.σ * D.p i)) u)
        - conjLin (M.2 (D.σ * D.p i)) (conjLin (M.2 (D.copy i (D.s t))) u)) ≤ δ * mnorm u := hM (i, t) u
    have h3 := mnorm_add_le (conjLin (M.2 (D.s t)) (conjLin (M.2 (D.σ * D.p i)) u)
        - conjLin (M.2 (D.σ * D.p i)) (conjLin (M.2 (D.copy i (D.s t))) u))
      (conjLin (M.2 (D.σ * D.p i)) (conjLin (M.2 (D.copy i (D.s t))) u - u))
    have e : conjLin (M.2 (D.s t)) (conjLin (M.2 (D.σ * D.p i)) u)
          - conjLin (M.2 (D.σ * D.p i)) (conjLin (M.2 (D.copy i (D.s t))) u)
          + conjLin (M.2 (D.σ * D.p i)) (conjLin (M.2 (D.copy i (D.s t))) u - u)
        = conjLin (M.2 (D.s t)) (conjLin (M.2 (D.σ * D.p i)) u) - conjLin (M.2 (D.σ * D.p i)) u := by
      rw [map_sub]; abel
    rw [e, mnorm_conjLin (M.2 (D.σ * D.p i)) (conjLin (M.2 (D.copy i (D.s t))) u - u)] at h3
    rw [← mnorm_sq (conjLin (M.2 (D.s t)) (conjLin (M.2 (D.σ * D.p i)) u) - conjLin (M.2 (D.σ * D.p i)) u),
      ← mnorm_sq (conjLin (M.2 (D.copy i (D.s t))) u - u), ← mnorm_sq u]
    exact sq_le_of_le_add (mnorm_nonneg _) (mnorm_nonneg _) hδ0.le hδ1 (mnorm_disp_le _ _)
      (h3.trans (by linarith))
  have h2 := Finset.sum_le_sum fun (t : S) (_ : t ∈ Finset.univ) => h1 t
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h2
  exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδε (msq_nonneg u)))

end

end GroupApproximation.TwoTapes.Hotel
