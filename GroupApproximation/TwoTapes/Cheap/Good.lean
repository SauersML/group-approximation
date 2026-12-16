import GroupApproximation.TwoTapes.Cheap.Copies
import GroupApproximation.TwoTapes.Cheap.Count

/-!
# In good models `c` is close to `1`

* `Good D m n q ε M`: the relations of the group that the count uses hold in the model `M` up to `ε`, also for the functions
  `low`, `mid`, `far`, `off`, `top` of the distance of `c` from `1`;
* `late_good`: this holds in every model that is good enough in operator norm;
* `late_close`: **in every model that is good enough in operator norm, the matrix of `c` is as close to `1` as we like.**

The order of the choices: `K` from "copies are free"; the number `n` of rooms; the averages `Λ_i`; the level `l = k ^ 2` of the
noise; the error `ε`; the model.
-/

open Filter Matrix
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Cheap

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {S G : Type} [Fintype S] [Group G]

/-- The coefficients of an average are not negative and have the sum `1`. -/
theorem wt_of_isAvg {a : MonoidAlgebra ℝ G} (h : IsAvg a) : wt a = 1 := by
  obtain ⟨h1, h2⟩ := h.convex
  rw [MonoidAlgebra.lift_apply] at h2
  have h3 : ∑ g ∈ a.coeff.support, a.coeff g = 1 := by simpa [Finsupp.sum] using h2
  rw [wt, ← h3]
  exact Finset.sum_congr rfl fun g _ => abs_of_nonneg (h1 g)

/-- The relations that the count uses, up to `ε`. -/
structure Good (D : Doubled S G) (m : Moves D.R) (n q : ℕ) (ε : ℝ) (M : Model G) : Prop where
  s_mid : ∀ t, ‖loc (M.2 D.c) mid * (M.2 (D.R.s t) : Mat M.1) - (M.2 (D.R.s t) : Mat M.1) * loc (M.2 D.c) mid‖ ≤ ε
  s_far : ∀ t, ‖loc (M.2 D.c) far * (M.2 (D.R.s t) : Mat M.1) - (M.2 (D.R.s t) : Mat M.1) * loc (M.2 D.c) far‖ ≤ ε
  s_top : ∀ t, ‖loc (M.2 D.c) top * (M.2 (D.R.s t) : Mat M.1) - (M.2 (D.R.s t) : Mat M.1) * loc (M.2 D.c) top‖ ≤ ε
  s_off : ∀ t, ‖loc (M.2 D.c) off * (M.2 (D.R.s t) : Mat M.1) - (M.2 (D.R.s t) : Mat M.1) * loc (M.2 D.c) off‖ ≤ ε
  low_x₁ : ‖loc (M.2 D.c) low * (M.2 (D.x n) : Mat M.1) - (M.2 (D.x n) : Mat M.1) * loc (M.2 D.c) low‖ ≤ ε
  low_x₂ : ‖loc (M.2 D.c) low * (M.2 (D.x (n + 1)) : Mat M.1)
    - (M.2 (D.x (n + 1)) : Mat M.1) * loc (M.2 D.c) low‖ ≤ ε
  low_g : ∀ i : Fin n, ‖loc (M.2 D.c) low * (M.2 ((D.g i)⁻¹) : Mat M.1)
    - (M.2 ((D.g i)⁻¹) : Mat M.1) * loc (M.2 D.c) low‖ ≤ ε
  low_Lam : ∀ (i : Fin n), ∀ h ∈ (m.Lam q i).coeff.support,
    ‖loc (M.2 D.c) low * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * loc (M.2 D.c) low‖ ≤ ε
  low_τ : ‖loc (M.2 D.c) low * (M.2 D.τ : Mat M.1) - (M.2 D.τ : Mat M.1) * loc (M.2 D.c) (fun t => low (dbl t))‖ ≤ ε
  top_τ : ‖loc (M.2 D.c) top * (M.2 D.τ : Mat M.1) - (M.2 D.τ : Mat M.1) * loc (M.2 D.c) (fun t => top (dbl t))‖ ≤ ε
  r_x₁ : ∀ p : Fin n × S, ‖(M.2 (D.pr p.1 p.2) : Mat M.1) * (M.2 (D.x n) : Mat M.1)
    - (M.2 (D.x n) : Mat M.1) * (M.2 (D.pr p.1 p.2) : Mat M.1)‖ ≤ ε
  r_x₂ : ∀ p : Fin n × S, ‖(M.2 (D.pr p.1 p.2) : Mat M.1) * (M.2 (D.x (n + 1)) : Mat M.1)
    - (M.2 (D.x (n + 1)) : Mat M.1) * (M.2 (D.pr p.1 p.2) : Mat M.1)‖ ≤ ε
  look : ∀ (p : Fin n × S) (v : Mat M.1), mnorm (conjLin (M.2 (D.R.s p.2)) (conjLin (M.2 ((D.g p.1)⁻¹)) v)
    - conjLin (M.2 ((D.g p.1)⁻¹)) (conjLin (M.2 (D.pr p.1 p.2)) v)) ≤ ε * mnorm v
  look_τ : ∀ (t : S) (v : Mat M.1), mnorm (conjLin (M.2 (D.R.s t)) (conjLin (M.2 D.τ) v)
    - conjLin (M.2 D.τ) (conjLin (M.2 (D.R.s t)) v)) ≤ ε * mnorm v
  own₁ : ‖(M.2 (D.chk n) : Mat M.1) * (M.2 (D.x n) : Mat M.1)
    - (M.2 (D.x n) : Mat M.1) * ((M.2 D.c : Mat M.1) * (M.2 (D.chk n) : Mat M.1))‖ ≤ ε
  own₂ : ‖(M.2 (D.chk (n + 1)) : Mat M.1) * (M.2 (D.x (n + 1)) : Mat M.1)
    - (M.2 (D.x (n + 1)) : Mat M.1) * ((M.2 D.c : Mat M.1) * (M.2 (D.chk (n + 1)) : Mat M.1))‖ ≤ ε
  other₁ : ‖(M.2 (D.chk n) : Mat M.1) * (M.2 (D.x (n + 1)) : Mat M.1)
    - (M.2 (D.x (n + 1)) : Mat M.1) * (M.2 (D.chk n) : Mat M.1)‖ ≤ ε
  other₂ : ‖(M.2 (D.chk (n + 1)) : Mat M.1) * (M.2 (D.x n) : Mat M.1)
    - (M.2 (D.x n) : Mat M.1) * (M.2 (D.chk (n + 1)) : Mat M.1)‖ ≤ ε

/-- Good enough models are good. -/
theorem late_good (D : Doubled S G) (m : Moves D.R) (n q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in lateOp G, Good D m n q ε M := by
  have hs : ∀ t, Commute (D.R.s t) D.c := fun t => (D.c_mem _ (D.R.s_mem t)).symm
  have n1 : ∀ i : Fin n, n ≠ (i : ℕ) := fun i => i.2.ne'
  have n2 : ∀ i : Fin n, n + 1 ≠ (i : ℕ) := fun i => (Nat.lt_succ_of_lt i.2).ne'
  have n3 : n + 1 ≠ n := by omega
  have a1 := (eventually_all (ι := S)).2 fun t => late_loc_comm (hs t) mid_cont.continuousOn hε
  have a2 := (eventually_all (ι := S)).2 fun t => late_loc_comm (hs t) far_cont.continuousOn hε
  have a3 := (eventually_all (ι := S)).2 fun t => late_loc_comm (hs t) top_cont.continuousOn hε
  have a4 := (eventually_all (ι := S)).2 fun t => late_loc_comm (hs t) off_cont.continuousOn hε
  have a5 := late_loc_comm (D.c_x n).symm low_cont.continuousOn hε
  have a5' := late_loc_comm (D.c_x (n + 1)).symm low_cont.continuousOn hε
  have a6 := (eventually_all (ι := Fin n)).2 fun i =>
    late_loc_comm (D.c_g i).symm.inv_left low_cont.continuousOn hε
  have a7 : ∀ᶠ M in lateOp G, ∀ (i : Fin n), ∀ h ∈ (m.Lam q i).coeff.support,
      ‖loc (M.2 D.c) low * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * loc (M.2 D.c) low‖ ≤ ε :=
    (eventually_all (ι := Fin n)).2 fun i => (eventually_all_finset (m.Lam q i).coeff.support).2 fun h hh =>
      late_loc_comm (D.c_mem h (m.support_Lam q i h hh)).symm low_cont.continuousOn hε
  have a8 := late_loc_dbl D.dbl low_cont.continuousOn hε
  have a9 := late_loc_dbl D.dbl top_cont.continuousOn hε
  have a10 := (eventually_all (ι := Fin n × S)).2 fun p => lateOp_commute (D.pr_comm (n1 p.1) p.2) hε
  have a10' := (eventually_all (ι := Fin n × S)).2 fun p => lateOp_commute (D.pr_comm (n2 p.1) p.2) hε
  have a11 := (eventually_all (ι := Fin n × S)).2 fun p => op_eq (D.view p.1 p.2) hε
  have a12 := (eventually_all (ι := S)).2 fun t => op_eq (D.τ_view t) hε
  have a13 := late_mul_eq (D.chk_x n) hε
  have a13' := late_mul_eq (D.chk_x (n + 1)) hε
  have a14 := lateOp_commute (D.chk_comm n3) hε
  have a15 := lateOp_commute (D.chk_comm n3.symm) hε
  filter_upwards [a1, a2, a3, a4, a5, a5', a6, a7, a8, a9, a10, a10', a11, a12, a13, a13', a14, a15]
    with M b1 b2 b3 b4 b5 b5' b6 b7 b8 b9 b10 b10' b11 b12 b13 b13' b14 b15
  exact ⟨b1, b2, b3, b4, b5, b5', b6, b7, b8, b9, b10, b10', b11, b12, b13, b13', b14, b15⟩

/-- **In every model that is good enough in operator norm, the matrix of `c` is close to `1`.** -/
theorem late_close (D : Doubled S G) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ M in lateOp G, ‖(M.2 D.c : Mat M.1) - 1‖ ≤ δ := by
  obtain ⟨m⟩ := D.R.exists_moves
  -- the number of rooms and the averages
  obtain ⟨K, hK, h⟩ := m.op_copies_free
  obtain ⟨n, hn⟩ := exists_nat_ge (400000 * (K + 1))
  have hn0 : 0 < n := by
    have h0 : (0 : ℝ) < n := by linarith
    exact_mod_cast h0
  obtain ⟨q, h1⟩ := h n
  obtain ⟨C₁, hC₁, h2⟩ := m.op_near_Lam n q
  obtain ⟨C₂, hC₂, h3⟩ := D.R.op_ctl (D.chk_mem n)
  obtain ⟨C₃, hC₃, h4⟩ := D.R.op_ctl (D.chk_mem (n + 1))
  -- the level
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 < k ∧ k * (C₁ + C₂ + C₃ + 1) = 1 / 200 :=
    ⟨1 / 200 / (C₁ + C₂ + C₃ + 1), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have k1 := mul_nonneg hk0.le hC₁
  have k2 := mul_nonneg hk0.le hC₂
  have k3 := mul_nonneg hk0.le hC₃
  have hkC₁ : C₁ * k ≤ 1 / 200 := by linarith
  have hkC₂ : C₂ * k ≤ 1 / 200 := by linarith
  have hkC₃ : C₃ * k ≤ 1 / 200 := by linarith
  have hk1 : k ≤ 1 := by linarith
  have hl : 0 < k ^ 2 := pow_pos hk0 2
  have hlk : k ^ 2 ≤ k := by nlinarith
  -- the error
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card S := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (10000000 * (N + 1)) = k ^ 2 :=
    ⟨k ^ 2 / (10000000 * (N + 1)), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have hNε : 0 ≤ N * ε := mul_nonneg hN0 hε0.le
  have hε' : 10000000 * (N * ε) + 10000000 * ε = k ^ 2 := by rw [← hε]; ring
  have h200 : (0 : ℝ) < 1 / 200 := by norm_num
  filter_upwards [h1 (k ^ 2) hl, h2 (1 / 200) h200, h3 (1 / 200) h200, h4 (1 / 200) h200, late_good D m n q hε0,
    late_gap_dbl D.dbl (pow_pos hδ 2)] with M e1 e2 e3 e4 A e5
  by_contra hcon
  -- an eigenvalue away from `1`
  obtain ⟨i₀, hi₀⟩ := exists_far (sq_nonneg δ) e5 (by rw [Real.sqrt_sq hδ.le]; exact not_le.1 hcon)
  -- a matrix with little noise hardly moves, and it has hardly a part near `1`
  have energy : ∀ v : Mat M.1, esqOne (Lamps.fam M D.R.s) v + 500 ^ 2 * msq (loc (M.2 D.c) low * v) ≤ k ^ 2 * msq v →
      √(esqOne (Lamps.fam M D.R.s) v) ≤ k * mnorm v ∧ mnorm (loc (M.2 D.c) low * v) ≤ k / 500 * mnorm v := by
    intro v hv
    have c1 := esqOne_nonneg (Lamps.fam M D.R.s) v
    have c2 := msq_nonneg (loc (M.2 D.c) low * v)
    constructor
    · refine Real.sqrt_le_iff.2 ⟨mul_nonneg hk0.le (mnorm_nonneg v), ?_⟩
      rw [mul_pow, mnorm_sq]
      linarith
    · refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (mnorm_nonneg v), ?_⟩
      have c3 : (k / 500 * mnorm v) ^ 2 = 1 / 250000 * (k ^ 2 * mnorm v ^ 2) := by ring
      rw [c3, mnorm_sq]
      linarith
  have short : ∀ (i : Fin n) (v : Mat M.1), mnorm (avgLin M.2 (m.Lam q i) v) ≤ mnorm v := fun i v =>
    Real.sqrt_le_sqrt (msq_avgLin_le M.2 (m.isAvg_Lam q i) v)
  have small : ∀ (C : ℝ) (v : Mat M.1), 0 ≤ C → C * k ≤ 1 / 200 → √(esqOne (Lamps.fam M D.R.s) v) ≤ k * mnorm v →
      C * √(esqOne (Lamps.fam M D.R.s) v) + 1 / 200 * mnorm v ≤ 1 / 100 * mnorm v := by
    intro C v hC hCk hv
    have c1 := mul_le_mul_of_nonneg_left hv hC
    have c2 := mul_le_mul_of_nonneg_right hCk (mnorm_nonneg v)
    linarith
  refine counting (s := Lamps.fam M D.R.s) (r := fun i => Lamps.fam M fun t => D.R.copyHom i (D.R.pro t))
    (Λ := fun i => avgLin M.2 (m.Lam q i)) (x₁ := M.2 (D.x n)) (x₂ := M.2 (D.x (n + 1))) (τ := M.2 D.τ)
    (g := fun i => M.2 ((D.g i)⁻¹)) (P := loc (M.2 D.c) low) (F₁ := loc (M.2 D.c) mid) (F₂ := loc (M.2 D.c) far)
    (l := k ^ 2) (c := K * k ^ 2 + k ^ 2) hn0 hl ?_ ?_ ⟨loc (M.2 D.c) top, ?_⟩ ?_ ?_
  · -- the number of rooms
    have c1 := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ k ^ 2 / 400000)
    linarith
  · -- copies are free
    intro v hv
    refine (e1 v).trans ?_
    have c1 := mul_le_mul_of_nonneg_left hv hK
    linarith
  · -- the test
    refine quiet_top (Lamps.fam M D.R.s) hε0.le (by linarith) ?_ A.s_top A.s_off A.top_τ hi₀
    rw [← hN]
    linarith
  · -- three out of one
    intro i v₀ v₁ v₂ u hu hv
    have still : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ →
        Still (M.2 D.c) (M.2 (D.chk n)) (M.2 (D.chk (n + 1))) (avgLin M.2 (m.Lam q i)) v := fun v h5 => by
      obtain ⟨c1, c2⟩ := energy v (hv v h5).1
      have c3 := mul_le_mul_of_nonneg_right hk1 (mnorm_nonneg v)
      exact ⟨short i v, (e2 i v).trans (small C₁ v hC₁ hkC₁ c1), (e3 v).trans (small C₂ v hC₂ hkC₂ c1),
        (e4 v).trans (small C₃ v hC₃ hkC₃ c1), mnorm_le_of_low _ (by linarith)⟩
    have hε100 : ε ≤ 1 / 100 := by linarith
    have hlen : mnorm v₀ + mnorm v₁ + mnorm v₂ ≤ 34 * mnorm u := by
      rw [hu]
      exact triple_le (A.own₁.trans hε100) (A.other₁.trans hε100) (A.own₂.trans hε100) (A.other₂.trans hε100)
        (still v₀ (Or.inl rfl)) (still v₁ (Or.inr (Or.inl rfl))) (still v₂ (Or.inr (Or.inr rfl)))
    refine ⟨hlen, ?_⟩
    refine triple_quiet (Lamps.fam M D.R.s) (Lamps.fam M fun t => D.R.copyHom i (D.R.pro t)) (M.2 (D.x n))
      (M.2 (D.x (n + 1))) (M.2 ((D.g i)⁻¹)) (loc (M.2 D.c) low) (avgLin M.2 (m.Lam q i)) hk0 hε0.le (by linarith)
      (by linarith) ?_ (fun t => A.r_x₁ (i, t)) (fun t => A.r_x₂ (i, t)) A.low_x₁ A.low_x₂ (fun v => ?_)
      (A.low_g i) (fun t v => A.look (i, t) v) (short i) hu hlen fun v h5 => ⟨(hv v h5).2, (energy v (hv v h5).1).2⟩
    · rw [← hN]
      linarith
    · have c1 := mnorm_fac_avg_le M.2 (m.Lam q i) (loc (M.2 D.c) low) (A.low_Lam i) v
      rwa [wt_of_isAvg (m.isAvg_Lam q i), one_mul] at c1
  · -- nothing is orthogonal to the matrices of little noise
    intro w hw c1 c2
    refine eq_zero_of_pieces (Lamps.fam M D.R.s) (M.2 D.c) (M.2 D.τ) hl (by linarith) hε0.le (by linarith) ?_
      A.s_mid A.s_far A.low_τ A.look_τ hw c1 c2
    rw [← hN]
    have c3 : (15 * N + 500 ^ 2) * ε = 15 * (N * ε) + 500 ^ 2 * ε := by ring
    rw [c3]
    linarith

end

end GroupApproximation.TwoTapes.Cheap
