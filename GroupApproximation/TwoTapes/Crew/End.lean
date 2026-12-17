import GroupApproximation.TwoTapes.Crew.Later

/-!
# A list that is its own child would be later than itself

`CrewRooms.no_rooms`: the rooms of `Child.lean` do not exist if `w` and `x` do not nearly commute, the errors are small and
there are many rooms.

Take a full symmetric list that has the same form as its child, and follow its family tree (`exists_family`).  Draw `u` and
`v` from this list, with probability `|(σ u) v|²`.  Then `u` is later than `v` with probability at most `1/2`.  But `u` may
run through the child.  Every child is later than its parents, and in the room `0` this shows.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Crew

open Labels Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-- Members with an honest weight are rare. -/
theorem sel_lost_le {d : ℕ} (hd : 0 < d) {J : Type} [Fintype J] {η : ℝ} (h1 : η < 1) {k : ℕ} {l : J → ℕ} {X : J → Mat d}
    (h : Honest X (CrewRooms.lost η k l)) : sel (fun j => l j = k) X ≤ (d : ℝ) ^ 2 * (1 - η) ^ k := by
  have h2 : (0 : ℝ) < (1 - η) ^ k := pow_pos (by linarith) k
  have h3 := sum_weight_le hd h
  have e : ∑ j, CrewRooms.lost η k l j * msq (X j) = ((1 - η) ^ k)⁻¹ * sel (fun j => l j = k) X := by
    unfold sel
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : l j = k
    · rw [CrewRooms.lost, if_pos hj, if_pos hj]
    · rw [CrewRooms.lost, if_neg hj, if_neg hj, zero_mul, mul_zero]
  rw [e, inv_mul_eq_div, div_le_iff₀ h2] at h3
  exact h3

namespace CrewRooms

variable {S : Type} [Fintype S] {d n : ℕ} {K C ε : ℝ} (R : CrewRooms S d n K C ε) {η : ℝ} {a : Fin 4 → Mat d}
  {J : Type} [Fintype J] {X : J → Mat d} {l : J → ℕ} {e : J ≃ J} {k : ℕ}

theorem gens_copies (hn : 2 ≤ n) (hX : Gens X l e) :
    Gens (R.copies X) (copyLab n l) ((Equiv.refl (Fin n)).prodCongr e) := by
  refine ⟨R.full_copies hn hX.full, fun p => ?_, fun p => hX.lab p.2⟩
  show (√(Fintype.card (Fin n) : ℝ))⁻¹ • ((R.r p.1 : Mat d) * X (e p.2) * (R.r p.1 : Mat d)ᴴ)
    = ((√(Fintype.card (Fin n) : ℝ))⁻¹ • ((R.r p.1 : Mat d) * X p.2 * (R.r p.1 : Mat d)ᴴ))ᴴ
  rw [hX.star, conjTranspose_smul, star_trivial, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- `σ` takes away the `σ` in front of the view, and the pairs in the view are the average over the rooms. -/
theorem late_view_eq : late (viewLab n l) (lconj R.u (R.view a X)) l X k
    = (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, late (blab (copyLab n l)) (brood R.w a (R.hung X i)) l (lconj (R.r i) X) k := by
  have h1 : lconj R.u (R.view a X) = lavg fun i => lconj (R.r i) (brood R.w a (R.hung X i)) := by
    rw [view, lconj_lavg]
    refine congrArg lavg (funext fun i => ?_)
    rw [← lconj_mul, ← mul_assoc, R.u_sq, one_mul]
  have h2 := late_lavg_left (blab (copyLab n l)) (fun i => lconj (R.r i) (brood R.w a (R.hung X i))) l X k
  rw [h1]
  refine h2.trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  exact late_carry (R.r_sq i) _ _ _ _ _

/-- The child is later than the list more often than not. -/
theorem le_late_child (hd : 0 < d) (hn : 2 ≤ n) (h : Patterns R.w R.x a) (h1 : η < 1) (hX : Gens X l e)
    (hl : ∀ j, l j ≤ k) (hh : Honest X (lost η k l)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : C * energy R.g X + ε ≤ ρ) :
    (1 - η) * (1 / 2 + 1 / 128 * msq ((R.w : Mat d) * (R.x : Mat d) - (R.x : Mat d) * (R.w : Mat d))
        - 4 * (11 * (5 * ρ) + 2 * (5 * ρ) ^ 2 + (d : ℝ) ^ 2 * (1 - η) ^ k) - 2 * (2 * √(2 / n) + 5 * ρ))
      ≤ late (childLab n l) (lconj R.u (R.child η a X)) l X k := by
  have hn0 : (0 : ℝ) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact Nat.cast_pos.2 (by omega)
  have hY := R.gens_copies hn hX
  obtain ⟨c1, c2⟩ := R.lnorm_comm_copies_le hX.full.bdd hρ hρ0
  have h0 : Honest (R.copies X) fun p : Fin n × J => lost η k l p.2 := honest_lavg fun j => honest_lconj hh (R.r j)
  have hh' : Honest (R.copies X) (lost η k (copyLab n l)) := h0
  -- the room `0`
  have h2 := le_late_mixed hd h hY (fun p => hl p.2) (h.comm_le c1 c2) (sel_lost_le hd h1 hh')
  -- in each room the lists are close
  have h3 : late (blab (copyLab n l)) (mixed a (R.copies X)) (copyLab n l) (R.copies X) k
      = (Fintype.card (Fin n) : ℝ)⁻¹
        * ∑ i, late (blab (copyLab n l)) (mixed a (R.copies X)) l (lconj (R.r i) X) k :=
    late_lavg_right (blab (copyLab n l)) (mixed a (R.copies X)) l (fun i => lconj (R.r i) X) k
  have h4 : ∀ i, late (blab (copyLab n l)) (mixed a (R.copies X)) l (lconj (R.r i) X) k
      ≤ late (blab (copyLab n l)) (brood R.w a (R.hung X i)) l (lconj (R.r i) X) k + 2 * (2 * √(2 / n) + 5 * ρ) :=
    fun i => late_sub_le _ l k (bdd_brood h (R.bdd_hung hn hX.full.bdd i)) (full_mixed h hY.full).bdd
      (hX.full.bdd.lconj (R.r i)) (R.lnorm_brood_sub_le hn h hX.full hρ i)
  have h5 : ∑ i, late (blab (copyLab n l)) (mixed a (R.copies X)) l (lconj (R.r i) X) k
      ≤ ∑ i, late (blab (copyLab n l)) (brood R.w a (R.hung X i)) l (lconj (R.r i) X) k
        + Fintype.card (Fin n) * (2 * (2 * √(2 / n) + 5 * ρ)) := by
    refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h6 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hn0.le)
  rw [mul_add, inv_mul_cancel_left₀ hn0.ne', ← h3, ← R.late_view_eq] at h6
  have h7 := late_fill h1.le (viewLab n l) (R.view a X) l X k R.u
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h7
  linarith

/-- **The end of the proof.**  A list that is its own child would be later than itself. -/
theorem no_rooms (hd : 0 < d) (hn : 2 ≤ n) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 4 * δ ≤ msq ((R.w : Mat d) * (R.x : Mat d) - (R.x : Mat d) * (R.w : Mat d))) (hnum : 16 * K ≤ δ / 64 * n)
    {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : C * √(2 * (4 + 273 * Fintype.card S) * ε / (δ / 64)) + ε ≤ ρ)
    (herr : 430 * ρ + 4 * √(2 / n) ≤ δ / 100) : False := by
  have h0 : 0 < δ / 64 := by linarith
  have h1 : δ / 64 < 1 := by linarith
  have hρ0 : 0 ≤ ρ := (add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hε).trans hρ
  obtain ⟨a, ha⟩ := exists_patterns R.w_herm R.x_herm
  -- a list that is its own child
  obtain ⟨X₀, hs, hf, hown⟩ := R.exists_own_child hn ha h0 h1.le
  have hE := R.esq_own_le hn ha h0 h1.le hε hε1 hnum hs hf hown
  -- its family tree, high enough
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (d : ℝ) ^ 2 * (1 - δ / 64) ^ k ≤ δ / 1000 := by
    have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hd) 2
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (div_pos hδ (by norm_num : (0 : ℝ) < 1000)) hd2)
      (by linarith : 1 - δ / 64 < 1)
    refine ⟨k, ?_⟩
    rw [lt_div_iff₀ hd2] at hk
    linarith
  obtain ⟨J, _, X, l, e, hG, hc, hl, ht, hh⟩ := R.exists_family hn ha h0 h1 hs hf hown k
  have hρX : C * energy R.g X + ε ≤ ρ := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hC) le_rfl) hρ
    rw [energy, esq_congr R.g hc]
    exact Real.sqrt_le_sqrt hE
  -- the two counts
  have h2 := late_self_le hG R.u_sq k
  have h3 := R.le_late_child hd hn ha h1 hG hl hh hρ0 hρX
  have h4 : late l (lconj R.u X) l X k = late (childLab n l) (lconj R.u (R.child (δ / 64) a X)) l X k :=
    late_congr l X R.u (hc.trans ((R.cov_child_congr hc).trans hown).symm) ht
  rw [← h4] at h3
  have h5 := h3.trans h2
  -- the numbers
  have h6 : ρ ^ 2 ≤ ρ := by
    rw [sq]
    exact mul_le_of_le_one_left hρ0 hρ1
  have h7 : 1 / 2 + δ / 60 ≤ 1 / 2
      + 1 / 128 * msq ((R.w : Mat d) * (R.x : Mat d) - (R.x : Mat d) * (R.w : Mat d))
        - 4 * (11 * (5 * ρ) + 2 * (5 * ρ) ^ 2 + (d : ℝ) ^ 2 * (1 - δ / 64) ^ k) - 2 * (2 * √(2 / n) + 5 * ρ) := by
    have h8 : (5 * ρ) ^ 2 = 25 * ρ ^ 2 := by ring
    rw [h8]
    linarith
  have h9 := (mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 1 - δ / 64)).trans h5
  have h10 : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ.le
  linarith

end CrewRooms

end

end GroupApproximation.TwoTapes.Crew
