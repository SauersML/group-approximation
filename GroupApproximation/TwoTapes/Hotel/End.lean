import GroupApproximation.TwoTapes.Hotel.LateRooms
import GroupApproximation.TwoTapes.Hotel.Notice
import GroupApproximation.TwoTapes.Hotel.Winner
import GroupApproximation.TwoTapes.Lamps.Main

/-!
# The end of the proof

`Hotel.away`: in every group with the conditions of `Hotel`, the central element `c` stays away from `-1` in
every good enough model.  With `Lamps/Main.lean` this gives: if `c ≠ 1`, then the group is not hyperlinear, not
sofic and not MF.

This is the proof of the text, with its numbers: `η = 10⁻⁶`, `N = 100` hidden switches, and `n ≥ 100 K / η` rooms.  Among the
quiet lists there is a list `X` that no quiet list beats (`Winner.lean`).  Copies are free, so the view of `X` is quiet,
and `σ V(X)` does not beat `X`.  So the mixture `Y` of the rooms scores at most `1/2` and a little more against `H(Y)`.
But hidden switches are noticed (`Notice.lean`), so it scores at least `5/8` and a little less.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The numbers -/

/-- With `10⁶` rooms, and errors of `10⁻⁶`, the losses are smaller than the gain. -/
theorem losses_lt {n : ℕ} (hn : (10 : ℝ) ^ 6 ≤ n) {η : ℝ} (hη : η = 1 / 10 ^ 6) :
    1 / 2 + 12 * (√(2 / n) + 2 * √η) < 5 / 8 - 2 / (100 : ℕ) - 16 * (100 : ℕ) * η := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn
  have h1 : √(2 / (n : ℝ)) ≤ 2 / 10 ^ 3 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hn0]
    linarith
  have h2 : √η ≤ 1 / 10 ^ 3 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [hη]
    norm_num
  have h3 : ((100 : ℕ) : ℝ) = 100 := by norm_num
  have h4 : η ≤ 1 / 10 ^ 6 := hη.le
  rw [h3]
  linarith

/-- The model can be so good that its errors do not matter. -/
theorem exists_quality {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {n : ℕ} (s : ℕ) (hn : 1 ≤ n * δ) :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧ ε ≤ δ ∧ C * α + ε ≤ δ ∧
      100 * ε / (n * δ) + 2 * (450 + 5 * s) * ε ^ 2 ≤ α ^ 2 := by
  have hC1 : 0 < 2 * (C + 1) := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = δ / (2 * (C + 1)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact div_pos hδ hC1
  have hα1 : α * (2 * (C + 1)) = δ := by rw [hα]; exact div_mul_cancel₀ δ hC1.ne'
  have hs : (0 : ℝ) < 100 + 2 * (450 + 5 * s) := by positivity
  obtain ⟨ε, he⟩ : ∃ ε, ε = min (δ / 2) (α ^ 2 / (100 + 2 * (450 + 5 * s))) := ⟨_, rfl⟩
  have h1 : 0 < ε := by rw [he]; exact lt_min (half_pos hδ) (div_pos (pow_pos hα0 2) hs)
  have h2 : ε ≤ δ / 2 := by rw [he]; exact min_le_left _ _
  have h3 : ε * (100 + 2 * (450 + 5 * s)) ≤ α ^ 2 := by
    rw [← le_div_iff₀ hs, he]; exact min_le_right _ _
  refine ⟨α, ε, hα0, h1, by linarith, by nlinarith, ?_⟩
  have h4 : 100 * ε / (n * δ) ≤ 100 * ε := div_le_self (by linarith) hn
  have h5 : ε ^ 2 ≤ ε := by
    rw [sq]
    exact mul_le_of_le_one_left h1.le (by linarith)
  have h6 : 2 * (450 + 5 * (s : ℝ)) * ε ^ 2 ≤ 2 * (450 + 5 * s) * ε := mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

/-! ### The theorem -/

variable {S G : Type} [Group G] (D : Hotel S G)

/-- Without programs there is no check, and `c = 1`. -/
theorem c_eq_one_of_isEmpty [IsEmpty S] : D.c = 1 := by
  have h1 : D.z = 1 := by
    have h2 := D.z_mem
    rwa [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at h2
  have h3 := D.sign
  rw [h1, mul_one, D.σ_sq, one_mul, mul_one] at h3
  exact mul_right_cancel (h3.symm.trans (one_mul D.x).symm)

theorem mnorm_two {d : ℕ} (hd : d ≠ 0) : mnorm ((1 : Mat d) + 1) = 2 := by
  have h1 : mnorm (1 : Mat d) = 1 := by
    rw [← lnorm_unit]
    exact lnorm_full hd (Full.unit (1 : UMat d))
  have h2 : msq (1 : Mat d) = 1 := by rw [← mnorm_sq, h1, one_pow]
  have h3 : msq ((1 : Mat d) + 1) = 2 ^ 2 := by
    rw [msq_eq_fsq, Lamps.fsq_double, mul_div_assoc, ← msq_eq_fsq, h2]; norm_num
  rw [mnorm, h3, Real.sqrt_sq zero_le_two]

/-- **The central element of a hotel stays away from `-1`.** -/
theorem away [Fintype S] : Lamps.AwayFromMinusOne D.c := by
  refine ⟨D.c_sq, fun g => (D.c_comm g).eq, ?_⟩
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [late_one (G := G) (half_pos one_pos)] with M h1 hd
    rw [D.c_eq_one_of_isEmpty]
    have h2 := mnorm_add_le ((M.2 (1 : G) : Mat M.1) + 1) (1 - (M.2 (1 : G) : Mat M.1))
    have e : (M.2 (1 : G) : Mat M.1) + 1 + (1 - (M.2 (1 : G) : Mat M.1)) = 1 + 1 := by abel
    rw [e, mnorm_two hd] at h2
    rw [mnorm_sub_rev] at h1
    linarith
  obtain ⟨K, hK, hrooms⟩ := D.exists_hotelRooms hS
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 6 := ⟨_, rfl⟩
  have h0 : 0 < η := by rw [hη]; norm_num
  have h4 : η ≤ 1 / 4 := by rw [hη]; norm_num
  have h1 : η ≤ 1 := h4.trans (by norm_num)
  -- the number of rooms
  obtain ⟨n, hn⟩ := exists_nat_ge (10 ^ 6 + 100 * K * 10 ^ 6)
  have hn1 : (10 : ℝ) ^ 6 ≤ n := le_trans (by linarith) hn
  have hn2 : 2 ≤ n := by
    have h2 : ((2 : ℕ) : ℝ) ≤ n := le_trans (by norm_num) hn1
    exact_mod_cast h2
  have hn3 : 100 * K ≤ n * η := by rw [hη]; linarith
  have hn4 : 1 ≤ n * η := by rw [hη]; linarith
  -- how quiet the list is, and how good the model
  obtain ⟨C, hC, hlate⟩ := hrooms n 100
  obtain ⟨α, ε, hα, hε, hεη, hq, hnum⟩ := exists_quality hC h0 h1 (Fintype.card S) hn4
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [hlate ε hε] with M hM hd
  by_contra hc
  obtain ⟨R⟩ := hM (not_lt.1 hc)
  -- the list, and the mixture of the rooms
  obtain ⟨ι, _, x, a, hx, hxα, hle⟩ :=
    R.exists_winner_view h0 h1 hn2 (by norm_num) hε.le hα.le hn3 hnum
  have hxq : C * energy R.g x + ε ≤ η :=
    (add_le_add (mul_le_mul_of_nonneg_left hxα hC) le_rfl).trans hq
  obtain ⟨ν, _, v, b, hv, hw, hup⟩ := R.painting_end h0 h4 hn2 (by norm_num) hd hx hxq hle
  -- hidden switches are noticed
  classical
  have hlow := notice (by norm_num) hv rfl R.w_herm hw
    (fun k => (mnorm_conj_add (R.w_herm k) _).trans_le ((R.anti k).trans hεη))
    fun k l h => (mnorm_conj_sub (R.w_herm k) _).trans_le ((R.comm k l h.symm).trans hεη)
  have hd' : (0 : ℝ) < M.1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have h2 := mul_lt_mul_of_pos_left (losses_lt hn1 hη) hd'
  linarith

/-- **The theorem of the text**, for every group with the conditions of `Hotel` and `c ≠ 1`. -/
theorem not_approximable [Fintype S] (hc : D.c ≠ 1) : ¬ IsHyperlinear G ∧ ¬ IsSofic G ∧ ¬ IsOperatorMF G :=
  ⟨D.away.not_isHyperlinear hc, D.away.not_isSofic hc, D.away.not_isOperatorMF hc⟩

end

end GroupApproximation.TwoTapes.Hotel
