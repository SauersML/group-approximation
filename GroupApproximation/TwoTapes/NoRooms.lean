import GroupApproximation.TwoTapes.Hide
import GroupApproximation.TwoTapes.Penalty
import GroupApproximation.TwoTapes.Recover

/-!
# No rooms

For every separation `κ > 0` there are a number of rooms and a tolerance such that no matrix
size admits the data `Rooms d m ε κ`.
-/

namespace GroupApproximation.TwoTapes

open Matrix
open scoped ComplexOrder

noncomputable section

/-- one explicit inequality for one matrix size -/
theorem rooms_bound {d m : ℕ} {ε κ : ℝ} (hκ : 0 < κ) (hm : 2 ≤ m) (R : Rooms d m ε κ) :
    κ ^ 4 ≤ 48 * √(1472 * (6 * √(2 / m) + 2 * ε) + 4120 * ε ^ 2) + 4096 * ε ^ 2 := by
  classical
  obtain ⟨s, ι, _, v, a, hv, hH, hB, hsc⟩ := hide R hm
  set δ : ℝ := 6 * √(2 / m) + 2 * ε with hδ
  have hsep : κ ^ 2 ≤ msq (comm (R.H s) (R.B s)) := by
    rw [← mnorm_sq]
    exact pow_le_pow_left₀ hκ.le (R.sep s) 2
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      have h0 : msq (comm (R.H s) (R.B s)) = 0 := by simp [msq]
      rw [h0] at hsep
      exact absurd hsep (not_le.2 (by positivity))
    · exact h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨T, hT⟩ := exists_nearFit hv (R.B s) hsc
  have h1 := penalty hv (R.H s) (R.B s) hT hH
  have h2 := comm_bound hv (R.H s) (R.B s) hH hB
  have h3 := recover hv (K := comm (R.H s) (R.B s)) (fun x => fsq_comm_mul_le (R.H s) (R.B s) x)
    (fun x => fsq_comm_conj_mul_le (R.H s) (R.B s) x) h1 hT.data h2
  have e1 : (d : ℝ) * ((2432 * (d * δ) + 48 * (ε ^ 2 * d)) / 2 + 256 * (d * δ)
      + 4 * (1024 * (ε ^ 2 * d))) = d ^ 2 * (1472 * δ + 4120 * ε ^ 2) := by ring
  rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd'.le, fsq_eq_msq] at h3
  have h4 : (d : ℝ) ^ 2 * msq (comm (R.H s) (R.B s)) ^ 2
      ≤ d ^ 2 * (48 * √(1472 * δ + 4120 * ε ^ 2) + 4096 * ε ^ 2) := by
    calc (d : ℝ) ^ 2 * msq (comm (R.H s) (R.B s)) ^ 2
        = (d * msq (comm (R.H s) (R.B s))) ^ 2 := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  calc κ ^ 4 = (κ ^ 2) ^ 2 := by ring
    _ ≤ msq (comm (R.H s) (R.B s)) ^ 2 := pow_le_pow_left₀ (by positivity) hsep 2
    _ ≤ _ := h5

theorem no_rooms {κ : ℝ} (hκ : 0 < κ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, Rooms d m ε κ → False := by
  set θ : ℝ := min 1 ((κ ^ 4 / 20480) ^ 2) with hθ
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ2 : √θ ≤ κ ^ 4 / 20480 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / θ ^ 2)
  have hm2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ 2 / θ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_one₀ (n := 2) hθ0.le hθ1]
    have h2 : (2 : ℝ) < m := h1.trans_lt hm
    have h3 : 2 < m := by exact_mod_cast h2
    exact h3.le
  refine ⟨m, hm2, θ, hθ0, fun d R => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : √(2 / m) ≤ θ := by
    rw [Real.sqrt_le_left hθ0.le, div_le_iff₀ hm0]
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith
  have h2 := rooms_bound hκ hm2 R
  have h3 : θ ^ 2 ≤ θ := by nlinarith
  have h4 : 1472 * (6 * √(2 / m) + 2 * θ) + 4120 * θ ^ 2 ≤ 128 ^ 2 * θ := by nlinarith
  have h5 : √(1472 * (6 * √(2 / m) + 2 * θ) + 4120 * θ ^ 2) ≤ 128 * √θ := by
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h6 : θ ≤ √θ := by
    rw [Real.le_sqrt' hθ0]
    exact h3
  linarith

end

end GroupApproximation.TwoTapes
