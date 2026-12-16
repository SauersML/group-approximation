import GroupApproximation.TwoTapes.Lamps.Hide
import GroupApproximation.TwoTapes.Penalty
import GroupApproximation.TwoTapes.Recover

/-!
# Theorem 3: no model in which `c` is near `-1`

If `H` and `B` nearly anticommute, their commutator `K` is nearly `2 H B`.  So `K` has size nearly `2`, and
`K* K` is nearly `4` times the identity, which commutes with everything.  This is what the last steps of
the proof for `2V` need, and they give a contradiction.

* `anti_bound`: `K* K` nearly commutes with all products of two moves;
* `lamp_bound`: one explicit inequality for one matrix size;
* `no_lamps`: for some number of rooms and some tolerance there are no data `LampRooms`;
* `no_minus_model`: in every good enough model of the lamp group `c` stays away from `-1`.
-/

namespace GroupApproximation.TwoTapes.Lamps

open Matrix Filter
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem fsq_unit (U : UMat d) : fsq (U : Mat d) = d := by
  rw [← Matrix.mul_one (U : Mat d), fsq_unitary_mul, fsq_one]

/-- The commutator and the anticommutator of two unitaries share the size `4`. -/
theorem fsq_comm_eq (H B : UMat d) :
    fsq (comm H B) = 4 * d - fsq ((H : Mat d) * (B : Mat d) + (B : Mat d) * (H : Mat d)) := by
  have h1 : fsq ((H : Mat d) * (B : Mat d)) = d := by rw [fsq_unitary_mul, fsq_unit]
  have h2 : fsq ((B : Mat d) * (H : Mat d)) = d := by rw [fsq_unitary_mul, fsq_unit]
  rw [comm, fsq_sub, fsq_add, h1, h2]
  ring

/-- If `H` and `B` nearly anticommute, `K* K` nearly commutes with all products of two moves. -/
theorem anti_bound {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (H B : UMat d) {e : ℝ}
    (hN : fsq ((H : Mat d) * (B : Mat d) + (B : Mat d) * (H : Mat d)) ≤ e) :
    ∑ l, ∑ j, fsq ((comm H B)ᴴ * comm H B * (v l * v j) - v l * v j * ((comm H B)ᴴ * comm H B))
      ≤ 1024 * e := by
  obtain ⟨N, hNe⟩ : ∃ N : Mat d, N = (H : Mat d) * (B : Mat d) + (B : Mat d) * (H : Mat d) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : UMat d, W = H * B := ⟨_, rfl⟩
  have hW' : (W : Mat d) = (H : Mat d) * (B : Mat d) := by rw [hW]; rfl
  rw [← hNe] at hN
  have he : 0 ≤ e := (fsq_nonneg N).trans hN
  have hK : comm H B = (W : Mat d) + (W : Mat d) - N := by rw [comm, hNe, hW']; abel
  -- `K* K` is `4` plus a small matrix
  obtain ⟨X, hX⟩ : ∃ X : Mat d, X = Nᴴ * (W : Mat d) + Nᴴ * (W : Mat d) + (comm H B)ᴴ * N := ⟨_, rfl⟩
  have hKK : (comm H B)ᴴ * comm H B = 1 + 1 + 1 + 1 - X := by
    have h1 : (comm H B)ᴴ * (W : Mat d) = 1 + 1 - Nᴴ * (W : Mat d) := by
      rw [hK, conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.add_mul, coe_conjTranspose_mul]
    have h2 : (comm H B)ᴴ * comm H B
        = (comm H B)ᴴ * (W : Mat d) + (comm H B)ᴴ * (W : Mat d) - (comm H B)ᴴ * N := by
      rw [← Matrix.mul_add, ← Matrix.mul_sub, ← hK]
    rw [h2, h1, hX]; abel
  have hXs : fsq X ≤ 18 * e := by
    have h1 : fsq (Nᴴ * (W : Mat d)) = fsq N := by rw [fsq_mul_unitary, fsq_conjTranspose]
    have h2 := fsq_comm_conj_mul_le H B N
    have h3 := fsq_add_three (Nᴴ * (W : Mat d)) (Nᴴ * (W : Mat d)) ((comm H B)ᴴ * N)
    rw [← hX, h1] at h3
    linarith
  have h1 : ∑ i, fsq ((comm H B)ᴴ * comm H B * v i - v i * ((comm H B)ᴴ * comm H B))
      ≤ 2 * ∑ i, fsq (v i * X) + 2 * ∑ i, fsq (X * v i) :=
    sum_le_comb 2 2 fun i => by
      have e1 : (comm H B)ᴴ * comm H B * v i - v i * ((comm H B)ᴴ * comm H B) = v i * X - X * v i := by
        rw [hKK]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [e1]
      exact fsq_sub_le _ _
  rw [sum_fsq_mul_list hv.left, sum_fsq_list_mul hv.right] at h1
  have h2 := sum_fsq_comm_mul hv (e := 256 * e) (h1.trans (by linarith))
  linarith

/-- One explicit inequality for one matrix size. -/
theorem lamp_bound {m : ℕ} {ε : ℝ} (hd : 0 < d) (hε : ε ≤ 1) (hm : 2 ≤ m) (R : LampRooms d m ε) :
    1 ≤ 48 * √(1472 * (6 * √(2 / m) + 2 * ε) + 4120 * ε ^ 2) + 4096 * ε ^ 2 := by
  classical
  obtain ⟨s, ι, _, v, a, hv, hH, hsc⟩ := hide R hm
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 6 * √(2 / m) + 2 * ε := ⟨_, rfl⟩
  rw [← hδ] at hsc ⊢
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : fsq ((R.H s : Mat d) * (R.B s : Mat d) + (R.B s : Mat d) * (R.H s : Mat d)) ≤ ε ^ 2 * d := by
    rw [fsq_eq_msq, ← mnorm_sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (R.anti s) 2) hd'.le
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (R.anti s)
  have hsep : 1 ≤ msq (comm (R.H s) (R.B s)) := by
    have h1 := fsq_comm_eq (R.H s) (R.B s)
    rw [fsq_eq_msq] at h1
    have h2 : ε ^ 2 * d ≤ 1 * d := mul_le_mul_of_nonneg_right (pow_le_one₀ hε0 hε) hd'.le
    have h3 : (d : ℝ) * 1 ≤ d * msq (comm (R.H s) (R.B s)) := by rw [h1]; linarith
    exact le_of_mul_le_mul_left h3 hd'
  obtain ⟨T, hT⟩ := exists_nearFit hv (R.B s) hsc
  have h1 := penalty hv (R.H s) (R.B s) hT hH
  have h2 := anti_bound hv (R.H s) (R.B s) hN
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
  exact (one_le_pow₀ hsep).trans h5

/-- For some number of rooms and some tolerance there are no data of any size. -/
theorem no_lamps : ∃ m : ℕ, 2 ≤ m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d → LampRooms d m ε → False := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 / 20480) ^ 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; norm_num
  have hθ1 : θ ≤ 1 := by rw [hθ]; norm_num
  have hθ2 : √θ = 1 / 20480 := by rw [hθ, Real.sqrt_sq (by norm_num)]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / θ ^ 2)
  have hm2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ 2 / θ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_one₀ (n := 2) hθ0.le hθ1]
    have h2 : (2 : ℝ) < m := h1.trans_lt hm
    have h3 : 2 < m := by exact_mod_cast h2
    exact h3.le
  refine ⟨m, hm2, θ, hθ0, fun d hd R => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : √(2 / m) ≤ θ := by
    rw [Real.sqrt_le_left hθ0.le, div_le_iff₀ hm0]
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith
  have h2 := lamp_bound hd hθ1 hm2 R
  have h3 : θ ^ 2 ≤ θ := by nlinarith
  have h4 : 1472 * (6 * √(2 / m) + 2 * θ) + 4120 * θ ^ 2 ≤ 128 ^ 2 * θ := by nlinarith
  have h5 : √(1472 * (6 * √(2 / m) + 2 * θ) + 4120 * θ ^ 2) ≤ 128 * √θ := by
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h6 : θ ≤ √θ := by
    rw [Real.le_sqrt' hθ0]
    exact h3
  rw [hθ2] at h5 h6
  linarith

/-- **Theorem 3.** In every good enough model of a group with the data `LampData`, the central element `c`
stays at a fixed distance from `-1`. -/
theorem no_minus_model {P G : Type} [Group P] [Group G] (D : LampData P G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 → ε < mnorm ((M.2 D.c : Mat M.1) + 1) := by
  classical
  obtain ⟨m, hm, ε, hε, h⟩ := no_lamps
  haveI := D.gens_fin.fintype
  let s : Option D.gens → P := fun o => o.elim 1 Subtype.val
  have hs : ∀ x, s x * s x = 1 := by
    rintro (_ | x)
    · exact one_mul 1
    · exact D.gens_sq x x.2
  have hgen : Subgroup.closure (Set.range s) = ⊤ := by
    rw [eq_top_iff, ← D.gens_top]
    exact Subgroup.closure_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [exists_lampRooms D s hs hgen hm hε] with M hM hd
  by_contra hc
  obtain ⟨R⟩ := hM hd (not_lt.1 hc)
  exact h M.1 (Nat.pos_of_ne_zero hd) R

end

end GroupApproximation.TwoTapes.Lamps
