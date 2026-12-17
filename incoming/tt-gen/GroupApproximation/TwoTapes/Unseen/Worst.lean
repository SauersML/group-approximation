import GroupApproximation.TwoTapes.Unseen.Copies
import GroupApproximation.TwoTapes.Unseen.Late
import GroupApproximation.TwoTapes.Unseen.Statement
import GroupApproximation.TwoTapes.Unseen.Twice

/-!
# The worst case

From the rules (1) to (4): no imitation whose errors are small in the operator norm sees `c`.  This is the theorem `worstCase`,
the statement `WorstCase` of `Statement.lean`.

* `Rules.crew`: the rules give a crew with `n` rooms, for every `n`, so that "Copies are free" applies;
* `copyBy_carry`: `σ p` carries what runs in a room to what runs in the whole hotel;
* `Rules.awayOp`: in no good enough model for the operator norm the matrix of `c` is near `-1`.  Otherwise all conditions of
  `no_twice` would hold.  The number of rooms is `n ≥ 4 K`, where `K = |S| L² + 1`, and every `s_+` is a product of at most `L`
  elements of `S`.
-/

open Filter Matrix Topology
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

open Hotel Labels

set_option linter.unusedSectionVars false

/-! ### In the group -/

section Group

variable {S G : Type} [Group G]

theorem copyBy_sq {σ p b : G} (hσ : σ * σ = 1) (hp : p * p = 1) (hb : b * b = 1) :
    copyBy σ p b * copyBy σ p b = 1 := by
  have h1 : ∀ g, σ * (σ * g) = g := fun g => by rw [← mul_assoc, hσ, one_mul]
  have h2 : ∀ g, p * (p * g) = g := fun g => by rw [← mul_assoc, hp, one_mul]
  have h3 : ∀ g, b * (b * g) = g := fun g => by rw [← mul_assoc, hb, one_mul]
  simp only [copyBy, mul_assoc, h1, h2, h3, hp]

/-- `σ p` carries the copy to the original. -/
theorem copyBy_carry {σ p : G} (hσ : σ * σ = 1) (hp : p * p = 1) (b : G) : b * (σ * p) = σ * p * copyBy σ p b := by
  have h1 : ∀ g, σ * (σ * g) = g := fun g => by rw [← mul_assoc, hσ, one_mul]
  have h2 : ∀ g, p * (p * g) = g := fun g => by rw [← mul_assoc, hp, one_mul]
  simp only [copyBy, mul_assoc, h1, h2]

/-- Every element of `A` is a product of elements of `S`, as each of them undoes itself. -/
theorem exists_word {s : S → G} (hs : ∀ t, s t * s t = 1) {g : G} (hg : g ∈ Subgroup.closure (Set.range s)) :
    ∃ w : List S, g = (w.map s).prod := by
  have hinv : ∀ w : List S, ((w.map s).prod)⁻¹ = (w.reverse.map s).prod := by
    intro w
    induction w with
    | nil => exact inv_one
    | cons t w ih =>
      rw [List.map_cons, List.prod_cons, mul_inv_rev, ih, inv_eq_of_mul_eq_one_left (hs t), List.reverse_cons,
        List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    exact ⟨[t], (mul_one (s t)).symm⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨v ++ w, by rw [List.map_append, List.prod_append]⟩
  | inv x _ hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨w.reverse, hinv w⟩

/-- **The rules give a crew** with `n` rooms, for every `n`. -/
def Rules.crew (R : Rules S G) (n : ℕ) : Crew S G n where
  s := R.s
  copy i t := copyBy R.σ (R.p i) (R.s t)
  plus := R.plus
  copy_sq i t := copyBy_sq R.σ_sq (R.p_sq i) (R.s_sq t)
  plus_sq := R.plus_sq
  copy_mem i t := R.copy_mem i t
  plus_mem := R.plus_mem
  copy_comm i j h := R.copy_comm i j fun h' => h (Fin.ext h')
  copy_comm_rest i := R.copy_comm_rest i

/-- If `S` is empty, then `c = 1`: the check is trivial, and it still notices the switch. -/
theorem Rules.c_eq_one (R : Rules S G) (hS : ¬ Nonempty S) : R.c = 1 := by
  haveI := not_nonempty_iff.1 hS
  have hz := R.z₀_mem
  rw [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hz
  have h1 := R.notice
  rw [hz, one_mul, mul_one] at h1
  exact mul_right_cancel (b := R.x) (by rw [one_mul]; exact h1.symm)

end Group

/-! ### In one model -/

section One

variable {d : ℕ}

/-- If `w` is close to `z`, and `y` nearly commutes with `z`, then `y` nearly commutes with `w`. -/
theorem norm_comm_le (y : UMat d) (w z : Mat d) :
    ‖(y : Mat d) * w - w * (y : Mat d)‖ ≤ ‖(y : Mat d) * z - z * (y : Mat d)‖ + 2 * ‖w - z‖ := by
  have e : (y : Mat d) * w - w * (y : Mat d)
      = ((y : Mat d) * z - z * (y : Mat d)) + ((y : Mat d) * (w - z) - (w - z) * (y : Mat d)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have h1 := norm_sub_le ((y : Mat d) * (w - z)) ((w - z) * (y : Mat d))
  rw [norm_unitary_mul, norm_mul_unitary] at h1
  rw [e]
  linarith [norm_add_le ((y : Mat d) * z - z * (y : Mat d)) ((y : Mat d) * (w - z) - (w - z) * (y : Mat d))]

/-- If `w` is close to `z`, and `z x` is nearly `-x z`, then `w x` is nearly `-x w`. -/
theorem norm_anticomm_le (x : UMat d) (w z : Mat d) :
    ‖w * (x : Mat d) + (x : Mat d) * w‖ ≤ ‖z * (x : Mat d) + (x : Mat d) * z‖ + 2 * ‖w - z‖ := by
  have e : w * (x : Mat d) + (x : Mat d) * w
      = (z * (x : Mat d) + (x : Mat d) * z) + ((w - z) * (x : Mat d) + (x : Mat d) * (w - z)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have h1 := norm_add_le ((w - z) * (x : Mat d)) ((x : Mat d) * (w - z))
  rw [norm_unitary_mul, norm_mul_unitary] at h1
  rw [e]
  linarith [norm_add_le (z * (x : Mat d) + (x : Mat d) * z) ((w - z) * (x : Mat d) + (x : Mat d) * (w - z))]

/-- If `z x` is nearly `c x z` and `c` is nearly `-1`, then `z x` is nearly `-x z`. -/
theorem norm_notice_le (z x c : UMat d) (P Q : Mat d) :
    ‖(z : Mat d) * (x : Mat d) + (x : Mat d) * (z : Mat d)‖
      ≤ ‖P - (z : Mat d) * (x : Mat d)‖ + ‖P - (c : Mat d) * Q‖ + ‖Q - (x : Mat d) * (z : Mat d)‖ + ‖(c : Mat d) + 1‖ := by
  have e : (z : Mat d) * (x : Mat d) + (x : Mat d) * (z : Mat d)
      = (P - (c : Mat d) * Q) - (P - (z : Mat d) * (x : Mat d)) + (c : Mat d) * (Q - (x : Mat d) * (z : Mat d))
        + ((c : Mat d) + 1) * (((x * z : UMat d)) : Mat d) := by
    show _ = (P - (c : Mat d) * Q) - (P - (z : Mat d) * (x : Mat d)) + (c : Mat d) * (Q - (x : Mat d) * (z : Mat d))
        + ((c : Mat d) + 1) * ((x : Mat d) * (z : Mat d))
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul]
    abel
  have h1 := norm_sub_le (P - (c : Mat d) * Q) (P - (z : Mat d) * (x : Mat d))
  have h2 := norm_add_le ((P - (c : Mat d) * Q) - (P - (z : Mat d) * (x : Mat d)))
    ((c : Mat d) * (Q - (x : Mat d) * (z : Mat d)))
  have h3 := norm_add_le ((P - (c : Mat d) * Q) - (P - (z : Mat d) * (x : Mat d))
    + (c : Mat d) * (Q - (x : Mat d) * (z : Mat d))) (((c : Mat d) + 1) * (((x * z : UMat d)) : Mat d))
  rw [norm_unitary_mul] at h2
  rw [norm_mul_unitary] at h3
  rw [e]
  linarith

end One

/-! ### In good models -/

variable {S G : Type} [Fintype S] [Group G]

/-- Near the matrix of an element with square `1` there is a self-adjoint unitary matrix. -/
theorem exists_check {z : G} (hz : z * z = 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G,
    ∃ w : UMat M.1, (w : Mat M.1)ᴴ = (w : Mat M.1) ∧ ‖(w : Mat M.1) - (M.2 z : Mat M.1)‖ ≤ ε := by
  filter_upwards [lateOp_mul z z (half_pos hε), lateOp_one (G := G) (half_pos hε)] with M h1 h2
  obtain ⟨w, hw, h3⟩ := Lamps.exists_herm_near_op (M.2 z)
  refine ⟨w, hw, h3.trans ?_⟩
  rw [hz, norm_sub_rev] at h1
  linarith [norm_sub_le_norm_sub_add_norm_sub ((M.2 z : Mat M.1) * (M.2 z : Mat M.1)) (M.2 (1 : G) : Mat M.1) 1]

/-- **In a good enough model for the operator norm, the matrix of `c` is not near `-1`.** -/
theorem Rules.awayOp (R : Rules S G) (hS : Nonempty S) : Lamps.AwayOp R.c := by
  -- the length of the products
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ t, ∃ w : List S, w.length ≤ L ∧ R.plus t = (w.map R.s).prod := by
    choose w hw using fun t => exists_word R.s_sq (R.plus_mem t)
    exact ⟨Finset.univ.sup fun t => (w t).length, fun t =>
      ⟨w t, Finset.le_sup (f := fun t => (w t).length) (Finset.mem_univ t), hw t⟩⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Fintype.card S * (L : ℝ) ^ 2 + 1 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- the number of rooms, and the averages
  obtain ⟨n, hn⟩ := exists_nat_ge (4 * K + 1)
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by exact_mod_cast hn1
  obtain ⟨D, hD⟩ : ∃ D : Crew S G n, D = R.crew n := ⟨_, rfl⟩
  have hDs : D.s = R.s := by rw [hD]; rfl
  have hDcopy : ∀ i t, D.copy i t = copyBy R.σ (R.p i) (R.s t) := fun i t => by rw [hD]; rfl
  have hDL : ∀ t, ∃ w : List S, w.length ≤ L ∧ D.plus t = (w.map D.s).prod := by rw [hD]; exact hL
  obtain ⟨q, C, hC, hfree⟩ := D.free (allLists G) hS hDL
  rw [← hK, hDs] at hfree
  obtain ⟨C', hC', hctl⟩ := Lamps.exists_ctl R.z₀_mem
  -- how quiet the lists are, and how good the model
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 1 / (200 * (C + C' + 1)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hmC : (C + C' + 1) * m = 1 / 200 := by
    have h1 : C + C' + 1 ≠ 0 := by positivity
    rw [hm]
    field_simp
  have hCm : C * m ≤ 1 / 200 := by
    have h1 : 0 ≤ C' * m := mul_nonneg hC' hm0.le
    linarith
  have hCm' : C' * m ≤ 1 / 200 := by
    have h1 : 0 ≤ C * m := mul_nonneg hC hm0.le
    linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = m ^ 2 := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hsqrt : √l = m := by rw [hl, Real.sqrt_sq hm0.le]
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ l / 8 ∧ ε ≤ 1 / 400 :=
    ⟨min (l / 8) (1 / 400), lt_min (by positivity) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨κ, hκ0, hκ1, hκl⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 300 ∧ 34 * Fintype.card S * κ ≤ l := by
    have hc : (0 : ℝ) < 34 * Fintype.card S + 1 := by positivity
    have h1 := (le_div_iff₀ hc).1 (min_le_right (1 / 300 : ℝ) (l / (34 * Fintype.card S + 1)))
    have h3 : (0 : ℝ) < min (1 / 300) (l / (34 * Fintype.card S + 1)) := lt_min (by norm_num) (div_pos hl0 hc)
    exact ⟨_, h3, min_le_left _ _, by linarith⟩
  have hκ8 : 0 < κ / 8 := by positivity
  refine awayOp_of_lateOp R.c_sq (fun g => (R.c_comm g).eq) hκ8 ?_
  -- what holds in a good model
  have e1 := (eventually_all (ι := Fin n × S)).2 fun a => lateOp_eq (R.copy_comm_x a.1 a.2).eq hκ8
  have e2 := (eventually_all (ι := Fin n × S)).2 fun a => lateOp_eq (R.copy_comm_z₀ a.1 a.2).eq hκ8
  have e3 := (eventually_all (ι := Fin n × S)).2 fun a =>
    lateOp_eq (copyBy_carry R.σ_sq (R.p_sq a.1) (R.s a.2)) hκ8
  filter_upwards [hfree ε hε0, (allLists G).ctl hC' hctl hε0, exists_check R.z₀_sq hκ8, lateOp_mul R.z₀ R.x hκ8,
    lateOp_mul R.c (R.x * R.z₀) hκ8, lateOp_mul R.x R.z₀ hκ8, e1, e2, e3] with M h1 h2 h3 h4 h5 h6 h7 h8 h9 hd hc
  obtain ⟨w, hw, hwz⟩ := h3
  have henergy : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), esq (Lamps.fam M R.s) Z ≤ l →
      energy (Lamps.fam M R.s) Z ≤ m := fun ι _ Z hZ => by
    rw [← hsqrt]
    exact Real.sqrt_le_sqrt hZ
  refine no_twice hd hn0 (s := Lamps.fam M R.s) (r := fun i => Lamps.fam M (D.copy i))
    (Λ := fun i => avgLin M.2 (D.Lam q i)) (x := M.2 R.x) (w := w) (y := fun i => M.2 (R.σ * R.p i)) hl0 hκ0.le hκ1 hκl hw
    ?_ (fun i t => ?_) (fun i t => ?_) (fun i t => ?_) (fun i ι _ Z W hW hZ => ?_) (fun i ι _ Z => ?_)
    (fun ι _ Z hZ hsZ => ?_) (fun i ι _ Z hZ hsZ => ?_) fun ι _ Z hZ hsZ => ?_
  · -- the check notices the switch
    have h10 := norm_notice_le (M.2 R.z₀) (M.2 R.x) (M.2 R.c) (M.2 (R.z₀ * R.x) : Mat M.1) (M.2 (R.x * R.z₀) : Mat M.1)
    have h11 := norm_anticomm_le (M.2 R.x) (w : Mat M.1) (M.2 R.z₀ : Mat M.1)
    have h12 : R.z₀ * R.x = R.c * (R.x * R.z₀) := by rw [R.notice, mul_assoc]
    rw [← h12] at h5
    linarith
  · -- the copies commute with the switch
    show ‖(M.2 (D.copy i t) : Mat M.1) * (M.2 R.x : Mat M.1) - (M.2 R.x : Mat M.1) * (M.2 (D.copy i t) : Mat M.1)‖ ≤ κ
    rw [hDcopy]
    exact (h7 (i, t)).trans (by linarith)
  · -- and with the check
    show ‖(M.2 (D.copy i t) : Mat M.1) * (w : Mat M.1) - (w : Mat M.1) * (M.2 (D.copy i t) : Mat M.1)‖ ≤ κ
    have h10 := norm_comm_le (M.2 (D.copy i t)) (w : Mat M.1) (M.2 R.z₀ : Mat M.1)
    have h11 : ‖(M.2 (D.copy i t) : Mat M.1) * (M.2 R.z₀ : Mat M.1) - (M.2 R.z₀ : Mat M.1) * (M.2 (D.copy i t) : Mat M.1)‖
        ≤ κ / 8 := by
      rw [hDcopy]
      exact h8 (i, t)
    linarith
  · -- the way from room `i` to the whole hotel
    show ‖(M.2 (R.s t) : Mat M.1) * (M.2 (R.σ * R.p i) : Mat M.1)
      - (M.2 (R.σ * R.p i) : Mat M.1) * (M.2 (D.copy i t) : Mat M.1)‖ ≤ κ
    rw [hDcopy]
    exact (h9 (i, t)).trans (by linarith)
  · have h10 := honest_act (D.isAvg_Lam q i hS) M.2 (fun _ => hW) hZ
    rwa [act_eq] at h10
  · have h10 := lnorm_act_avg_le M.2 Z (D.isAvg_Lam q i hS)
    rwa [act_eq] at h10
  · -- copies are free
    have h10 := (h1 ι Z hZ).1
    simp only [act_eq] at h10
    have h11 := mul_le_mul_of_nonneg_left hsZ hK0
    have h12 : (4 * K + 1) * (3 / 8 * l) ≤ n * (3 / 8 * l) := mul_le_mul_of_nonneg_right hn (by positivity)
    have h13 : 0 ≤ K * l := mul_nonneg hK0 hl0.le
    linarith
  · -- the averages hardly change a quiet list
    have h10 := (h1 ι Z hZ).2 i
    rw [act_eq] at h10
    have h11 := mul_le_mul_of_nonneg_left (henergy ι Z hsZ) hC
    linarith
  · -- the check hardly changes a quiet list
    have h10 := h2 ι Z hZ
    have h11 := mul_le_mul_of_nonneg_left (henergy ι Z hsZ) hC'
    have h12 := lnorm_lconj_sub_le_norm w (M.2 R.z₀) Z
    have h13 := mul_le_mul hwz hZ (lnorm_nonneg Z) hκ8.le
    have h14 := lnorm_sub_le (lconj w Z) (lconj (M.2 R.z₀) Z) Z
    linarith

/-- **The worst case.**  From the rules (1) to (4), no imitation whose errors are small in the operator norm sees `c`. -/
theorem worstCase : WorstCase := by
  intro S G _ _ R φ hφ
  by_cases hS : Nonempty S
  · exact tendsto_of_awayOp (R.awayOp hS) hφ
  · rw [R.c_eq_one hS]
    exact tendsto_one hφ

end GroupApproximation.TwoTapes.Unseen
