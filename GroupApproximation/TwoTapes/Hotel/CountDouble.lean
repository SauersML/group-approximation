import GroupApproximation.TwoTapes.Hotel.CountQuiet
import GroupApproximation.TwoTapes.Hotel.Double
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Counting quiet matrices: the switch doubles the space

Step 2 of the proof that the group is not MF, for models that are good in operator norm.  Let `x'` be the switch and
`z'` the check of one room, and `P = (1 + z') / 2` (`halfLin` in `CountQuiet.lean`).

* `op_near_Lam`: the averages `Λ_i` hardly move a quiet matrix;
* `op_turn`: if `c` is close to `-1`, then the check of a room turns the switch of this room almost into its
  negative, as a factor on the left of any matrix;
* `op_perp` (first half of Step 2): so `P a` and `x' P b` are perpendicular up to a small multiple of `|a| |b|`, for
  all matrices `a` and `b`;
* `op_double` (second half): there is a level `l > 0` such that for every space `U` of matrices with
  `E(v)² ≤ l |v|²` the matrices `u = P Λ_i v + x' P Λ_i w` with `v, w` in `U` form a space of twice the dimension,
  and `|u|² ≥ 4/5 (|v|² + |w|²)`.  The linear algebra is in `Double.lean`.

The operator norm occurs only in `op_mul`, `op_turn` and `op_perp`; its instances are not opened for the statements
about spaces.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### One model -/

section One

variable {d : ℕ}

/-- A matrix as a factor on the left. -/
def mulLin (y : Mat d) : Mat d →ₗ[ℂ] Mat d where
  toFun v := y * v
  map_add' := Matrix.mul_add y
  map_smul' c v := Matrix.mul_smul y c v

/-- Step 2 for matrices: `Λ` is an average, `y` the matrix of the switch, `z` that of the check. -/
theorem exists_double_mat {z y : UMat d} {κ : ℝ} (hκ : κ ≤ 1 / 20) (hp : Perp z y κ) {Λ : Mat d →ₗ[ℂ] Mat d}
    (hΛ : ∀ v, mnorm (Λ v) ≤ mnorm v) {U : Submodule ℂ (Mat d)}
    (hU : ∀ v ∈ U, mnorm (halfLin z (Λ v) - v) ≤ 51 / 1000 * mnorm v) :
    ∃ U₂ : Submodule ℂ (Mat d), Module.finrank ℂ U₂ = 2 * Module.finrank ℂ U ∧ ∀ u ∈ U₂, ∃ v ∈ U, ∃ w ∈ U,
      u = halfLin z (Λ v) + (y : Mat d) * halfLin z (Λ w) ∧ 4 / 5 * (msq v + msq w) ≤ msq u := by
  -- `P Λ v` is hardly shorter than `v`
  have h1 : ∀ v ∈ U, 9 / 10 * msq v ≤ msq (halfLin z (Λ v)) := fun v hv => by
    have h2 := mnorm_sub_le v (halfLin z (Λ v)) 0
    rw [sub_zero, sub_zero, mnorm_sub_rev] at h2
    have h3 : 949 / 1000 * mnorm v ≤ mnorm (halfLin z (Λ v)) := by linarith [hU v hv]
    have h4 : 0 ≤ 949 / 1000 * mnorm v := mul_nonneg (by norm_num) (mnorm_nonneg v)
    have h5 := pow_le_pow_left₀ h4 h3 2
    rw [mul_pow, mnorm_sq, mnorm_sq] at h5
    linarith [msq_nonneg v]
  -- the two parts are perpendicular, so they do not cancel
  have h2 : ∀ v ∈ U, ∀ w ∈ U,
      4 / 5 * (msq v + msq w) ≤ msq (halfLin z (Λ v) + (y : Mat d) * halfLin z (Λ w)) := fun v hv w hw => by
    have a1 := (abs_le.1 (hp.msq_add (Λ v) (Λ w))).1
    have a2 : mnorm (Λ v) * mnorm (Λ w) ≤ (msq v + msq w) / 2 := by
      have h := mul_le_mul (hΛ v) (hΛ w) (mnorm_nonneg _) (mnorm_nonneg _)
      rw [← mnorm_sq v, ← mnorm_sq w]
      linarith [two_mul_le_add_sq (mnorm v) (mnorm w)]
    have a3 : κ * (mnorm (Λ v) * mnorm (Λ w)) ≤ 1 / 20 * ((msq v + msq w) / 2) :=
      mul_le_mul hκ a2 (mul_nonneg (mnorm_nonneg _) (mnorm_nonneg _)) (by norm_num)
    linarith [h1 v hv, h1 w hw, msq_nonneg v, msq_nonneg w]
  have h0 : ∀ m : Mat d, msq m = 0 → m = 0 := fun m hm =>
    eq_zero_of_mnorm (by rw [mnorm, hm, Real.sqrt_zero])
  obtain ⟨U₂, h3, h4⟩ := Count.exists_double (V := halfLin z ∘ₗ Λ) (X := mulLin (y : Mat d)) (U := U)
    fun v hv w hw h => by
      have h5 := h2 v hv w hw
      have h6 : halfLin z (Λ v) + (y : Mat d) * halfLin z (Λ w) = 0 := h
      rw [h6, ← mnorm_sq (0 : Mat d), mnorm_zero, zero_pow two_ne_zero] at h5
      have h7 := msq_nonneg v
      have h8 := msq_nonneg w
      exact ⟨h0 v (by linarith), h0 w (by linarith)⟩
  refine ⟨U₂, h3, fun u hu => ?_⟩
  obtain ⟨v, hv, w, hw, e⟩ := h4 u hu
  refine ⟨v, hv, w, hw, e, ?_⟩
  rw [e]
  exact h2 v hv w hw

open scoped Matrix.Norms.L2Operator in
/-- If `z y` is nearly `c w`, `y z` is nearly `w`, and `c` is nearly `-1`, then the conjugation by `z` turns the
factor `y` nearly into `-y`. -/
theorem mnorm_turn_le (z y w : UMat d) (c r : Mat d) {ε γ : ℝ} (h1 : ‖(z : Mat d) * (y : Mat d) - r‖ ≤ ε)
    (h2 : ‖r - c * (w : Mat d)‖ ≤ ε) (h3 : ‖(y : Mat d) * (z : Mat d) - (w : Mat d)‖ ≤ ε) (h4 : ‖c + 1‖ ≤ γ)
    (v : Mat d) :
    mnorm (conjLin z ((y : Mat d) * v) + (y : Mat d) * conjLin z v) ≤ (3 * ε + γ) * mnorm v := by
  obtain ⟨u, hu⟩ : ∃ u : Mat d, u = v * (z : Mat d)ᴴ := ⟨_, rfl⟩
  have hn : mnorm u = mnorm v := by
    rw [hu, ← coe_inv_eq]
    exact congrArg Real.sqrt (msq_mul_unitary v z⁻¹)
  have hw : mnorm ((w : Mat d) * u) = mnorm v := (congrArg Real.sqrt (msq_unitary_mul w u)).trans hn
  have e : conjLin z ((y : Mat d) * v) + (y : Mat d) * conjLin z v
      = (c + 1) * ((w : Mat d) * u) + ((z : Mat d) * (y : Mat d) - r) * u + (r - c * (w : Mat d)) * u
        + ((y : Mat d) * (z : Mat d) - (w : Mat d)) * u := by
    change (z : Mat d) * ((y : Mat d) * v) * (z : Mat d)ᴴ + (y : Mat d) * ((z : Mat d) * v * (z : Mat d)ᴴ) = _
    rw [hu]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hm := mnorm_nonneg v
  have b0 : mnorm ((c + 1) * ((w : Mat d) * u)) ≤ γ * mnorm v := by
    refine (mnorm_norm_mul_le _ _).trans ?_
    rw [hw]
    exact mul_le_mul_of_nonneg_right h4 hm
  have b1 : mnorm (((z : Mat d) * (y : Mat d) - r) * u) ≤ ε * mnorm v := by
    refine (mnorm_norm_mul_le _ _).trans ?_
    rw [hn]
    exact mul_le_mul_of_nonneg_right h1 hm
  have b2 : mnorm ((r - c * (w : Mat d)) * u) ≤ ε * mnorm v := by
    refine (mnorm_norm_mul_le _ _).trans ?_
    rw [hn]
    exact mul_le_mul_of_nonneg_right h2 hm
  have b3 : mnorm (((y : Mat d) * (z : Mat d) - (w : Mat d)) * u) ≤ ε * mnorm v := by
    refine (mnorm_norm_mul_le _ _).trans ?_
    rw [hn]
    exact mul_le_mul_of_nonneg_right h3 hm
  have t1 := mnorm_add_le ((c + 1) * ((w : Mat d) * u) + ((z : Mat d) * (y : Mat d) - r) * u
    + (r - c * (w : Mat d)) * u) (((y : Mat d) * (z : Mat d) - (w : Mat d)) * u)
  have t2 := mnorm_add_le ((c + 1) * ((w : Mat d) * u) + ((z : Mat d) * (y : Mat d) - r) * u)
    ((r - c * (w : Mat d)) * u)
  have t3 := mnorm_add_le ((c + 1) * ((w : Mat d) * u)) (((z : Mat d) * (y : Mat d) - r) * u)
  have hs : (3 * ε + γ) * mnorm v = γ * mnorm v + ε * mnorm v + ε * mnorm v + ε * mnorm v := by ring
  rw [e, hs]
  linarith

end One

/-! ### Good models -/

variable {S G : Type} [Fintype S] [Group G] (D : Hotel S G)

/-- **The averages hardly move a quiet matrix.**  This holds for every power `q`. -/
theorem op_near_Lam (hS : Nonempty S) (n q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in lateOp G,
    ∀ (i : Fin n) (v : Mat M.1),
      mnorm (avgLin M.2 (D.Lam q i) v - v) ≤ C * √(esqOne (Lamps.fam M D.s) v) + ε * mnorm v := by
  obtain ⟨C, hC, hn⟩ := (allLists G).near_Lam D hS n q
  refine ⟨C, hC, fun ε hε => ?_⟩
  filter_upwards [hn ε hε] with M h2 i v
  obtain ⟨r, y, hr, hy, hvr, rfl⟩ := exists_unit v
  have h3 := h2 i Unit (fun _ => y) ((lnorm_unit y).trans_le hy)
  have e1 : lnorm (act M.2 (fun _ : Unit => y) (D.Lam q i) - fun _ => y) = mnorm (avgLin M.2 (D.Lam q i) y - y) := by
    rw [act_eq]; exact lnorm_unit (avgLin M.2 (D.Lam q i) y - y)
  have e2 : energy (Lamps.fam M D.s) (fun _ : Unit => y) = √(esqOne (Lamps.fam M D.s) y) := by
    rw [energy, esqOne_eq]
  rw [e1, e2] at h3
  rw [avgLin_rsmul, ← smul_sub, mnorm_rsmul r (avgLin M.2 (D.Lam q i) y - y), abs_of_nonneg hr, hvr,
    esqOne_rsmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  exact (mul_le_mul_of_nonneg_left h3 hr).trans_eq (by ring)

open scoped Matrix.Norms.L2Operator in
/-- A product of moves acts nearly as its factors do, one after another. -/
theorem op_mul (g h : G) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G, ∀ v : Mat M.1,
    mnorm (conjLin (M.2 (g * h)) v - conjLin (M.2 g) (conjLin (M.2 h) v)) ≤ ε * mnorm v := by
  filter_upwards [lateOp_mul g h (half_pos hε)] with M h1 v
  have h2 : mnorm (conjLin (M.2 (g * h)) v - conjLin (M.2 g) (conjLin (M.2 h) v))
      ≤ 2 * (‖(M.2 (g * h) : Mat M.1) - (M.2 g : Mat M.1) * (M.2 h : Mat M.1)‖ * mnorm v) := by
    have h3 := lnorm_lconj_sub_le_norm (M.2 (g * h)) (M.2 g * M.2 h) fun _ : Unit => v
    rw [lconj_mul, lnorm_unit v] at h3
    exact (lnorm_unit (conjLin (M.2 (g * h)) v - conjLin (M.2 g) (conjLin (M.2 h) v))).symm.trans_le h3
  linarith [mul_le_mul_of_nonneg_right h1 (mnorm_nonneg v)]

/-- What has the square `1` in the group nearly has the square `1` as a move. -/
theorem op_sq {g : G} (hg : g * g = 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G, ∀ v : Mat M.1,
    mnorm (v - conjLin (M.2 g) (conjLin (M.2 g) v)) ≤ ε * mnorm v := by
  filter_upwards [op_mul g g (half_pos hε), op_mul (1 : G) 1 (half_pos hε)] with M h1 h2 v
  have h3 := h1 v
  have h4 := h2 v
  rw [hg] at h3
  rw [mul_one, ← map_sub, mnorm_conjLin] at h4
  linarith [mnorm_sub_le v (conjLin (M.2 1) v) (conjLin (M.2 g) (conjLin (M.2 g) v))]

open scoped Matrix.Norms.L2Operator in
/-- **The check turns the switch.**  If `c` is close to `-1`, then the check of room `k` carries `x' v` nearly to
`-x' (z' v)`, where `x'` is the switch of this room. -/
theorem op_turn (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G, ‖(M.2 D.c : Mat M.1) + 1‖ ≤ ε → ∀ v : Mat M.1,
    mnorm (conjLin (M.2 (D.check k)) ((M.2 (D.sw k) : Mat M.1) * v)
      + (M.2 (D.sw k) : Mat M.1) * conjLin (M.2 (D.check k)) v) ≤ 4 * ε * mnorm v := by
  filter_upwards [lateOp_mul (D.check k) (D.sw k) hε, lateOp_mul D.c (D.sw k * D.check k) hε,
    lateOp_mul (D.sw k) (D.check k) hε] with M h1 h2 h3 hc v
  rw [← D.check_sw k] at h2
  rw [norm_sub_rev] at h1 h3
  refine (mnorm_turn_le (M.2 (D.check k)) (M.2 (D.sw k)) (M.2 (D.sw k * D.check k)) (M.2 D.c : Mat M.1)
    (M.2 (D.check k * D.sw k) : Mat M.1) h1 h2 h3 hc v).trans_eq ?_
  ring

open scoped Matrix.Norms.L2Operator in
/-- **Step 2, first half.**  If `c` is close enough to `-1`, then for all matrices `a` and `b` the matrices `P a` and
`x' P b` are perpendicular up to `κ |a| |b|`, where `x'` is the switch of room `k`, `z'` its check and
`P = (1 + z') / 2`. -/
theorem op_perp (k : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ M in lateOp G, ‖(M.2 D.c : Mat M.1) + 1‖ ≤ κ / 8 →
    Perp (M.2 (D.check k)) (M.2 (D.sw k)) κ := by
  have h0 : 0 < κ / 8 := by positivity
  filter_upwards [op_turn D k h0, op_sq (D.check_sq k) hκ] with M h1 h2 hc
  exact perp_of_turn _ _ hκ.le h2 fun b => (h1 hc b).trans_eq (by ring)

/-- **Step 2, second half.**  There is a level `l` such that a space of matrices that are quiet at this level is
doubled by the switch of room `k`.  The hypothesis `Perp` is the result of `op_perp`. -/
theorem op_double (hS : Nonempty S) (n q k : ℕ) : ∃ l : ℝ, 0 < l ∧ ∀ᶠ M in lateOp G, ∀ κ : ℝ, κ ≤ 1 / 20 →
    Perp (M.2 (D.check k)) (M.2 (D.sw k)) κ →
    ∀ (i : Fin n) (U : Submodule ℂ (Mat M.1)), (∀ v ∈ U, esqOne (Lamps.fam M D.s) v ≤ l * msq v) →
      ∃ U₂ : Submodule ℂ (Mat M.1), Module.finrank ℂ U₂ = 2 * Module.finrank ℂ U ∧ ∀ u ∈ U₂, ∃ v ∈ U, ∃ w ∈ U,
        u = halfLin (M.2 (D.check k)) (avgLin M.2 (D.Lam q i) v)
            + (M.2 (D.sw k) : Mat M.1) * halfLin (M.2 (D.check k)) (avgLin M.2 (D.Lam q i) w) ∧
          4 / 5 * (msq v + msq w) ≤ msq u := by
  obtain ⟨C₁, hC₁, h1⟩ := D.op_near_Lam hS n q
  obtain ⟨C₂, hC₂, h2⟩ := D.op_ctl (D.check_mem k)
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + C₂ + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; linarith
  obtain ⟨r, hr0, hrC⟩ : ∃ r : ℝ, 0 < r ∧ r * C = 1 / 20 :=
    ⟨1 / 20 / C, div_pos (by norm_num) hC0, div_mul_cancel₀ _ hC0.ne'⟩
  have h0 : (0 : ℝ) < 1 / 2000 := by norm_num
  refine ⟨r ^ 2, pow_pos hr0 2, ?_⟩
  filter_upwards [h1 (1 / 2000) h0, h2 (1 / 2000) h0] with M a1 a2 κ hκ hp i U hU
  refine exists_double_mat hκ hp (fun v => Real.sqrt_le_sqrt (msq_avgLin_le M.2 (D.isAvg_Lam q i hS) v))
    fun v hv => ?_
  -- `Λ_i` and the check hardly move `v`, because `v` is quiet; so `P Λ_i v` is close to `v`
  have hs : √(esqOne (Lamps.fam M D.s) v) ≤ r * mnorm v := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hr0.le (mnorm_nonneg v), ?_⟩
    rw [mul_pow, mnorm_sq]
    exact hU v hv
  have e1 : halfLin (M.2 (D.check k)) (avgLin M.2 (D.Lam q i) v) - v
      = halfLin (M.2 (D.check k)) (avgLin M.2 (D.Lam q i) v - v)
        + (1 / 2 : ℂ) • (conjLin (M.2 (D.check k)) v - v) := by
    rw [map_sub, halfLin_apply _ v]
    module
  have b1 := mnorm_add_le (halfLin (M.2 (D.check k)) (avgLin M.2 (D.Lam q i) v - v))
    ((1 / 2 : ℂ) • (conjLin (M.2 (D.check k)) v - v))
  rw [← e1, mnorm_half] at b1
  have b2 := mnorm_halfLin_le (M.2 (D.check k)) (avgLin M.2 (D.Lam q i) v - v)
  have b3 : (C₁ + C₂) * √(esqOne (Lamps.fam M D.s) v) ≤ C * (r * mnorm v) :=
    mul_le_mul (by rw [hC]; linarith) hs (Real.sqrt_nonneg _) hC0.le
  have b4 : C * (r * mnorm v) = 1 / 20 * mnorm v := by rw [← hrC]; ring
  rw [b4] at b3
  linarith [a1 i v, a2 v, mul_nonneg hC₂ (Real.sqrt_nonneg (esqOne (Lamps.fam M D.s) v)), mnorm_nonneg v]

end

end GroupApproximation.TwoTapes.Hotel
