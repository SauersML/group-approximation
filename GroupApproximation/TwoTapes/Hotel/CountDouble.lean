import GroupApproximation.TwoTapes.Hotel.CountQuiet
import GroupApproximation.TwoTapes.Hotel.Double
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Counting quiet matrices: the switch doubles the space

Step 2 of the proof that the group is not MF, for models that are good in operator norm.  The linear algebra is in
`Double.lean`; here are the three facts about models that it needs.

* `op_near_Lam`: the averages `Λ_i` hardly move a quiet matrix;
* `op_turn`: if `c` is close to `-1`, then the check of a room turns the switch of this room almost into its
  negative, as a factor on the left of any matrix;
* `op_double` (Step 2): there is a level `l > 0` such that every space `U` of matrices with `E(v)² ≤ l |v|²` and
  of dimension more than `3/4 D` gives a space of dimension more than `3/2 D`.  Its members are the matrices
  `Λ_i v + x' Λ_i w` with `v, w` in `U`, and `|v|² + |w|² ≤ 4 |Λ_i v + x' Λ_i w|²`.

The operator norm occurs only in `op_turn`; its instances are not opened for the statements about spaces.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### One model -/

section One

variable {d : ℕ}

theorem mnorm_csmul (c : ℂ) (x : Mat d) : mnorm (c • x) = ‖c‖ * mnorm x := by
  have h : msq (c • x) = ‖c‖ ^ 2 * msq x := by
    simp only [msq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc]
  change √(msq (c • x)) = ‖c‖ * √(msq x)
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The length of matrices, as a seminorm. -/
def mseminorm (d : ℕ) : Seminorm ℂ (Mat d) := Seminorm.of mnorm mnorm_add_le mnorm_csmul

/-- A matrix as a factor on the left. -/
def mulLin (y : Mat d) : Mat d →ₗ[ℂ] Mat d where
  toFun v := y * v
  map_add' := Matrix.mul_add y
  map_smul' c v := Matrix.mul_smul y c v

/-- Step 2 for matrices: `Λ` is an average, `y` the matrix of the switch, `Z` the check. -/
theorem exists_double_mat {Λ Z : Mat d →ₗ[ℂ] Mat d} (y : UMat d) {U : Submodule ℂ (Mat d)}
    (hZ : ∀ v, mnorm (Z v) ≤ mnorm v) (hΛ : ∀ v ∈ U, mnorm (Λ v - v) ≤ mnorm v / 17)
    (hU : ∀ v ∈ U, mnorm (Z v - v) ≤ mnorm v / 17)
    (hturn : ∀ v, mnorm (Z ((y : Mat d) * v) + (y : Mat d) * Z v) ≤ mnorm v / 10) {D : ℕ}
    (hD : 3 * D < 4 * Module.finrank ℂ U) :
    ∃ U₂ : Submodule ℂ (Mat d), 3 * D < 2 * Module.finrank ℂ U₂ ∧
      ∀ u ∈ U₂, ∃ v ∈ U, ∃ w ∈ U, u = Λ v + (y : Mat d) * Λ w ∧ msq v + msq w ≤ 4 * msq u := by
  have hX : ∀ v, mnorm (mulLin (y : Mat d) v) = mnorm v := fun v => congrArg Real.sqrt (msq_unitary_mul y v)
  obtain ⟨U₂, h1, h2⟩ := Count.exists_double_of_turn (p := mseminorm d) (Λ := Λ) (X := mulLin (y : Mat d)) (Z := Z)
    (U := U) (fun _ h => eq_zero_of_mnorm h) hZ hX hΛ hU hturn hD
  refine ⟨U₂, h1, fun u hu => ?_⟩
  obtain ⟨v, hv, w, hw, e, h⟩ := h2 u hu
  have h3 : mnorm v ^ 2 + mnorm w ^ 2 ≤ 4 * mnorm u ^ 2 := h
  rw [mnorm_sq v, mnorm_sq w, mnorm_sq u] at h3
  exact ⟨v, hv, w, hw, e, h3⟩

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
/-- **The check turns the switch.**  If `c` is close to `-1`, then the check of room `k` carries `x' v` nearly to
`-x' (z' v)`, where `x'` is the switch of this room. -/
theorem op_turn (k : ℕ) : ∀ᶠ M in lateOp G, ‖(M.2 D.c : Mat M.1) + 1‖ ≤ 1 / 20 → ∀ v : Mat M.1,
    mnorm (conjLin (M.2 (D.check k)) ((M.2 (D.sw k) : Mat M.1) * v)
      + (M.2 (D.sw k) : Mat M.1) * conjLin (M.2 (D.check k)) v) ≤ mnorm v / 10 := by
  have h0 : (0 : ℝ) < 1 / 60 := by norm_num
  filter_upwards [lateOp_mul (D.check k) (D.sw k) h0, lateOp_mul D.c (D.sw k * D.check k) h0,
    lateOp_mul (D.sw k) (D.check k) h0] with M h1 h2 h3 hc v
  rw [← D.check_sw k] at h2
  rw [norm_sub_rev] at h1 h3
  refine (mnorm_turn_le (M.2 (D.check k)) (M.2 (D.sw k)) (M.2 (D.sw k * D.check k)) (M.2 D.c : Mat M.1)
    (M.2 (D.check k * D.sw k) : Mat M.1) h1 h2 h3 hc v).trans_eq ?_
  ring

/-- **Step 2.**  There is a level `l` such that a space of matrices that are quiet at this level is doubled by the
switch of room `k`.  The hypothesis about the check and the switch is the result of `op_turn`. -/
theorem op_double (hS : Nonempty S) (n q k : ℕ) : ∃ l : ℝ, 0 < l ∧ ∀ᶠ M in lateOp G,
    (∀ v : Mat M.1, mnorm (conjLin (M.2 (D.check k)) ((M.2 (D.sw k) : Mat M.1) * v)
      + (M.2 (D.sw k) : Mat M.1) * conjLin (M.2 (D.check k)) v) ≤ mnorm v / 10) →
    ∀ (i : Fin n) (U : Submodule ℂ (Mat M.1)), (∀ v ∈ U, esqOne (Lamps.fam M D.s) v ≤ l * msq v) →
    ∀ m : ℕ, 3 * m < 4 * Module.finrank ℂ U →
      ∃ U₂ : Submodule ℂ (Mat M.1), 3 * m < 2 * Module.finrank ℂ U₂ ∧ ∀ u ∈ U₂, ∃ v ∈ U, ∃ w ∈ U,
        u = avgLin M.2 (D.Lam q i) v + (M.2 (D.sw k) : Mat M.1) * avgLin M.2 (D.Lam q i) w ∧
          msq v + msq w ≤ 4 * msq u := by
  obtain ⟨C₁, hC₁, h1⟩ := D.op_near_Lam hS n q
  obtain ⟨C₂, hC₂, h2⟩ := D.op_ctl (D.check_mem k)
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + C₂ + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; linarith
  obtain ⟨r, hr0, hrC⟩ : ∃ r : ℝ, 0 < r ∧ r * C = 1 / 20 :=
    ⟨1 / 20 / C, div_pos (by norm_num) hC0, div_mul_cancel₀ _ hC0.ne'⟩
  have h0 : (0 : ℝ) < 1 / 120 := by norm_num
  refine ⟨r ^ 2, pow_pos hr0 2, ?_⟩
  filter_upwards [h1 (1 / 120) h0, h2 (1 / 120) h0] with M a1 a2 hturn i U hU m hm
  -- a quiet matrix has a small energy
  have hs : ∀ v ∈ U, √(esqOne (Lamps.fam M D.s) v) ≤ r * mnorm v := fun v hv => by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hr0.le (mnorm_nonneg v), ?_⟩
    rw [mul_pow, mnorm_sq]
    exact hU v hv
  have hb : ∀ B : ℝ, B ≤ C → ∀ v ∈ U,
      B * √(esqOne (Lamps.fam M D.s) v) + 1 / 120 * mnorm v ≤ mnorm v / 17 := fun B hB v hv => by
    have h3 : B * √(esqOne (Lamps.fam M D.s) v) ≤ C * (r * mnorm v) :=
      mul_le_mul hB (hs v hv) (Real.sqrt_nonneg _) hC0.le
    have h4 : C * (r * mnorm v) = 1 / 20 * mnorm v := by rw [← hrC]; ring
    have h5 := mnorm_nonneg v
    rw [h4] at h3
    linarith
  exact exists_double_mat (M.2 (D.sw k)) (fun v => (mnorm_conjLin (M.2 (D.check k)) v).le)
    (fun v hv => (a1 i v).trans (hb C₁ (by rw [hC]; linarith) v hv))
    (fun v hv => (a2 v).trans (hb C₂ (by rw [hC]; linarith) v hv)) hturn hm

end

end GroupApproximation.TwoTapes.Hotel
