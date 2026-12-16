import GroupApproximation.TwoTapes.Hotel.CopiesModels
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Counting quiet matrices: the doubled space is quiet

Steps 3 and 4 of the proof that the group is not MF.  Let `E_i` be the energy in room `i`, `Λ_i` the averages of
"Copies are free", `x'` the switch and `z'` the check of another room `k`, and `P = (1 + z') / 2`.

* `asVec`: a matrix as a vector; `inner_asVec` says that its inner product is the one of the text;
* `halfLin`: the map `P`;
* `Perp`: for all matrices `a` and `b`, `P a` and `x' P b` are perpendicular up to `κ |a| |b|`.  Good models in which
  `c` is close to `-1` have this property: this is the first half of Step 2, `op_perp` in `CountDouble.lean`;
* `Perp.msq_add`: so the squares of their lengths add up.

In a model that is good in operator norm:

* `op_doubled_quiet` (Step 3): `E_i (P a + x' P b) ^ 2` is at most `E_i a ^ 2 + E_i b ^ 2`, up to a small error.
  The proof uses this for `a = Λ_i v` and `b = Λ_i w`.  Here `x'` is a factor on the left and does not act as a move;
* `op_look` (Step 4): what is quiet in room `i` is quiet for the programs, when we look at it from room `i`.
-/

open Filter Matrix
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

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

theorem mnorm_csmul (c : ℂ) (x : Mat d) : mnorm (c • x) = ‖c‖ * mnorm x := by
  have h : msq (c • x) = ‖c‖ ^ 2 * msq x := by
    simp only [msq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc]
  change √(msq (c • x)) = ‖c‖ * √(msq x)
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- A move that nearly commutes with a unitary matrix `y` nearly respects `y` as a factor on the left. -/
theorem mnorm_move_mul_sub_le (g y : UMat d) (b : Mat d) :
    mnorm (conjLin g ((y : Mat d) * b) - (y : Mat d) * conjLin g b)
      ≤ ‖(g : Mat d) * (y : Mat d) - (y : Mat d) * (g : Mat d)‖ * mnorm b := by
  have e : conjLin g ((y : Mat d) * b) - (y : Mat d) * conjLin g b
      = ((g : Mat d) * (y : Mat d) - (y : Mat d) * (g : Mat d)) * (b * (g : Mat d)ᴴ) := by
    change (g : Mat d) * ((y : Mat d) * b) * (g : Mat d)ᴴ - (y : Mat d) * ((g : Mat d) * b * (g : Mat d)ᴴ) = _
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
  have h : mnorm (b * (g : Mat d)ᴴ) = mnorm b := by
    rw [← coe_inv_eq]
    exact mnorm_mul_unitary b g⁻¹
  rw [e, ← h]
  exact mnorm_norm_mul_le _ _

/-- A move that nearly commutes with a unitary matrix `y` moves `y b` nearly as much as `b`. -/
theorem mnorm_move_mul_le (g y : UMat d) (b : Mat d) :
    mnorm (conjLin g ((y : Mat d) * b) - (y : Mat d) * b)
      ≤ mnorm (conjLin g b - b) + ‖(g : Mat d) * (y : Mat d) - (y : Mat d) * (g : Mat d)‖ * mnorm b := by
  have e : conjLin g ((y : Mat d) * b) - (y : Mat d) * b
      = (y : Mat d) * (conjLin g b - b) + (conjLin g ((y : Mat d) * b) - (y : Mat d) * conjLin g b) := by
    rw [Matrix.mul_sub]
    abel
  rw [e]
  exact (mnorm_add_le _ _).trans (add_le_add (mnorm_unitary_mul y _).le (mnorm_move_mul_sub_le g y b))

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

/-! ### Matrices as vectors -/

section Vectors

variable {d : ℕ}

/-- A matrix as a vector in a Hilbert space. -/
def asVec : Mat d →ₗ[ℂ] EuclideanSpace ℂ (Unit × Fin d × Fin d) :=
  lvec ∘ₗ LinearMap.pi fun _ : Unit => LinearMap.id

theorem norm_asVec (v : Mat d) : ‖asVec v‖ = mnorm v :=
  (lnorm_eq fun _ : Unit => v).symm.trans (lnorm_unit v)

theorem norm_asVec_sq (v : Mat d) : ‖asVec v‖ ^ 2 = msq v := by rw [norm_asVec, mnorm_sq]

theorem asVec_injective : Function.Injective (asVec (d := d)) :=
  (injective_iff_map_eq_zero (asVec (d := d))).2 fun v h =>
    eq_zero_of_mnorm (by rw [← norm_asVec, h, norm_zero])

/-- The inner product of two matrices is the average of the diagonal entries of `u* v`. -/
theorem inner_asVec (u v : Mat d) : ⟪asVec u, asVec v⟫_ℂ = (uᴴ * v).trace / d := by
  have h1 : (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * (((√(d : ℝ))⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have h : ∀ a b : ℂ, ⟪(((√(d : ℝ))⁻¹ : ℝ) : ℂ) * a, (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * b⟫_ℂ
      = (starRingEnd ℂ) a * b / d := fun a b => by
    rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    linear_combination ((starRingEnd ℂ) a * b) * h1
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type, Finset.sum_comm,
    Matrix.trace, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => h (u a b) (v a b)

/-- A move keeps inner products. -/
theorem inner_conjLin (z : UMat d) (u v : Mat d) :
    ⟪asVec (conjLin z u), asVec (conjLin z v)⟫_ℂ = ⟪asVec u, asVec v⟫_ℂ := by
  have h : ∀ w, ‖asVec (conjLin z w)‖ = ‖asVec w‖ := fun w => by rw [norm_asVec, norm_asVec, mnorm_conjLin]
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [← map_add, ← map_sub, ← map_smul, h]

/-- If inner products are kept while `A` hardly changes and `B` becomes nearly `-B`, then `⟨A, B⟩` is nearly its own
negative: `A` and `B` are nearly perpendicular. -/
theorem norm_inner_le_of_turn {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {A B A' B' : F}
    {α β κ : ℝ} (h : ⟪A', B'⟫_ℂ = ⟪A, B⟫_ℂ) (hA : ‖A'‖ ≤ α) (hB : ‖B‖ ≤ β) (h1 : ‖A - A'‖ ≤ κ * α)
    (h2 : ‖B' + B‖ ≤ κ * β) : ‖⟪A, B⟫_ℂ‖ ≤ κ * (α * β) := by
  have e : (2 : ℂ) * ⟪A, B⟫_ℂ = ⟪A', B' + B⟫_ℂ + ⟪A - A', B⟫_ℂ := by
    rw [inner_add_right, inner_sub_left, h]
    ring
  have h3 : ‖⟪A', B' + B⟫_ℂ‖ ≤ α * (κ * β) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hA h2 (norm_nonneg _) ((norm_nonneg _).trans hA))
  have h4 : ‖⟪A - A', B⟫_ℂ‖ ≤ κ * α * β :=
    (norm_inner_le_norm _ _).trans (mul_le_mul h1 hB (norm_nonneg _) ((norm_nonneg _).trans h1))
  have h5 := norm_add_le (⟪A', B' + B⟫_ℂ) (⟪A - A', B⟫_ℂ)
  have h6 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [← e, norm_mul, h6] at h5
  linarith

end Vectors

/-! ### The map `P`, and perpendicular parts -/

section Half

variable {d : ℕ}

/-- `P = (1 + z) / 2`: the mean of a matrix and of what the move `z` makes of it. -/
def halfLin (z : UMat d) : Mat d →ₗ[ℂ] Mat d := (1 / 2 : ℂ) • (LinearMap.id + conjLin z)

theorem halfLin_apply (z : UMat d) (a : Mat d) : halfLin z a = (1 / 2 : ℂ) • (a + conjLin z a) := rfl

theorem mnorm_half (a : Mat d) : mnorm ((1 / 2 : ℂ) • a) = mnorm a / 2 := by
  have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [mnorm_csmul, h]
  ring

theorem mnorm_halfLin_le (z : UMat d) (a : Mat d) : mnorm (halfLin z a) ≤ mnorm a := by
  have h := mnorm_add_le a (conjLin z a)
  rw [mnorm_conjLin] at h
  rw [halfLin_apply, mnorm_half]
  linarith

theorem msq_halfLin_le (z : UMat d) (a : Mat d) : msq (halfLin z a) ≤ msq a := by
  rw [← mnorm_sq (halfLin z a), ← mnorm_sq a]
  exact pow_le_pow_left₀ (mnorm_nonneg _) (mnorm_halfLin_le z a) 2

/-- `P a` and `y P b` are perpendicular up to `κ |a| |b|`, for all matrices `a` and `b`; here `P = (1 + z) / 2`. -/
def Perp (z y : UMat d) (κ : ℝ) : Prop :=
  ∀ a b : Mat d, ‖⟪asVec (halfLin z a), asVec ((y : Mat d) * halfLin z b)⟫_ℂ‖ ≤ κ * (mnorm a * mnorm b)

/-- If `z` has nearly the square `1` and turns the factor `y` nearly into `-y`, then `P a` and `y P b` are nearly
perpendicular: `z` leaves `P a` as it is and turns `y P b` into its negative, up to small errors. -/
theorem perp_of_turn (z y : UMat d) {κ : ℝ} (hκ : 0 ≤ κ)
    (hsq : ∀ a, mnorm (a - conjLin z (conjLin z a)) ≤ κ * mnorm a)
    (hturn : ∀ b, mnorm (conjLin z ((y : Mat d) * b) + (y : Mat d) * conjLin z b) ≤ κ / 2 * mnorm b) :
    Perp z y κ := by
  intro a b
  have hz : ∀ m, mnorm (halfLin z m - conjLin z (halfLin z m)) ≤ κ / 2 * mnorm m := fun m => by
    have e : halfLin z m - conjLin z (halfLin z m) = (1 / 2 : ℂ) • (m - conjLin z (conjLin z m)) := by
      rw [halfLin_apply, map_smul, map_add]
      module
    rw [e, mnorm_half]
    linarith [hsq m]
  have hb := mnorm_halfLin_le z b
  refine norm_inner_le_of_turn (inner_conjLin z _ _) ?_ ?_ ?_ ?_
  · rw [norm_asVec, mnorm_conjLin]
    exact mnorm_halfLin_le z a
  · rw [norm_asVec, mnorm_unitary_mul]
    exact hb
  · rw [← map_sub, norm_asVec]
    linarith [hz a, mul_nonneg hκ (mnorm_nonneg a)]
  · have e : conjLin z ((y : Mat d) * halfLin z b) + (y : Mat d) * halfLin z b
        = (conjLin z ((y : Mat d) * halfLin z b) + (y : Mat d) * conjLin z (halfLin z b))
          + (y : Mat d) * (halfLin z b - conjLin z (halfLin z b)) := by
      rw [Matrix.mul_sub]
      abel
    have h1 := hturn (halfLin z b)
    have h2 := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ κ / 2)
    have h3 := mnorm_add_le (conjLin z ((y : Mat d) * halfLin z b) + (y : Mat d) * conjLin z (halfLin z b))
      ((y : Mat d) * (halfLin z b - conjLin z (halfLin z b)))
    rw [mnorm_unitary_mul] at h3
    rw [← map_add, norm_asVec, e]
    linarith [hz b]

/-- **Pythagoras.**  The squares of the lengths of `P a` and `y P b` add up. -/
theorem Perp.msq_add {z y : UMat d} {κ : ℝ} (h : Perp z y κ) (a b : Mat d) :
    |msq (halfLin z a + (y : Mat d) * halfLin z b) - (msq (halfLin z a) + msq (halfLin z b))|
      ≤ 2 * κ * (mnorm a * mnorm b) := by
  have h1 := abs_le.1 ((RCLike.abs_re_le_norm _).trans (h a b))
  have h2 := norm_add_sq (𝕜 := ℂ) (asVec (halfLin z a)) (asVec ((y : Mat d) * halfLin z b))
  rw [← map_add, norm_asVec_sq, norm_asVec_sq, norm_asVec_sq, msq_unitary_mul] at h2
  rw [h2]
  exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **Step 3, in one model.**  If the moves `g t` nearly commute with `z` and `y`, then the sum `P a + y P b` has at most
the energies of `a` and of `b` together, up to a small error: the move `g t` changes it by `P p + y P q`, where `p`
and `q` are the changes of `a` and `b`, and these two are perpendicular. -/
theorem esqOne_double_le {S : Type} [Fintype S] (g : S → UMat d) {z y : UMat d} {κ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2) (hp : Perp z y κ)
    (hz : ∀ t m, mnorm (conjLin (g t) (conjLin z m) - conjLin z (conjLin (g t) m)) ≤ κ * mnorm m)
    (hy : ∀ t, ‖(g t : Mat d) * (y : Mat d) - (y : Mat d) * (g t : Mat d)‖ ≤ κ) (a b : Mat d) :
    esqOne g (halfLin z a + (y : Mat d) * halfLin z b)
      ≤ esqOne g a + esqOne g b + 24 * Fintype.card S * κ * (msq a + msq b) := by
  obtain ⟨u, hu⟩ : ∃ u, u = halfLin z a + (y : Mat d) * halfLin z b := ⟨_, rfl⟩
  have ha := mnorm_nonneg a
  have hb := mnorm_nonneg b
  have hab : 2 * (mnorm a * mnorm b) ≤ msq a + msq b := by
    rw [← mnorm_sq a, ← mnorm_sq b]
    linarith [two_mul_le_add_sq (mnorm a) (mnorm b)]
  have h1 : ∀ t, msq (conjLin (g t) u - u)
      ≤ msq (conjLin (g t) a - a) + msq (conjLin (g t) b - b) + 24 * κ * (msq a + msq b) := fun t => by
    obtain ⟨p, hp0⟩ : ∃ p, p = conjLin (g t) a - a := ⟨_, rfl⟩
    obtain ⟨q, hq0⟩ : ∃ q, q = conjLin (g t) b - b := ⟨_, rfl⟩
    have p1 : mnorm p ≤ 2 * mnorm a := by rw [hp0]; exact mnorm_disp_le (g t) a
    have q1 : mnorm q ≤ 2 * mnorm b := by rw [hq0]; exact mnorm_disp_le (g t) b
    -- the perpendicular parts
    obtain ⟨x, hx⟩ : ∃ x, x = halfLin z p + (y : Mat d) * halfLin z q := ⟨_, rfl⟩
    have x1 : msq x ≤ msq p + msq q + 4 * κ * (msq a + msq b) := by
      have h2 := (abs_le.1 (hp.msq_add p q)).2
      have h3 : mnorm p * mnorm q ≤ 2 * mnorm a * (2 * mnorm b) :=
        mul_le_mul p1 q1 (mnorm_nonneg q) (by linarith)
      have h4 : κ * (mnorm p * mnorm q) ≤ κ * (2 * (msq a + msq b)) :=
        mul_le_mul_of_nonneg_left (by linarith) hκ
      rw [← hx] at h2
      linarith [msq_halfLin_le z p, msq_halfLin_le z q]
    have x2 : mnorm x ≤ 2 * (mnorm a + mnorm b) := by
      have h2 := mnorm_add_le (halfLin z p) ((y : Mat d) * halfLin z q)
      rw [mnorm_unitary_mul, ← hx] at h2
      linarith [mnorm_halfLin_le z p, mnorm_halfLin_le z q]
    -- the errors
    have hhalf : ∀ m, mnorm (conjLin (g t) (halfLin z m) - halfLin z (conjLin (g t) m)) ≤ κ / 2 * mnorm m := by
      intro m
      have e : conjLin (g t) (halfLin z m) - halfLin z (conjLin (g t) m)
          = (1 / 2 : ℂ) • (conjLin (g t) (conjLin z m) - conjLin z (conjLin (g t) m)) := by
        rw [halfLin_apply, halfLin_apply, map_smul, map_add]
        module
      rw [e, mnorm_half]
      linarith [hz t m]
    obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = conjLin (g t) (halfLin z a) - halfLin z (conjLin (g t) a) := ⟨_, rfl⟩
    obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = conjLin (g t) (halfLin z b) - halfLin z (conjLin (g t) b) := ⟨_, rfl⟩
    obtain ⟨e₃, he₃⟩ : ∃ e₃, e₃ = conjLin (g t) ((y : Mat d) * halfLin z b)
      - (y : Mat d) * conjLin (g t) (halfLin z b) := ⟨_, rfl⟩
    have e : conjLin (g t) u - u = x + (e₁ + ((y : Mat d) * e₂ + e₃)) := by
      simp only [hu, hx, hp0, hq0, he₁, he₂, he₃, map_add, map_sub, Matrix.mul_sub]
      abel
    have h2 : mnorm (conjLin (g t) u - u) ≤ mnorm x + 2 * κ * (mnorm a + mnorm b) := by
      have r1 := hhalf a
      have r2 := hhalf b
      have r3 := (mnorm_move_mul_sub_le (g t) y (halfLin z b)).trans
        (mul_le_mul (hy t) (mnorm_halfLin_le z b) (mnorm_nonneg _) hκ)
      rw [← he₁] at r1
      rw [← he₂] at r2
      rw [← he₃] at r3
      have s1 := mnorm_add_le x (e₁ + ((y : Mat d) * e₂ + e₃))
      have s2 := mnorm_add_le e₁ ((y : Mat d) * e₂ + e₃)
      have s3 := mnorm_add_le ((y : Mat d) * e₂) e₃
      rw [mnorm_unitary_mul] at s3
      rw [e]
      linarith [mul_nonneg hκ ha, mul_nonneg hκ hb]
    have h3 := sq_le_of_le_add (mnorm_nonneg _) (add_nonneg ha hb) (by linarith : 0 ≤ 2 * κ) (by linarith) x2 h2
    rw [mnorm_sq, mnorm_sq] at h3
    have h4 : (mnorm a + mnorm b) ^ 2 ≤ 2 * (msq a + msq b) := by
      rw [add_sq, mnorm_sq, mnorm_sq]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hκ
    rw [← hp0, ← hq0]
    linarith
  rw [← hu]
  calc esqOne g u ≤ ∑ t, (msq (conjLin (g t) a - a) + msq (conjLin (g t) b - b) + 24 * κ * (msq a + msq b)) :=
        Finset.sum_le_sum fun t _ => h1 t
    _ = esqOne g a + esqOne g b + 24 * Fintype.card S * κ * (msq a + msq b) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          esqOne, esqOne]
        ring

end Half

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

/-- **Step 3.**  In room `i` the energy of `P a + x' P b` is at most that of `a` and `b` together, up to a small
error, because the switch `x'` and the check `z'` work in another room `k`.  That `P a` and `x' P b` are
perpendicular is the first half of Step 2. -/
theorem op_doubled_quiet (n k : ℕ) (hk : ∀ i : Fin n, k ≠ i) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2) :
    ∀ᶠ M in lateOp G, Perp (M.2 (D.check k)) (M.2 (D.sw k)) κ → ∀ (i : Fin n) (a b : Mat M.1),
      esqOne (Lamps.fam M fun t => D.copy i (D.s t))
          (halfLin (M.2 (D.check k)) a + (M.2 (D.sw k) : Mat M.1) * halfLin (M.2 (D.check k)) b)
        ≤ esqOne (Lamps.fam M fun t => D.copy i (D.s t)) a + esqOne (Lamps.fam M fun t => D.copy i (D.s t)) b
          + 24 * Fintype.card S * κ * (msq a + msq b) := by
  have h1 := (eventually_all (ι := Fin n × S)).2 fun p =>
    op_eq (D.copy_comm (hk p.1).symm (D.s_mem p.2) D.z_mem).eq hκ
  have h2 := (eventually_all (ι := Fin n × S)).2 fun p =>
    lateOp_commute (D.copy_comm_sw (hk p.1) (D.s_mem p.2)) hκ
  filter_upwards [h1, h2] with M m1 m2 hp i a b
  exact esqOne_double_le _ hκ.le hκ1 hp (fun t => m1 (i, t)) (fun t => m2 (i, t)) a b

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
