import GroupApproximation.TwoTapes.Crew.Patterns
import GroupApproximation.TwoTapes.Hotel.Weighing

/-!
# What is born in one room

Let `Y` be a list and `a` the four patterns of `Patterns.lean`.  The list `brood w a Y` consists of all `P (v₁ v₂ a) / √2` and
all `P (a v₂ v₁) / √2` with `v₁, v₂` in `Y`.  Here `P` keeps the part that `w` treats as it treats the pattern `a`.

The parents of such a member are `v₁` and `v₂` for the first two patterns, and only `v₁` for the other two.  It comes one
generation after the latest of its parents: `blab`.

* `bdd_brood`, `brood_star`: the list is bounded, and with every member it contains the adjoint, in the same generation;
* `cov_cut_brood_congr`: the form of the members up to the generation `t + 1` depends only on the form of `Y` and on the
  form of its members up to the generation `t`;
* `lnorm_move_brood_le`: a move that hardly notices `w` and `x` moves it at most twice as much as `Y`;
* `lnorm_brood_sub_mixed_le`: if `w` hardly moves `Y`, then the maps `P` change hardly anything;
* `honest_brood`: two parents cost a factor `2`, and the patterns make room for it.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Crew

open Labels Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-! ### A check, and an answer for each member -/

/-- Every member keeps the part that answers the check `w` as `θ` says. -/
def halves (θ : κ → Bool) (w : UMat d) (Z : κ → Mat d) : κ → Mat d := fun k => half (θ k) w (Z k)

theorem msq_half_le (θ : Bool) (w : UMat d) (m : Mat d) : msq (half θ w m) ≤ msq m := by
  have h := msq_half w m
  cases θ
  · linarith [msq_nonneg (half true w m)]
  · linarith [msq_nonneg (half false w m)]

theorem lnorm_halves_le (θ : κ → Bool) (w : UMat d) (Z : κ → Mat d) : lnorm (halves θ w Z) ≤ lnorm Z :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ => msq_half_le _ _ _)

theorem halves_sub (θ : κ → Bool) (w : UMat d) (Z Z' : κ → Mat d) :
    halves θ w Z - halves θ w Z' = halves θ w (Z - Z') := funext fun k => (map_sub (half (θ k) w) (Z k) (Z' k)).symm

/-- A list with other signs. -/
def signed (θ : κ → Bool) (Z : κ → Mat d) : κ → Mat d := fun k => sign (θ k) • Z k

theorem halves_eq (θ : κ → Bool) (w : UMat d) (Z : κ → Mat d) :
    halves θ w Z = (1 / 2 : ℝ) • (Z + signed θ (lconj w Z)) := rfl

theorem lnorm_signed (θ : κ → Bool) (Z : κ → Mat d) : lnorm (signed θ Z) = lnorm Z := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
  show msq (sign (θ k) • Z k) = msq (Z k)
  rw [msq_real_smul, sign_sq, one_mul]

theorem gramR_signed (θ : κ → Bool) (Z : κ → Mat d) : gramR (signed θ Z) = gramR Z := by
  refine Finset.sum_congr rfl fun k _ => ?_
  show (sign (θ k) • Z k)ᴴ * (sign (θ k) • Z k) = (Z k)ᴴ * Z k
  rw [conjTranspose_smul, star_trivial, smul_mul_smul_comm, ← sq, sign_sq, one_smul]

theorem gramL_signed (θ : κ → Bool) (Z : κ → Mat d) : gramL (signed θ Z) = gramL Z := by
  refine Finset.sum_congr rfl fun k _ => ?_
  show (sign (θ k) • Z k) * (sign (θ k) • Z k)ᴴ = Z k * (Z k)ᴴ
  rw [conjTranspose_smul, star_trivial, smul_mul_smul_comm, ← sq, sign_sq, one_smul]

theorem bdd_halves (θ : κ → Bool) (w : UMat d) {Z : κ → Mat d} (hZ : Bdd Z) : Bdd (halves θ w Z) := by
  have h1 : Bdd (signed θ (lconj w Z)) := by
    have h := hZ.lconj w
    refine ⟨?_, ?_⟩
    · rw [gramR_signed]
      exact h.1
    · rw [gramL_signed]
      exact h.2
  have h2 := Bdd.convex_sum (Finset.univ : Finset Bool) (fun _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
    (by rw [Fintype.sum_bool]; norm_num) (X := fun b => if b then Z else signed θ (lconj w Z)) (fun b => by
      cases b
      · rw [if_neg Bool.false_ne_true]
        exact h1
      · rw [if_pos rfl]
        exact hZ)
  have h3 : (1 / 2 : ℝ) • (Z + signed θ (lconj w Z))
      = ∑ b : Bool, (1 / 2 : ℝ) • (if b then Z else signed θ (lconj w Z)) := by
    rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, ← smul_add]
  rw [halves_eq, h3]
  exact h2

/-- If the members answer the check as `θ` says, up to `ρ`, then the list changes by at most `ρ / 2`. -/
theorem lnorm_halves_sub_le {θ : κ → Bool} {w : UMat d} {Z : κ → Mat d} {ρ : ℝ}
    (h : lnorm (signed θ (lconj w Z) - Z) ≤ ρ) : lnorm (halves θ w Z - Z) ≤ ρ / 2 := by
  have e : halves θ w Z - Z = (1 / 2 : ℝ) • (signed θ (lconj w Z) - Z) := by
    rw [halves_eq]
    module
  rw [e, lnorm_rsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- A move `v` that nearly commutes with the check nearly commutes with `halves`. -/
theorem lnorm_halves_comm_le (θ : κ → Bool) (v w : UMat d) {Z : κ → Mat d} (hZ : Bdd Z) :
    lnorm (lconj v (halves θ w Z) - halves θ w (lconj v Z))
      ≤ mnorm (((v * w * v⁻¹ : UMat d) : Mat d) - (w : Mat d)) := by
  have e1 : lconj v (lconj w Z) = lconj (v * w * v⁻¹) (lconj v Z) := by
    rw [← lconj_mul, ← lconj_mul, inv_mul_cancel_right]
  have e2 : lconj v (signed θ (lconj w Z)) = signed θ (lconj v (lconj w Z)) := by
    funext k
    show (v : Mat d) * (sign (θ k) • lconj w Z k) * (v : Mat d)ᴴ = sign (θ k) • ((v : Mat d) * lconj w Z k * (v : Mat d)ᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have e3 : ∀ A B : κ → Mat d, signed θ A - signed θ B = signed θ (A - B) := fun A B =>
    funext fun k => (smul_sub (sign (θ k)) (A k) (B k)).symm
  have e : lconj v (halves θ w Z) - halves θ w (lconj v Z)
      = (1 / 2 : ℝ) • signed θ (lconj (v * w * v⁻¹) (lconj v Z) - lconj w (lconj v Z)) := by
    rw [halves_eq θ w Z, halves_eq θ w (lconj v Z), lconj_rsmul, lconj_add, e2, e1, ← e3]
    module
  have h := lnorm_lconj_sub_le (v * w * v⁻¹) w (hZ.lconj v)
  rw [e, lnorm_rsmul, lnorm_signed, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-! ### All products of two members and a pattern -/

theorem lnorm_comp_equiv (f : κ ≃ κ') (A : κ' → Mat d) : lnorm (fun k => A (f k)) = lnorm A :=
  congrArg Real.sqrt (Equiv.sum_comp f fun q => msq (A q))

/-- The products `v₁ v₂ a` (for `b = false`) and `a v₂ v₁` (for `b = true`). -/
def plain (a : Fin 4 → Mat d) (b : Bool) (Y : κ → Mat d) : Fin 4 × (κ × κ) → Mat d := fun q =>
  cond b (a q.1 * (Y q.2.1 * Y q.2.2)) (Y q.2.1 * Y q.2.2 * a q.1)

theorem plain_true (a : Fin 4 → Mat d) (Y : κ → Mat d) : plain a true Y = lmul a (lmul Y Y) := rfl

theorem plain_false (a : Fin 4 → Mat d) (Y : κ → Mat d) :
    plain a false Y = fun q => lmul (lmul Y Y) a (Equiv.prodComm (Fin 4) (κ × κ) q) := rfl

theorem cov_plain_false (a : Fin 4 → Mat d) (Y : κ → Mat d) : cov (plain a false Y) = cov (lmul (lmul Y Y) a) := by
  rw [plain_false]
  exact cov_comp_equiv (Equiv.prodComm (Fin 4) (κ × κ)) (lmul (lmul Y Y) a)

theorem bdd_plain {a : Fin 4 → Mat d} (ha : Bdd a) (b : Bool) {Y : κ → Mat d} (hY : Bdd Y) : Bdd (plain a b Y) := by
  cases b
  · exact bdd_of_cov (cov_plain_false a Y) ((hY.lmul hY).lmul ha)
  · rw [plain_true]
    exact ha.lmul (hY.lmul hY)

theorem full_plain {a : Fin 4 → Mat d} (ha : Full a) (b : Bool) {Y : κ → Mat d} (hY : Full Y) : Full (plain a b Y) := by
  cases b
  · exact full_of_cov (cov_plain_false a Y) ((hY.lmul hY).lmul ha)
  · rw [plain_true]
    exact ha.lmul (hY.lmul hY)

theorem lnorm_plain_sub_le {a a' : Fin 4 → Mat d} (ha : Bdd a) (ha' : Bdd a') (b : Bool) {Y Y' : κ → Mat d} (hY : Bdd Y)
    (hY' : Bdd Y') : lnorm (plain a b Y - plain a' b Y') ≤ lnorm (a - a') + 2 * lnorm (Y - Y') := by
  have h1 := lnorm_lmul_sub_le (X := Y) (Y' := Y') hY' hY
  cases b
  · have h2 := lnorm_lmul_sub_le (X := lmul Y Y) (Y' := a') (hY'.lmul hY') ha
    have e : lnorm (plain a false Y - plain a' false Y') = lnorm (lmul (lmul Y Y) a - lmul (lmul Y' Y') a') :=
      lnorm_comp_equiv (Equiv.prodComm (Fin 4) (κ × κ)) (lmul (lmul Y Y) a - lmul (lmul Y' Y') a')
    rw [e]
    linarith
  · have h2 := lnorm_lmul_sub_le (X := a) (Y' := lmul Y' Y') ha' (hY.lmul hY)
    rw [plain_true, plain_true]
    linarith

theorem lconj_plain (v : UMat d) (a : Fin 4 → Mat d) (b : Bool) (Y : κ → Mat d) :
    lconj v (plain a b Y) = plain (lconj v a) b (lconj v Y) := by
  cases b
  · have h : lconj v (lmul (lmul Y Y) a) = lmul (lmul (lconj v Y) (lconj v Y)) (lconj v a) := by
      rw [lconj_lmul, lconj_lmul]
    funext q
    exact congrFun h (q.2, q.1)
  · rw [plain_true, plain_true, lconj_lmul, lconj_lmul]

/-! ### The list of the children -/

/-- The children from one half of the products. -/
def litter (w : UMat d) (a : Fin 4 → Mat d) (b : Bool) (Y : κ → Mat d) : Fin 4 × (κ × κ) → Mat d :=
  halves (fun q => sgn q.1) w (plain a b Y)

/-- All `P (v₁ v₂ a) / √2` and `P (a v₂ v₁) / √2`. -/
def brood (w : UMat d) (a : Fin 4 → Mat d) (Y : κ → Mat d) : Bool × (Fin 4 × (κ × κ)) → Mat d :=
  lavg fun b => litter w a b Y

/-- The same without the maps `P`. -/
def mixed (a : Fin 4 → Mat d) (Y : κ → Mat d) : Bool × (Fin 4 × (κ × κ)) → Mat d := lavg fun b => plain a b Y

variable {w x : UMat d} {a : Fin 4 → Mat d}

theorem bdd_brood (h : Patterns w x a) {Y : κ → Mat d} (hY : Bdd Y) : Bdd (brood w a Y) :=
  Bdd.lavg fun b => bdd_halves _ _ (bdd_plain h.full.bdd b hY)

theorem full_mixed (h : Patterns w x a) {Y : κ → Mat d} (hY : Full Y) : Full (mixed a Y) :=
  Full.lavg fun b => full_plain h.full b hY

/-! ### Moves -/

/-- How much a move changes a matrix, as a commutator. -/
theorem mnorm_move_eq (v : UMat d) (m : Mat d) :
    mnorm ((v : Mat d) * m * (v : Mat d)ᴴ - m) = lnorm (comm m fun _ : Unit => (v : Mat d)) := by
  have e : ((v : Mat d) * m * (v : Mat d)ᴴ - m) * (v : Mat d) = (v : Mat d) * m - m * (v : Mat d) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc ((v : Mat d) * m), coe_conjTranspose_mul, Matrix.mul_one]
  rw [← mnorm_mul_unitary _ v, e]
  exact (lnorm_unit _).symm

/-- A move that hardly notices `w` and `x` hardly notices the patterns. -/
theorem lnorm_move_pat_le (h : Patterns w x a) {v : UMat d} {ε : ℝ}
    (h1 : mnorm (((v * w * v⁻¹ : UMat d) : Mat d) - (w : Mat d)) ≤ ε)
    (h2 : mnorm (((v * x * v⁻¹ : UMat d) : Mat d) - (x : Mat d)) ≤ ε) : lnorm (lconj v a - a) ≤ 10 * ε := by
  have hε : 0 ≤ ε := (mnorm_nonneg _).trans h1
  have h3 : lnorm (comm (w : Mat d) fun _ : Unit => (v : Mat d)) ≤ ε := by
    rw [← mnorm_move_eq]
    exact h1
  have h4 : lnorm (comm (x : Mat d) fun _ : Unit => (v : Mat d)) ≤ ε := by
    rw [← mnorm_move_eq]
    exact h2
  have h5 : ∀ k, msq ((lconj v a - a) k) ≤ 25 * ε ^ 2 := fun k => by
    have h6 := h.comm_le h3 h4 k
    rw [← mnorm_move_eq] at h6
    have h7 := pow_le_pow_left₀ (mnorm_nonneg _) h6 2
    rw [mnorm_sq] at h7
    exact h7.trans_eq (by ring)
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  calc lsq (lconj v a - a) ≤ ∑ _k : Fin 4, 25 * ε ^ 2 := Finset.sum_le_sum fun k _ => h5 k
    _ = (10 * ε) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **A move that hardly notices `w` and `x`** moves the children at most twice as much as the parents. -/
theorem lnorm_move_brood_le (h : Patterns w x a) {Y : κ → Mat d} (hY : Bdd Y) {v : UMat d} {r ε : ℝ}
    (hr : lnorm (lconj v Y - Y) ≤ r) (h1 : mnorm (((v * w * v⁻¹ : UMat d) : Mat d) - (w : Mat d)) ≤ ε)
    (h2 : mnorm (((v * x * v⁻¹ : UMat d) : Mat d) - (x : Mat d)) ≤ ε) :
    lnorm (lconj v (brood w a Y) - brood w a Y) ≤ 2 * r + 11 * ε := by
  have hε : 0 ≤ ε := (mnorm_nonneg _).trans h1
  have hr0 : 0 ≤ r := (lnorm_nonneg _).trans hr
  rw [brood, lconj_lavg]
  refine lnorm_lavg_sub_le (by linarith) fun b => ?_
  have hZ := bdd_plain h.full.bdd b hY
  have h3 := (lnorm_halves_comm_le (fun q : Fin 4 × (κ × κ) => sgn q.1) v w hZ).trans h1
  have h4 := lnorm_halves_le (fun q : Fin 4 × (κ × κ) => sgn q.1) w (lconj v (plain a b Y) - plain a b Y)
  rw [← halves_sub] at h4
  have h5 := lnorm_plain_sub_le (h.full.bdd.lconj v) h.full.bdd b (hY.lconj v) hY
  rw [← lconj_plain] at h5
  have h6 := lnorm_move_pat_le h h1 h2
  have h7 := lnorm_sub_le (lconj v (litter w a b Y)) (halves (fun q => sgn q.1) w (lconj v (plain a b Y))) (litter w a b Y)
  have h8 : lnorm (lconj v (litter w a b Y) - halves (fun q => sgn q.1) w (lconj v (plain a b Y))) ≤ ε := h3
  have h9 : lnorm (halves (fun q => sgn q.1) w (lconj v (plain a b Y)) - litter w a b Y)
      ≤ lnorm (lconj v (plain a b Y) - plain a b Y) := h4
  linarith

/-- `w` treats the products as it treats the patterns. -/
theorem signed_plain (h : Patterns w x a) (b : Bool) (Y : κ → Mat d) :
    signed (fun q => sgn q.1) (lconj w (plain a b Y)) = plain a b (lconj w Y) := by
  rw [lconj_plain]
  funext q
  cases b
  · show sign (sgn q.1) • (lconj w Y q.2.1 * lconj w Y q.2.2 * ((w : Mat d) * a q.1 * (w : Mat d)ᴴ))
      = lconj w Y q.2.1 * lconj w Y q.2.2 * a q.1
    rw [← Matrix.mul_smul, h.part]
  · show sign (sgn q.1) • ((w : Mat d) * a q.1 * (w : Mat d)ᴴ * (lconj w Y q.2.1 * lconj w Y q.2.2))
      = a q.1 * (lconj w Y q.2.1 * lconj w Y q.2.2)
    rw [← Matrix.smul_mul, h.part]

/-- **If `w` hardly moves the parents,** then the maps `P` change hardly anything. -/
theorem lnorm_brood_sub_mixed_le (h : Patterns w x a) {Y Y' : κ → Mat d} (hY : Bdd Y) (hY' : Bdd Y') {ρ τ : ℝ}
    (h1 : lnorm (lconj w Y - Y) ≤ ρ) (h2 : lnorm (Y - Y') ≤ τ) : lnorm (brood w a Y - mixed a Y') ≤ ρ + 2 * τ := by
  have hρ : 0 ≤ ρ := (lnorm_nonneg _).trans h1
  have hτ : 0 ≤ τ := (lnorm_nonneg _).trans h2
  refine lnorm_lavg_sub_le (by linarith) fun b => ?_
  have h0 : lnorm (a - a) = 0 := by rw [sub_self, lnorm_zero]
  have h3 := lnorm_plain_sub_le h.full.bdd h.full.bdd b (hY.lconj w) hY
  rw [h0, ← signed_plain h] at h3
  have h4 := lnorm_halves_sub_le h3
  have h5 := lnorm_plain_sub_le h.full.bdd h.full.bdd b hY hY'
  rw [h0] at h5
  have h6 := lnorm_sub_le (litter w a b Y) (plain a b Y) (plain a b Y')
  have h7 : lnorm (litter w a b Y - plain a b Y) ≤ (0 + 2 * lnorm (lconj w Y - Y)) / 2 := h4
  linarith

/-! ### Adjoints and generations -/

/-- The patterns with two parents. -/
def two : Fin 4 → Bool := ![true, true, false, false]

/-- Is the first factor a parent? -/
def nd1 (b : Bool) (k : Fin 4) : Bool := two k || !b

/-- Is the second factor a parent? -/
def nd2 (b : Bool) (k : Fin 4) : Bool := two k || b

theorem nd1_not (b : Bool) (k : Fin 4) : nd1 (!b) k = nd2 b k := by cases b <;> rfl

theorem nd2_not (b : Bool) (k : Fin 4) : nd2 (!b) k = nd1 b k := by cases b <;> rfl

/-- The number of parents. -/
theorem par_eq (b : Bool) : ∀ k : Fin 4, cond (nd1 b k) (1 : ℝ) 0 + cond (nd2 b k) (1 : ℝ) 0 = par k := by
  cases b
  · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · show (1 : ℝ) + 1 = 2
      norm_num
    · show (1 : ℝ) + 1 = 2
      norm_num
    · show (1 : ℝ) + 0 = 1
      norm_num
    · show (1 : ℝ) + 0 = 1
      norm_num
  · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · show (1 : ℝ) + 1 = 2
      norm_num
    · show (1 : ℝ) + 1 = 2
      norm_num
    · show (0 : ℝ) + 1 = 1
      norm_num
    · show (0 : ℝ) + 1 = 1
      norm_num

/-- The generation of the latest parent. -/
def older (l : κ → ℕ) (q : Bool × (Fin 4 × (κ × κ))) : ℕ :=
  max (cond (nd1 q.1 q.2.1) (l q.2.2.1) 0) (cond (nd2 q.1 q.2.1) (l q.2.2.2) 0)

/-- A child comes one generation after the latest of its parents. -/
def blab (l : κ → ℕ) (q : Bool × (Fin 4 × (κ × κ))) : ℕ := older l q + 1

/-- The place of the adjoint. -/
def turn (e : κ ≃ κ) : Bool × (Fin 4 × (κ × κ)) ≃ Bool × (Fin 4 × (κ × κ)) where
  toFun q := (!q.1, (q.2.1, (e q.2.2.2, e q.2.2.1)))
  invFun q := (!q.1, (q.2.1, (e.symm q.2.2.2, e.symm q.2.2.1)))
  left_inv q := by simp
  right_inv q := by simp

theorem brood_star (h : Patterns w x a) {Y : κ → Mat d} {e : κ ≃ κ} (hs : ∀ i, Y (e i) = (Y i)ᴴ)
    (q : Bool × (Fin 4 × (κ × κ))) : brood w a Y (turn e q) = (brood w a Y q)ᴴ := by
  obtain ⟨b, k, i, j⟩ := q
  cases b
  · show (√(Fintype.card Bool : ℝ))⁻¹ • half (sgn k) w (a k * (Y (e j) * Y (e i)))
      = ((√(Fintype.card Bool : ℝ))⁻¹ • half (sgn k) w (Y i * Y j * a k))ᴴ
    rw [conjTranspose_smul, star_trivial, half_star, conjTranspose_mul, conjTranspose_mul, h.herm, hs, hs]
  · show (√(Fintype.card Bool : ℝ))⁻¹ • half (sgn k) w (Y (e j) * Y (e i) * a k)
      = ((√(Fintype.card Bool : ℝ))⁻¹ • half (sgn k) w (a k * (Y i * Y j)))ᴴ
    rw [conjTranspose_smul, star_trivial, half_star, conjTranspose_mul, conjTranspose_mul, h.herm, hs, hs]

theorem blab_turn {l : κ → ℕ} {e : κ ≃ κ} (hl : ∀ i, l (e i) = l i) (q : Bool × (Fin 4 × (κ × κ))) :
    blab l (turn e q) = blab l q := by
  obtain ⟨b, k, i, j⟩ := q
  show max (cond (nd1 (!b) k) (l (e j)) 0) (cond (nd2 (!b) k) (l (e i)) 0) + 1
    = max (cond (nd1 b k) (l i) 0) (cond (nd2 b k) (l j) 0) + 1
  rw [nd1_not, nd2_not, hl, hl, max_comm]

/-! ### The form of the children, up to some generation -/

theorem cut_congr {P Q : κ → Prop} (h : ∀ k, P k ↔ Q k) (Z : κ → Mat d) : cut P Z = cut Q Z := by
  funext k
  by_cases hP : P k
  · rw [cut_pos hP, cut_pos ((h k).1 hP)]
  · rw [cut_neg hP, cut_neg fun hQ => hP ((h k).2 hQ)]

theorem cut_all {P : κ → Prop} (h : ∀ k, P k) (Z : κ → Mat d) : cut P Z = Z := funext fun k => cut_pos (h k)

/-- What is done to the product of the two factors. -/
def slot (w : UMat d) (a : Fin 4 → Mat d) (b : Bool) (k : Fin 4) : Mat d →ₗ[ℂ] Mat d :=
  (half (sgn k) w).comp (cond b (LinearMap.mulLeft ℂ (a k)) (LinearMap.mulRight ℂ (a k)))

theorem litter_apply (w : UMat d) (a : Fin 4 → Mat d) (b : Bool) (Y : κ → Mat d) (q : Fin 4 × (κ × κ)) :
    litter w a b Y q = slot w a b q.1 (Y q.2.1 * Y q.2.2) := by
  cases b <;> rfl

/-- The members up to the generation `t`, if `c` is true; all members otherwise. -/
def early (c : Bool) (l : κ → ℕ) (t : ℕ) (i : κ) : Prop := c = true → l i ≤ t

theorem cond_le_iff (c : Bool) (m t : ℕ) : cond c m 0 ≤ t ↔ (c = true → m ≤ t) := by
  cases c
  · exact ⟨fun _ h => absurd h Bool.false_ne_true, fun _ => Nat.zero_le t⟩
  · exact ⟨fun h _ => h, fun h => h rfl⟩

theorem blab_le_iff (l : κ → ℕ) (t : ℕ) (b : Bool) (k : Fin 4) (i j : κ) :
    blab l (b, (k, (i, j))) ≤ t + 1 ↔ early (nd1 b k) l t i ∧ early (nd2 b k) l t j := by
  show max (cond (nd1 b k) (l i) 0) (cond (nd2 b k) (l j) 0) + 1 ≤ t + 1 ↔ _
  rw [Nat.add_le_add_iff_right, max_le_iff, cond_le_iff, cond_le_iff]
  exact Iff.rfl

theorem cov_cut_brood (w : UMat d) (a : Fin 4 → Mat d) (l : κ → ℕ) (Y : κ → Mat d) (t : ℕ) :
    cov (cut (fun q => blab l q ≤ t + 1) (brood w a Y)) = ((√(Fintype.card Bool : ℝ))⁻¹ ^ 2) • ∑ b : Bool, ∑ k : Fin 4,
      cov fun p => slot w a b k (lmul (cut (early (nd1 b k) l t) Y) (cut (early (nd2 b k) l t) Y) p) := by
  have e : cut (fun q => blab l q ≤ t + 1) (brood w a Y) = (√(Fintype.card Bool : ℝ))⁻¹ • lcat fun b => lcat fun k p =>
      slot w a b k (lmul (cut (early (nd1 b k) l t) Y) (cut (early (nd2 b k) l t) Y) p) := by
    funext q
    obtain ⟨b, k, i, j⟩ := q
    show cut (fun q => blab l q ≤ t + 1) (brood w a Y) (b, (k, (i, j))) = (√(Fintype.card Bool : ℝ))⁻¹
      • slot w a b k (cut (early (nd1 b k) l t) Y i * cut (early (nd2 b k) l t) Y j)
    by_cases h : early (nd1 b k) l t i ∧ early (nd2 b k) l t j
    · rw [cut_pos (P := fun q => blab l q ≤ t + 1) ((blab_le_iff l t b k i j).2 h), cut_pos h.1, cut_pos h.2]
      show (√(Fintype.card Bool : ℝ))⁻¹ • litter w a b Y (k, (i, j)) = _
      rw [litter_apply]
    · have h0 : cut (early (nd1 b k) l t) Y i * cut (early (nd2 b k) l t) Y j = 0 := by
        rcases not_and_or.1 h with h1 | h1
        · rw [cut_neg h1, Matrix.zero_mul]
        · rw [cut_neg h1, Matrix.mul_zero]
      rw [cut_neg (P := fun q => blab l q ≤ t + 1) fun h1 => h ((blab_le_iff l t b k i j).1 h1), h0, map_zero, smul_zero]
  rw [e, cov_rsmul, cov_lcat]
  refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [cov_lcat]

/-- **The form of the children up to the generation `t + 1`** depends only on the form of the parents, and on the form of
the parents up to the generation `t`. -/
theorem cov_cut_brood_congr {Y : κ → Mat d} {Y' : κ' → Mat d} {l : κ → ℕ} {l' : κ' → ℕ} {t : ℕ} (h : cov Y = cov Y')
    (ht : cov (cut (fun i => l i ≤ t) Y) = cov (cut (fun i => l' i ≤ t) Y')) :
    cov (cut (fun q => blab l q ≤ t + 1) (brood w a Y)) = cov (cut (fun q => blab l' q ≤ t + 1) (brood w a Y')) := by
  have h1 : ∀ c, cov (cut (early c l t) Y) = cov (cut (early c l' t) Y') := fun c => by
    cases c
    · rw [cut_all (P := early false l t) (fun _ h0 => absurd h0 Bool.false_ne_true),
        cut_all (P := early false l' t) (fun _ h0 => absurd h0 Bool.false_ne_true), h]
    · rw [cut_congr (P := early true l t) (Q := fun i => l i ≤ t) (fun _ => ⟨fun h0 => h0 rfl, fun h0 _ => h0⟩),
        cut_congr (P := early true l' t) (Q := fun i => l' i ≤ t) (fun _ => ⟨fun h0 => h0 rfl, fun h0 _ => h0⟩), ht]
  rw [cov_cut_brood, cov_cut_brood]
  exact congrArg _ (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ =>
    cov_map_congr (slot w a b k) (cov_lmul_congr (h1 _) (h1 _)))

theorem blab_zero_le (q : Bool × (Fin 4 × (κ × κ))) : blab (fun _ : κ => 0) q ≤ 0 + 1 := by
  obtain ⟨b, k, i, j⟩ := q
  exact (blab_le_iff (fun _ : κ => 0) 0 b k i j).2 ⟨fun _ => le_rfl, fun _ => le_rfl⟩

theorem cov_brood_congr {Y : κ → Mat d} {Y' : κ' → Mat d} (h : cov Y = cov Y') :
    cov (brood w a Y) = cov (brood w a Y') := by
  have h1 := cov_cut_brood_congr (w := w) (a := a) (l := fun _ : κ => 0) (l' := fun _ : κ' => 0) (t := 0) h
    ((congrArg cov (cut_all (P := fun _ : κ => 0 ≤ 0) (fun _ => le_rfl) Y)).trans
      (h.trans (congrArg cov (cut_all (P := fun _ : κ' => 0 ≤ 0) (fun _ => le_rfl) Y')).symm))
  rwa [cut_all blab_zero_le, cut_all blab_zero_le] at h1

/-! ### The room for two -/

/-- In a product of two members, the weights of the parents are honest, for the price of the number of parents. -/
theorem pair_le {Y : κ → Mat d} (hY : Bdd Y) {v : κ → ℝ} (hv : Honest Y v) (c c' : Bool) (z : Mat d) :
    ∑ p : κ × κ, (cond c (v p.1) 0 + cond c' (v p.2) 0) * hit (Y p.1 * Y p.2) z
      ≤ (cond c (1 : ℝ) 0 + cond c' (1 : ℝ) 0) * msq z := by
  have h1 : ∑ p : κ × κ, cond c (v p.1) 0 * hit (Y p.1 * Y p.2) z ≤ cond c (1 : ℝ) 0 * msq z := by
    cases c
    · refine le_of_eq ?_
      show ∑ p : κ × κ, 0 * hit (Y p.1 * Y p.2) z = 0 * msq z
      rw [zero_mul]
      exact Finset.sum_eq_zero fun p _ => zero_mul _
    · refine le_of_le_of_eq (honest_lmul_left hv hY z) ?_
      exact (one_mul _).symm
  have h2 : ∑ p : κ × κ, cond c' (v p.2) 0 * hit (Y p.1 * Y p.2) z ≤ cond c' (1 : ℝ) 0 * msq z := by
    cases c'
    · refine le_of_eq ?_
      show ∑ p : κ × κ, 0 * hit (Y p.1 * Y p.2) z = 0 * msq z
      rw [zero_mul]
      exact Finset.sum_eq_zero fun p _ => zero_mul _
    · refine le_of_le_of_eq (honest_lmul_right hv hY z) ?_
      exact (one_mul _).symm
  simp only [add_mul]
  rw [Finset.sum_add_distrib]
  exact add_le_add h1 h2

/-- The weight that a child inherits: the sum of the weights of its parents. -/
def heir (v : κ → ℝ) (q : Bool × (Fin 4 × (κ × κ))) : ℝ :=
  cond (nd1 q.1 q.2.1) (v q.2.2.1) 0 + cond (nd2 q.1 q.2.1) (v q.2.2.2) 0

/-- **Two parents cost a factor `2`, and the patterns make room for it.** -/
theorem honest_brood (h : Patterns w x a) {Y : κ → Mat d} (hY : Bdd Y) {v : κ → ℝ} (hv : Honest Y v) :
    Honest (brood w a Y) (heir v) := fun r => by
  have e0 : ((√(Fintype.card Bool : ℝ))⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_sqrt_card_sq, Fintype.card_bool]
    norm_num
  -- one half of the products at a time
  have key : ∀ (b : Bool) (z : Fin 4 → Mat d), (∀ k i j, hit (plain a b Y (k, (i, j))) (half (sgn k) w r)
      = hit (Y i * Y j) (z k)) → ∑ k, par k * msq (z k) ≤ msq r →
      ∑ q : Fin 4 × (κ × κ), heir v (b, q) * hit (brood w a Y (b, q)) r ≤ 1 / 2 * msq r := fun b z hz hr => by
    have e1 : ∀ q : Fin 4 × (κ × κ), heir v (b, q) * hit (brood w a Y (b, q)) r = 1 / 2 * (heir v (b, q)
        * hit (Y q.2.1 * Y q.2.2) (z q.1)) := fun q => by
      have e2 : hit (brood w a Y (b, q)) r = 1 / 2 * hit (Y q.2.1 * Y q.2.2) (z q.1) := by
        show hit ((√(Fintype.card Bool : ℝ))⁻¹ • half (sgn q.1) w (plain a b Y q)) r = _
        rw [hit_rsmul, e0, hit_half _ h.chk, ← hz]
      rw [e2]
      ring
    rw [Finset.sum_congr rfl fun q _ => e1 q, ← Finset.mul_sum, Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun k _ => ?_) hr) (by norm_num)
    have h2 := pair_le hY hv (nd1 b k) (nd2 b k) (z k)
    rw [par_eq] at h2
    exact h2
  have k1 := key false (fun k => half (sgn k) w r * a k) (fun k i j => by
    show hit (Y i * Y j * a k) (half (sgn k) w r) = _
    rw [hit_mul_right, h.herm]) (h.room r)
  have k2 := key true (fun k => a k * half (sgn k) w r) (fun k i j => by
    show hit (a k * (Y i * Y j)) (half (sgn k) w r) = _
    rw [hit_mul_left, h.herm]) (h.room_left r)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  linarith

end

end GroupApproximation.TwoTapes.Crew
