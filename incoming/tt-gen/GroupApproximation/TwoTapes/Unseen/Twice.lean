import GroupApproximation.TwoTapes.Hotel.CopiesModels
import GroupApproximation.TwoTapes.Labels.Sift

/-!
# Twice as many

This is the step of the section "The worst case: twice as many" of the paper, in one model.  A list `Z` with
`∑ W |⟨u, r⟩|² ≤ |r|²` for all matrices `r`, where `u` runs through `Z`, uses no direction more than `1 / W` times.  With
`W = 1` the list is *fair* in the sense of the paper.  Here all lists have length `1`, and `W` grows.

Let `w` be a check, `x` a switch that it notices, and `Y` a list.  The *twins* of `u` in `Y` are `P_a (a u)` for `a = 1` ("lamp
off") and `a = x` ("lamp on"), where `P_a r` is the half of `r + χ_a w r w`, with `χ_1 = 1` and `χ_x = -1`.

* `honest_twins`: the list of all twins has the same `W` as `Y`;
* `lsq_twins_ge`: its square is at least `9 / 5` if that of `Y` is nearly `1`;
* `esq_twins_le`: a move that commutes with `x` and `w` disturbs it at most twice as much as `Y`, in squares;
* `weight_le`: in `d × d` matrices `W ≤ d²`;
* `no_twice`: so lists that every room can double do not exist.  Step by step `W` becomes `9 / 5` times as large.  (The paper
  takes a list that is nearly as large as possible instead.)
-/

open Matrix
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

open Hotel Labels

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι S : Type} [Fintype ι] [Fintype S]

/-! ### Factors -/

theorem lnorm_unitary_mul (u : UMat d) (Z : ι → Mat d) : lnorm (fun i => (u : Mat d) * Z i) = lnorm Z := by
  simp only [lnorm, lsq, msq_unitary_mul]

theorem lnorm_mul_star (u : UMat d) (Z : ι → Mat d) : lnorm (fun i => Z i * (u : Mat d)ᴴ) = lnorm Z := by
  have h : ∀ i, msq (Z i * (u : Mat d)ᴴ) = msq (Z i) := fun i => by rw [← coe_inv_eq, msq_mul_unitary]
  simp only [lnorm, lsq, h]

/-- If `g a` is nearly `c a g`, where `c` is `1` or `-1`, then `g` changes the list `a Y` nearly as much as `Y`, up to the
sign `c`. -/
theorem lnorm_factor_le (g a : UMat d) {c : ℝ} (hc : c ^ 2 = 1) (Y : ι → Mat d) :
    lnorm (c • lconj g (fun i => (a : Mat d) * Y i) - fun i => (a : Mat d) * Y i)
      ≤ ‖(g : Mat d) * (a : Mat d) - c • ((a : Mat d) * (g : Mat d))‖ * lnorm Y + lnorm (lconj g Y - Y) := by
  obtain ⟨E, hE⟩ : ∃ E : Mat d, E = (g : Mat d) * (a : Mat d) - c • ((a : Mat d) * (g : Mat d)) := ⟨_, rfl⟩
  have hc1 : |c| = 1 := by
    rcases sq_eq_one_iff.1 hc with h | h
    · rw [h, abs_one]
    · rw [h, abs_neg, abs_one]
  have e : (c • lconj g (fun i => (a : Mat d) * Y i) - fun i => (a : Mat d) * Y i)
      = (c • fun i => E * (Y i * (g : Mat d)ᴴ)) + fun i => (a : Mat d) * (lconj g Y - Y) i := by
    ext i : 1
    have h1 : c • (c • ((a : Mat d) * ((g : Mat d) * (Y i * (g : Mat d)ᴴ))))
        = (a : Mat d) * ((g : Mat d) * (Y i * (g : Mat d)ᴴ)) := by
      rw [smul_smul, ← sq, hc, one_smul]
    show c • ((g : Mat d) * ((a : Mat d) * Y i) * (g : Mat d)ᴴ) - (a : Mat d) * Y i
      = c • (E * (Y i * (g : Mat d)ᴴ)) + (a : Mat d) * ((g : Mat d) * Y i * (g : Mat d)ᴴ - Y i)
    rw [hE, Matrix.sub_mul, Matrix.smul_mul, smul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [h1]
    abel
  have h2 := lnorm_add_le (c • fun i => E * (Y i * (g : Mat d)ᴴ)) fun i => (a : Mat d) * (lconj g Y - Y) i
  rw [lnorm_rsmul, hc1, one_mul, lnorm_unitary_mul] at h2
  have h3 := lnorm_norm_mul_le E fun i => Y i * (g : Mat d)ᴴ
  rw [lnorm_mul_star] at h3
  rw [e, ← hE]
  linarith

/-- If `g` nearly commutes with the check `w`, then `g` changes the part `half θ w` of a list at most as much as the list. -/
theorem lnorm_half_move_le (θ : Bool) (g w : UMat d) (Z : ι → Mat d) :
    lnorm (lconj g (fun i => half θ w (Z i)) - fun i => half θ w (Z i))
      ≤ ‖(g : Mat d) * (w : Mat d) - (w : Mat d) * (g : Mat d)‖ * lnorm Z + lnorm (lconj g Z - Z) := by
  have e : (lconj g (fun i => half θ w (Z i)) - fun i => half θ w (lconj g Z i))
      = (1 / 2 : ℝ) • (sign θ • (lconj (g * w) Z - lconj (w * g) Z)) := by
    rw [half_list θ w Z, half_list θ w (lconj g Z), lconj_rsmul, lconj_add, lconj_rsmul, lconj_mul, lconj_mul]
    module
  have h1 := lnorm_lconj_sub_le_norm (g * w) (w * g) Z
  rw [show ((g * w : UMat d) : Mat d) = (g : Mat d) * (w : Mat d) from rfl,
    show ((w * g : UMat d) : Mat d) = (w : Mat d) * (g : Mat d) from rfl] at h1
  have h2 : lnorm (lconj g (fun i => half θ w (Z i)) - fun i => half θ w (lconj g Z i))
      ≤ ‖(g : Mat d) * (w : Mat d) - (w : Mat d) * (g : Mat d)‖ * lnorm Z := by
    rw [e, lnorm_rsmul, lnorm_rsmul, abs_sign, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have h3 := lnorm_half_le θ w (lconj g Z - Z)
  rw [← half_list_sub] at h3
  linarith [lnorm_sub_le (lconj g fun i => half θ w (Z i)) (fun i => half θ w (lconj g Z i)) fun i => half θ w (Z i)]

/-! ### Twins -/

/-- `1` for "lamp off", and the switch `x` for "lamp on". -/
def lamp (x : UMat d) (θ : Bool) : UMat d := if θ then x else 1

/-- The list of all twins `P_a (a u)`. -/
def twins (x w : UMat d) (Y : ι → Mat d) : Bool × ι → Mat d :=
  lcat fun θ i => half θ w ((lamp x θ : Mat d) * Y i)

/-- **The list of the twins uses no direction more than `Y` does.** -/
theorem honest_twins (x : UMat d) {w : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) {Y : ι → Mat d} {W : ℝ}
    (hY : Honest Y fun _ => W) : Honest (twins x w Y) fun _ => W := fun r => by
  have h : ∀ θ, ∑ i, W * hit (half θ w ((lamp x θ : Mat d) * Y i)) r ≤ msq (half θ w r) := fun θ => by
    have e : ∀ i, hit (half θ w ((lamp x θ : Mat d) * Y i)) r = hit (Y i) ((lamp x θ : Mat d)ᴴ * half θ w r) :=
      fun i => by rw [hit_half θ hw, hit_mul_left]
    simp only [e]
    refine (hY _).trans_eq ?_
    rw [← coe_inv_eq, msq_unitary_mul]
  calc ∑ p : Bool × ι, W * hit (twins x w Y p) r
      = ∑ θ, ∑ i, W * hit (half θ w ((lamp x θ : Mat d) * Y i)) r := Fintype.sum_prod_type _
    _ ≤ ∑ θ, msq (half θ w r) := Finset.sum_le_sum fun θ _ => h θ
    _ = msq r := by rw [Fintype.sum_bool, msq_half]

/-- **The list of the twins is large,** if `w` notices `x` and hardly changes `Y`. -/
theorem lsq_twins_ge {x w : UMat d} {κ : ℝ} (hκ : κ ≤ 1 / 300)
    (hwx : ‖(w : Mat d) * (x : Mat d) + (x : Mat d) * (w : Mat d)‖ ≤ κ) {Y : ι → Mat d} (hY : lnorm Y ≤ 1)
    (hY1 : 99 / 100 ≤ lnorm Y) (hwY : lnorm (lconj w Y - Y) ≤ 7 / 200) : 9 / 5 ≤ lsq (twins x w Y) := by
  have h : ∀ θ, 97 / 100 ≤ lnorm fun i => half θ w ((lamp x θ : Mat d) * Y i) := fun θ => by
    have h1 : ‖(w : Mat d) * (lamp x θ : Mat d) - sign θ • ((lamp x θ : Mat d) * (w : Mat d))‖ ≤ 1 / 300 := by
      cases θ
      · rw [lamp, if_neg Bool.false_ne_true, Labels.sign, if_neg Bool.false_ne_true, one_smul]
        show ‖(w : Mat d) * 1 - 1 * (w : Mat d)‖ ≤ 1 / 300
        rw [Matrix.mul_one, Matrix.one_mul, sub_self, norm_zero]
        norm_num
      · rw [lamp, if_pos rfl, Labels.sign, if_pos rfl, neg_one_smul, sub_neg_eq_add]
        exact hwx.trans hκ
    have h2 := lnorm_factor_le w (lamp x θ) (sign_sq θ) Y
    have h3 := mul_le_mul h1 hY (lnorm_nonneg Y) (by norm_num)
    have h4 := lnorm_half_sub_le (θ := θ) (w := w) (Z := fun i => (lamp x θ : Mat d) * Y i) (ρ := 1 / 25) (by linarith)
    have h5 := lnorm_le_add (fun i => (lamp x θ : Mat d) * Y i) fun i => half θ w ((lamp x θ : Mat d) * Y i)
    rw [lnorm_unitary_mul, lnorm_sub_rev] at h5
    linarith
  have h1 : ∀ θ, 9 / 10 ≤ lsq fun i => half θ w ((lamp x θ : Mat d) * Y i) := fun θ => by
    have h2 := pow_le_pow_left₀ (by norm_num) (h θ) 2
    rw [lnorm_sq] at h2
    exact le_trans (by norm_num) h2
  rw [twins, lsq_lcat, Fintype.sum_bool]
  linarith [h1 true, h1 false]

/-- **The list of the twins is quiet,** if the moves `g t` commute with `x` and `w` and hardly change `Y`. -/
theorem esq_twins_le {x w : UMat d} {κ : ℝ} (hκ : 0 ≤ κ) {g : S → UMat d}
    (hgx : ∀ t, ‖(g t : Mat d) * (x : Mat d) - (x : Mat d) * (g t : Mat d)‖ ≤ κ)
    (hgw : ∀ t, ‖(g t : Mat d) * (w : Mat d) - (w : Mat d) * (g t : Mat d)‖ ≤ κ) {Y : ι → Mat d} (hY : lnorm Y ≤ 1) :
    esq g (twins x w Y) ≤ 2 * esq g Y + 16 * Fintype.card S * κ := by
  have h : ∀ θ, esq g (fun i => half θ w ((lamp x θ : Mat d) * Y i)) ≤ esq g Y + 8 * Fintype.card S * κ := fun θ => by
    have h0 : ∀ t, ‖(g t : Mat d) * (lamp x θ : Mat d) - (1 : ℝ) • ((lamp x θ : Mat d) * (g t : Mat d))‖ ≤ κ := fun t => by
      rw [one_smul]
      cases θ
      · rw [lamp, if_neg Bool.false_ne_true]
        show ‖(g t : Mat d) * 1 - 1 * (g t : Mat d)‖ ≤ κ
        rwa [Matrix.mul_one, Matrix.one_mul, sub_self, norm_zero]
      · rw [lamp, if_pos rfl]
        exact hgx t
    obtain ⟨Z, hZ⟩ : ∃ Z : ι → Mat d, Z = fun i => (lamp x θ : Mat d) * Y i := ⟨_, rfl⟩
    have hZ1 : lnorm Z ≤ 1 := by rw [hZ, lnorm_unitary_mul]; exact hY
    have h1 : ∀ t, lsq (lconj (g t) (fun i => half θ w (Z i)) - fun i => half θ w (Z i))
        ≤ lsq (lconj (g t) Y - Y) + 8 * κ := fun t => by
      have h2 : lnorm (lconj (g t) Z - Z)
          ≤ ‖(g t : Mat d) * (lamp x θ : Mat d) - (1 : ℝ) • ((lamp x θ : Mat d) * (g t : Mat d))‖ * lnorm Y
            + lnorm (lconj (g t) Y - Y) := by
        have h := lnorm_factor_le (g t) (lamp x θ) (one_pow 2) Y
        rwa [one_smul ℝ (lconj (g t) _), ← hZ] at h
      have h3 := lnorm_half_move_le θ (g t) w Z
      have h4 := mul_le_mul (h0 t) hY (lnorm_nonneg Y) hκ
      have h5 := mul_le_mul (hgw t) hZ1 (lnorm_nonneg Z) hκ
      have h6 := (lnorm_disp_le (g t) fun i => half θ w (Z i)).trans
        (mul_le_mul_of_nonneg_left ((lnorm_half_le θ w Z).trans hZ1) zero_le_two)
      have h7 := sq_le_sq_add (B := 2) (δ := 2 * κ) (lnorm_nonneg _) (lnorm_nonneg (lconj (g t) Y - Y)) (by linarith)
        (by linarith) (h6.trans (by norm_num))
      rw [lnorm_sq, lnorm_sq] at h7
      linarith
    subst hZ
    calc esq g (fun i => half θ w ((lamp x θ : Mat d) * Y i)) ≤ ∑ t, (lsq (lconj (g t) Y - Y) + 8 * κ) :=
          Finset.sum_le_sum fun t _ => h1 t
      _ = esq g Y + 8 * Fintype.card S * κ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, esq]
          ring
  rw [twins, esq_lcat, Fintype.sum_bool]
  linarith [h true, h false]

/-! ### Back to the whole hotel -/

/-- If `s_t y` is nearly `y g_t`, then the `s_t` change the list `y Z` nearly as much as the `g_t` change `Z`. -/
theorem esq_carry_le {s g : S → UMat d} {y : UMat d} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ t, ‖(s t : Mat d) * (y : Mat d) - (y : Mat d) * (g t : Mat d)‖ ≤ κ) {Z : ι → Mat d} (hZ : lnorm Z ≤ 1) :
    esq s (lconj y Z) ≤ esq g Z + 8 * Fintype.card S * κ := by
  have h1 : ∀ t, lsq (lconj (s t) (lconj y Z) - lconj y Z) ≤ lsq (lconj (g t) Z - Z) + 8 * κ := fun t => by
    have h2 := lnorm_lconj_sub_le_norm (s t * y) (y * g t) Z
    rw [show ((s t * y : UMat d) : Mat d) = (s t : Mat d) * (y : Mat d) from rfl,
      show ((y * g t : UMat d) : Mat d) = (y : Mat d) * (g t : Mat d) from rfl, lconj_mul, lconj_mul] at h2
    have h3 := mul_le_mul (h t) hZ (lnorm_nonneg Z) hκ
    have h4 := lnorm_sub_le (lconj (s t) (lconj y Z)) (lconj y (lconj (g t) Z)) (lconj y Z)
    rw [← lconj_sub y (lconj (g t) Z) Z, lnorm_lconj] at h4
    have h5 := (lnorm_disp_le (s t) (lconj y Z)).trans
      (mul_le_mul_of_nonneg_left ((lnorm_lconj y Z).trans_le hZ) zero_le_two)
    have h6 := sq_le_sq_add (B := 2) (δ := 2 * κ) (lnorm_nonneg _) (lnorm_nonneg (lconj (g t) Z - Z)) (by linarith)
      (by linarith) (h5.trans (by norm_num))
    rw [lnorm_sq, lnorm_sq] at h6
    linarith
  calc esq s (lconj y Z) ≤ ∑ t, (lsq (lconj (g t) Z - Z) + 8 * κ) := Finset.sum_le_sum fun t _ => h1 t
    _ = esq g Z + 8 * Fintype.card S * κ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, esq]
        ring

/-! ### The dimension is finite -/

/-- In `d × d` matrices no list of length `1` has a weight `W` above `d²`. -/
theorem weight_le (hd : d ≠ 0) {Z : ι → Mat d} {W : ℝ} (hZ : lsq Z = 1) (h : Honest Z fun _ => W) : W ≤ (d : ℝ) ^ 2 := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  -- the matrices with one entry `1`
  have h1 : ∀ a b : Fin d, msq (Matrix.single a b (1 : ℂ)) = (d : ℝ)⁻¹ := fun a b => by
    have h2 : ∀ i, ∑ j, ‖Matrix.single a b (1 : ℂ) i j‖ ^ 2 = if a = i then (1 : ℝ) else 0 := fun i => by
      by_cases h : a = i
      · have h3 : ∀ j, ‖Matrix.single a b (1 : ℂ) i j‖ ^ 2 = if b = j then (1 : ℝ) else 0 := fun j => by
          rw [Matrix.single_apply]
          by_cases h' : b = j
          · rw [if_pos ⟨h, h'⟩, if_pos h', norm_one, one_pow]
          · rw [if_neg fun h'' => h' h''.2, if_neg h', norm_zero, zero_pow two_ne_zero]
        rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_ite_eq, if_pos (Finset.mem_univ b), if_pos h]
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Matrix.single_apply, if_neg fun h' => h h'.1, norm_zero, zero_pow two_ne_zero]
    rw [msq, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_ite_eq, if_pos (Finset.mem_univ a), one_div]
  have h2 : ∀ (u : Mat d) (a b : Fin d), hit u (Matrix.single a b (1 : ℂ)) = ‖u a b‖ ^ 2 / (d : ℝ) ^ 2 := fun u a b => by
    rw [hit, Matrix.trace_mul_single, op_smul_eq_mul, mul_one, conjTranspose_apply, norm_div, norm_star, div_pow,
      Complex.norm_natCast]
  have h3 : ∀ u : Mat d, ∑ a, ∑ b, hit u (Matrix.single a b (1 : ℂ)) = msq u / d := fun u => by
    simp only [h2, ← Finset.sum_div]
    rw [msq, sq (d : ℝ), div_div]
  have h4 : ∑ a : Fin d, ∑ b : Fin d, ∑ i, W * hit (Z i) (Matrix.single a b (1 : ℂ)) = W / d := by
    calc ∑ a : Fin d, ∑ b : Fin d, ∑ i, W * hit (Z i) (Matrix.single a b (1 : ℂ))
        = ∑ i, W * ∑ a : Fin d, ∑ b : Fin d, hit (Z i) (Matrix.single a b (1 : ℂ)) := by
          have h6 : ∀ a : Fin d, ∑ b : Fin d, ∑ i, W * hit (Z i) (Matrix.single a b (1 : ℂ))
              = ∑ i, ∑ b : Fin d, W * hit (Z i) (Matrix.single a b (1 : ℂ)) := fun a => Finset.sum_comm
          rw [Finset.sum_congr rfl fun a _ => h6 a, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = W * (lsq Z / d) := by
          rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ => h3 (Z i), ← Finset.sum_div, lsq]
      _ = W / d := by rw [hZ, mul_one_div]
  have h5 : ∑ a : Fin d, ∑ b : Fin d, ∑ i, W * hit (Z i) (Matrix.single a b (1 : ℂ)) ≤ d := by
    calc ∑ a : Fin d, ∑ b : Fin d, ∑ i, W * hit (Z i) (Matrix.single a b (1 : ℂ))
        ≤ ∑ _a : Fin d, ∑ _b : Fin d, (d : ℝ)⁻¹ :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (h _).trans_eq (h1 a b)
      _ = d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_inv_cancel₀ hd0.ne', mul_one]
  rw [h4, div_le_iff₀ hd0] at h5
  rwa [sq]

/-! ### The step -/

/-- **Twice as many.**  The rooms are `Fin n`; `s` are the moves in the whole hotel, `r i` their copies in room `i`, `Λ i` the
averages, `y i` carries room `i` to the whole hotel, `x` is the switch and `w` the check in another room.  The conditions `hfree`,
`hnear` and `hcheck` are asked for all lists of length at most `1` that the `s t` hardly change.  They cannot all hold: a list
with the weight `W` would give one with the weight `9 / 5 W`, and so on. -/
theorem no_twice (hd : d ≠ 0) {n : ℕ} (hn : 0 < n) {s : S → UMat d} {r : Fin n → S → UMat d}
    {Λ : Fin n → Mat d →ₗ[ℂ] Mat d} {x w : UMat d} {y : Fin n → UMat d} {l κ : ℝ} (hl : 0 < l) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 300) (hκl : 34 * Fintype.card S * κ ≤ l) (hw : (w : Mat d)ᴴ = (w : Mat d))
    (hwx : ‖(w : Mat d) * (x : Mat d) + (x : Mat d) * (w : Mat d)‖ ≤ κ)
    (hrx : ∀ i t, ‖(r i t : Mat d) * (x : Mat d) - (x : Mat d) * (r i t : Mat d)‖ ≤ κ)
    (hrw : ∀ i t, ‖(r i t : Mat d) * (w : Mat d) - (w : Mat d) * (r i t : Mat d)‖ ≤ κ)
    (hy : ∀ i t, ‖(s t : Mat d) * (y i : Mat d) - (y i : Mat d) * (r i t : Mat d)‖ ≤ κ)
    (hfair : ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat d) (W : ℝ), 0 ≤ W → Honest Z (fun _ => W) →
      Honest (fun j => Λ i (Z j)) fun _ => W)
    (hlen : ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat d), lnorm (fun j => Λ i (Z j)) ≤ lnorm Z)
    (hfree : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), lnorm Z ≤ 1 → esq s Z ≤ l →
      ∑ i, esq (r i) (fun j => Λ i (Z j)) ≤ n * (3 / 8 * l))
    (hnear : ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat d), lnorm Z ≤ 1 → esq s Z ≤ l →
      lnorm ((fun j => Λ i (Z j)) - Z) ≤ 1 / 100)
    (hcheck : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), lnorm Z ≤ 1 → esq s Z ≤ l →
      lnorm (lconj w Z - Z) ≤ 3 / 200) : False := by
  have hstep : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d) (W : ℝ), 0 ≤ W → lsq Z = 1 → esq s Z ≤ l → Honest Z (fun _ => W) →
      ∃ (ι' : Type) (_ : Fintype ι') (Z' : ι' → Mat d), lsq Z' = 1 ∧ esq s Z' ≤ l ∧ Honest Z' fun _ => 9 / 5 * W := by
    intro ι _ Z W hW hZ hsZ hZW
    have hZ1 : lnorm Z = 1 := by rw [lnorm, hZ, Real.sqrt_one]
    -- a room that hears almost nothing
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), esq (r i) (fun j => Λ i (Z j)) ≤ 3 / 8 * l := by
      refine Finset.exists_le_of_sum_le ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ((hfree ι Z hZ1.le hsZ).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨Y, hY⟩ : ∃ Y : ι → Mat d, Y = fun j => Λ i (Z j) := ⟨_, rfl⟩
    have hYZ : lnorm (Y - Z) ≤ 1 / 100 := by rw [hY]; exact hnear i ι Z hZ1.le hsZ
    have hY1 : lnorm Y ≤ 1 := by rw [hY]; exact (hlen i ι Z).trans hZ1.le
    have hY2 : 99 / 100 ≤ lnorm Y := by
      have h1 := lnorm_le_add Z Y
      rw [lnorm_sub_rev] at h1
      linarith
    have hYw : lnorm (lconj w Y - Y) ≤ 7 / 200 := by
      have h1 := lnorm_sub_le (lconj w Y) (lconj w Z) Y
      rw [← lconj_sub, lnorm_lconj] at h1
      have h2 := lnorm_sub_le (lconj w Z) Z Y
      rw [lnorm_sub_rev Z Y] at h2
      linarith [hcheck ι Z hZ1.le hsZ]
    -- the twins
    obtain ⟨V, hV⟩ : ∃ V : Bool × ι → Mat d, V = twins x w Y := ⟨_, rfl⟩
    have hV1 : 9 / 5 ≤ lsq V := by rw [hV]; exact lsq_twins_ge hκ1 hwx hY1 hY2 hYw
    have hV2 : esq (r i) V ≤ 2 * esq (r i) Y + 16 * Fintype.card S * κ := by
      rw [hV]
      exact esq_twins_le hκ (hrx i) (hrw i) hY1
    have hVW : Honest V fun _ => W := by
      rw [hV]
      refine honest_twins x hw ?_
      rw [hY]
      exact hfair i ι Z W hW hZW
    -- divided by their length
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (lnorm V)⁻¹ := ⟨_, rfl⟩
    have hV0 : 0 < lsq V := by linarith
    have hc2 : c ^ 2 * lsq V = 1 := by rw [hc, inv_pow, lnorm_sq, inv_mul_cancel₀ hV0.ne']
    have hc3 : c ^ 2 ≤ 5 / 9 := by
      by_contra hcon
      have h1 := mul_lt_mul_of_pos_right (not_le.1 hcon) hV0
      linarith
    have hcV : lsq (c • V) = 1 := by rw [lsq_rsmul, hc2]
    refine ⟨Bool × ι, inferInstance, lconj (y i) (c • V), by rw [lsq_lconj, hcV], ?_, honest_lconj (fun q => ?_) (y i)⟩
    · have h1 := esq_carry_le hκ (hy i) (Z := c • V) (by rw [lnorm, hcV, Real.sqrt_one])
      rw [esq_rsmul] at h1
      have h2 := mul_le_mul hc3 hV2 (esq_nonneg _ _) (by norm_num)
      have h3 : 0 ≤ (Fintype.card S : ℝ) * κ := mul_nonneg (Nat.cast_nonneg _) hκ
      rw [← hY] at hi
      linarith
    · have h1 : ∀ p, 9 / 5 * W * hit ((c • V) p) q = 9 / 5 * c ^ 2 * (W * hit (V p) q) := fun p => by
        rw [Pi.smul_apply, hit_rsmul]
        ring
      show ∑ p, 9 / 5 * W * hit ((c • V) p) q ≤ msq q
      rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.mul_sum]
      have h2 : 0 ≤ ∑ p, W * hit (V p) q := Finset.sum_nonneg fun p _ => mul_nonneg hW (hit_nonneg _ _)
      exact (mul_le_of_le_one_left h2 (by linarith)).trans (hVW q)
  -- again and again, from the list that has only the matrix `1`
  have hall : ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (Z : ι → Mat d),
      lsq Z = 1 ∧ esq s Z ≤ l ∧ Honest Z fun _ => (9 / 5 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      have h1 : msq (1 : Mat d) = 1 := by
        rw [msq_eq_ntr, conjTranspose_one, Matrix.one_mul, ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re,
          div_self (Nat.cast_ne_zero.2 hd)]
      refine ⟨Unit, inferInstance, fun _ => 1, by rw [lsq, Fintype.sum_unique, h1], ?_, fun q => ?_⟩
      · have h2 : ∀ t, lconj (s t) (fun _ : Unit => (1 : Mat d)) - (fun _ => 1) = 0 := fun t => by
          ext u : 1
          show (s t : Mat d) * 1 * (s t : Mat d)ᴴ - 1 = 0
          rw [Matrix.mul_one, coe_mul_conjTranspose, sub_self]
        have h3 : esq s (fun _ : Unit => (1 : Mat d)) = 0 := Finset.sum_eq_zero fun t _ => by
          rw [h2, ← lnorm_sq, lnorm_zero, zero_pow two_ne_zero]
        rw [h3]
        exact hl.le
      · rw [Fintype.sum_unique]
        show (9 / 5 : ℝ) ^ 0 * hit (1 : Mat d) q ≤ msq q
        rw [pow_zero, one_mul]
        refine (hit_le 1 q).trans_eq ?_
        rw [h1, one_mul]
    | succ k ih =>
      obtain ⟨ι, _, Z, h1, h2, h3⟩ := ih
      obtain ⟨ι', i', Z', h4, h5, h6⟩ := hstep ι Z _ (by positivity) h1 h2 h3
      refine ⟨ι', i', Z', h4, h5, ?_⟩
      rw [pow_succ']
      exact h6
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((d : ℝ) ^ 2) (by norm_num : (1 : ℝ) < 9 / 5)
  obtain ⟨ι, _, Z, h1, _, h3⟩ := hall k
  exact absurd (weight_le hd h1 h3) (not_le.2 hk)

end

end GroupApproximation.TwoTapes.Unseen
