import GroupApproximation.TwoTapes.Labels.Game
import Mathlib.Data.Matrix.Basis

/-!
# One higher than the best of six wins

For a list `Y` with labels, the products `v₁ v₂ v₃ x v₄ v₅ v₆` of six members, with a unitary matrix `x` in the middle, get
the label `best`: one higher than the best of the six labels, but at most the highest label `L`.

`best_of_six_wins`: if `Y` is full, symmetric and honest, then these products gain at least `1/4 - 1/500` against `Y`.

The proof draws a row `a₁, a₂, a₃, a₄` of members of `Y` with probability `|a₁ a₂ a₃ a₄|²`.
* `sum_quad`: the probabilities add up to `1`, and `quad` is the probability of a row of labels;
* `top_le`: the last member has the label `L` with probability at most `1/1000`, as the labels are honest;
* `bad_le`: the last member is better than the other three with probability at most `3/8`.  For the row can be read
  backwards, and with probability at least `1/4` we have `j(a₂) ≥ j(a₁)` and `j(a₃) ≥ j(a₄)` (`quarter_le`).
-/

open Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d M : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### One higher than the best of six -/

/-- One label higher, but at most the highest label. -/
def up (a : Fin (M + 1)) : Fin (M + 1) := ⟨min M ((a : ℕ) + 1), by omega⟩

/-- The best of three labels. -/
def top3 (l : ι → Fin (M + 1)) (p : (ι × ι) × ι) : Fin (M + 1) := max (max (l p.1.1) (l p.1.2)) (l p.2)

/-- One higher than the best of six labels. -/
def best (l : ι → Fin (M + 1)) (p : ((ι × ι) × ι) × ((ι × ι) × ι)) : Fin (M + 1) :=
  up (max (top3 l p.1) (top3 l p.2))

theorem lt_up {a b : Fin (M + 1)} (h : a ≤ b) (ha : a ≠ Fin.last M) : a < up b := by
  have h1 : (a : ℕ) ≤ (b : ℕ) := h
  have h2 : (a : ℕ) ≠ M := fun e => ha (Fin.ext e)
  have h3 := a.isLt
  show (a : ℕ) < min M ((b : ℕ) + 1)
  omega

theorem weight_max_le (a b : Fin (M + 1)) : weight (max a b) ≤ weight a + weight b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    linarith [weight_nonneg a]
  · rw [max_eq_left h]
    linarith [weight_nonneg b]

theorem weight_up_le (a : Fin (M + 1)) : weight (up a) ≤ 2 * weight a := by
  have h : (2 : ℝ) ^ min M ((a : ℕ) + 1) ≤ 2 ^ ((a : ℕ) + 1) := pow_le_pow_right₀ one_le_two (min_le_right _ _)
  rw [pow_succ] at h
  show (2 : ℝ) ^ min M ((a : ℕ) + 1) / 128 ≤ 2 * (2 ^ (a : ℕ) / 128)
  linarith

/-- The new weight is at most twice the sum of the six weights. -/
theorem weight_best_le (l : ι → Fin (M + 1)) (p : ((ι × ι) × ι) × ((ι × ι) × ι)) :
    weight (best l p) ≤ 2 * six (fun i => weight (l i)) p := by
  have h1 := weight_up_le (max (top3 l p.1) (top3 l p.2))
  have h2 := weight_max_le (top3 l p.1) (top3 l p.2)
  have h3 : ∀ q : (ι × ι) × ι, weight (top3 l q) ≤ three (fun i => weight (l i)) q := fun q => by
    have h4 := weight_max_le (max (l q.1.1) (l q.1.2)) (l q.2)
    have h5 := weight_max_le (l q.1.1) (l q.1.2)
    show weight (max (max (l q.1.1) (l q.1.2)) (l q.2)) ≤ weight (l q.1.1) + weight (l q.1.2) + weight (l q.2)
    linarith
  have h6 := h3 p.1
  have h7 := h3 p.2
  show weight (up (max (top3 l p.1) (top3 l p.2)))
    ≤ 2 * (three (fun i => weight (l i)) p.1 + three (fun i => weight (l i)) p.2)
  linarith

/-- What `Z` gains on average against `X`, if the pair `v ∈ X`, `u ∈ Z` is drawn with probability `|u v|²`. -/
def gain (l : ι → Fin (M + 1)) (X : ι → Mat d) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) : ℝ :=
  ∑ i, ∑ j, win (l i) (l' j) * msq (Z j * X i)

theorem duel_eq_gain (s : UMat d) (l : ι → Fin (M + 1)) (X : ι → Mat d) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) :
    duel s l X l' Z = gain l X l' (lconj s Z) := rfl

/-! ### Full lists and honest lists -/

theorem lsq_full (hd : 0 < d) {Z : ι → Mat d} (h : Full Z) : lsq Z = 1 := by
  rw [lsq_eq_gramR, h.1, ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re,
    div_self (Nat.cast_ne_zero.2 hd.ne')]

theorem sum_msq_full {X : κ → Mat d} (hX : gramR X = 1) (m : Mat d) : ∑ p, msq (X p * m) = msq m := by
  have h := lsq_mul_right m X
  rw [hX, Matrix.mul_one, ← msq_eq_ntr] at h
  exact h

theorem msq_single (a b : Fin d) : msq (Matrix.single a b (1 : ℂ)) = 1 / d := by
  have h1 : ∑ j, ‖Matrix.single a b (1 : ℂ) a j‖ ^ 2 = 1 := by
    have h2 : ∀ j ∈ Finset.univ, j ≠ b → ‖Matrix.single a b (1 : ℂ) a j‖ ^ 2 = 0 := fun j _ hj => by
      rw [Matrix.single_apply, if_neg (show ¬(a = a ∧ b = j) from fun h => hj h.2.symm), norm_zero,
        zero_pow two_ne_zero]
    rw [Finset.sum_eq_single b h2 fun h => absurd (Finset.mem_univ _) h, Matrix.single_apply,
      if_pos (show a = a ∧ b = b from ⟨rfl, rfl⟩), norm_one, one_pow]
  have h3 : ∀ i ∈ Finset.univ, i ≠ a → ∑ j, ‖Matrix.single a b (1 : ℂ) i j‖ ^ 2 = 0 := fun i _ hi =>
    Finset.sum_eq_zero fun j _ => by
      rw [Matrix.single_apply, if_neg (show ¬(a = i ∧ b = j) from fun h => hi h.1.symm), norm_zero,
        zero_pow two_ne_zero]
  rw [msq, Finset.sum_eq_single a h3 fun h => absurd (Finset.mem_univ _) h, h1]

theorem hit_single (u : Mat d) (a b : Fin d) : hit u (Matrix.single a b (1 : ℂ)) = ‖u a b‖ ^ 2 / (d : ℝ) ^ 2 := by
  have h1 : ∀ p ∈ Finset.univ, p ≠ (a, b) → star (u p.1 p.2) * Matrix.single a b (1 : ℂ) p.1 p.2 = 0 := fun p _ hp => by
    rw [Matrix.single_apply, if_neg (show ¬(a = p.1 ∧ b = p.2) from fun h => hp (Prod.ext h.1.symm h.2.symm)),
      mul_zero]
  have h2 : ∑ p : Fin d × Fin d, star (u p.1 p.2) * Matrix.single a b (1 : ℂ) p.1 p.2 = star (u a b) := by
    rw [Finset.sum_eq_single (a, b) h1 fun h => absurd (Finset.mem_univ _) h, Matrix.single_apply,
      if_pos (show a = (a, b).1 ∧ b = (a, b).2 from ⟨rfl, rfl⟩), mul_one]
  rw [hit, trace_eq, h2, norm_div, div_pow, norm_star, Complex.norm_natCast]

/-- The inequality of an honest list, added up over an orthogonal basis of matrices. -/
theorem sum_weight_le (hd : 0 < d) {Z : ι → Mat d} {w : ι → ℝ} (h : Honest Z w) :
    ∑ i, w i * msq (Z i) ≤ (d : ℝ) ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h1 : ∀ a b : Fin d, ∑ i, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) ≤ 1 / d := fun a b => by
    have h2 := h (Matrix.single a b 1)
    rw [msq_single] at h2
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h2
    rw [hit_single]
  have h3 : ∑ a : Fin d, ∑ b : Fin d, ∑ i, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) = (∑ i, w i * msq (Z i)) / d := by
    calc ∑ a : Fin d, ∑ b : Fin d, ∑ i, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2)
        = ∑ a : Fin d, ∑ i, ∑ b : Fin d, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ a : Fin d, ∑ b : Fin d, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) := Finset.sum_comm
      _ = ∑ i, w i * msq (Z i) / d := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← Finset.mul_sum, ← Finset.sum_div]
          rw [msq]
          ring
      _ = (∑ i, w i * msq (Z i)) / d := (Finset.sum_div _ _ _).symm
  have h4 : ∑ a : Fin d, ∑ b : Fin d, ∑ i, w i * (‖Z i a b‖ ^ 2 / (d : ℝ) ^ 2) ≤ ∑ _a : Fin d, ∑ _b : Fin d, 1 / (d : ℝ) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
  have h5 : ∑ _a : Fin d, ∑ _b : Fin d, 1 / (d : ℝ) = d := by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      mul_one_div_cancel hd'.ne', mul_one]
  rw [h3, h5, div_le_iff₀ hd'] at h4
  rw [sq]
  exact h4

theorem ntr_sq_le (x : Mat d) : ntr x ^ 2 ≤ msq x := by
  have h1 : ntr x = (trace ((1 : Mat d)ᴴ * x) / (d : ℂ)).re := by
    rw [conjTranspose_one, Matrix.one_mul, ntr_apply, Complex.div_natCast_re]
  have h2 : ntr x ^ 2 ≤ hit 1 x := by
    rw [h1, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have h3 : msq (1 : Mat d) ≤ 1 := by
    rw [msq_eq_ntr, conjTranspose_one, Matrix.one_mul]
    exact ntr_one_le
  exact h2.trans ((hit_le 1 x).trans (mul_le_of_le_one_left (msq_nonneg x) h3))

/-! ### Rows of four members -/

/-- The labels of a row of four members. -/
abbrev Four (M : ℕ) := (Fin (M + 1) × Fin (M + 1)) × (Fin (M + 1) × Fin (M + 1))

/-- The list of all products `a₁ a₂ a₃ a₄`. -/
def rows (Y : ι → Mat d) : (ι × ι) × (ι × ι) → Mat d := lmul (lmul Y Y) (lmul Y Y)

/-- The four labels of a row. -/
def lab4 (l : ι → Fin (M + 1)) : (ι × ι) × (ι × ι) → Four M := Prod.map (Prod.map l l) (Prod.map l l)

/-- The probability of the rows with the labels `c`. -/
def quad (l : ι → Fin (M + 1)) (Y : ι → Mat d) (c : Four M) : ℝ :=
  lsq (lmul (lmul (pick l c.1.1 Y) (pick l c.1.2 Y)) (lmul (pick l c.2.1 Y) (pick l c.2.2 Y)))

theorem quad_nonneg (l : ι → Fin (M + 1)) (Y : ι → Mat d) (c : Four M) : 0 ≤ quad l Y c := lsq_nonneg _

/-- A sum over all rows, sorted by the labels. -/
theorem sum_rows (l : ι → Fin (M + 1)) (Y : ι → Mat d) (g : Four M → ℝ) :
    ∑ r, g (lab4 l r) * msq (rows Y r) = ∑ c, g c * quad l Y c := by
  have h1 : ∀ c, ∑ r, msq (pick (lab4 l) c (rows Y) r) = quad l Y c := fun c => by
    have e : pick (lab4 l) c (rows Y)
        = lmul (lmul (pick l c.1.1 Y) (pick l c.1.2 Y)) (lmul (pick l c.2.1 Y) (pick l c.2.2 Y)) := by
      rw [lab4, rows, pick_lmul, pick_lmul, pick_lmul]
    rw [e]
    rfl
  rw [← sum_pick (lab4 l) (rows Y) (f := msq) msq_zero g]
  exact Finset.sum_congr rfl fun c _ => by rw [h1]

/-- A sum over all rows, with the last member outside. -/
theorem sum_rows_cube (l : ι → Fin (M + 1)) (Y : ι → Mat d) (g : Four M → ℝ) :
    ∑ r, g (lab4 l r) * msq (rows Y r)
      = ∑ j, ∑ p : (ι × ι) × ι, g ((l p.1.1, l p.1.2), (l p.2, l j)) * msq (cube Y p * Y j) := by
  calc ∑ r, g (lab4 l r) * msq (rows Y r)
      = ∑ q : ι × ι, ∑ i, ∑ j, g ((l q.1, l q.2), (l i, l j)) * msq (cube Y (q, i) * Y j) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have e : rows Y (q, (i, j)) = cube Y (q, i) * Y j := (Matrix.mul_assoc _ _ _).symm
        rw [e]
        rfl
    _ = ∑ q : ι × ι, ∑ j, ∑ i, g ((l q.1, l q.2), (l i, l j)) * msq (cube Y (q, i) * Y j) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ j, ∑ q : ι × ι, ∑ i, g ((l q.1, l q.2), (l i, l j)) * msq (cube Y (q, i) * Y j) := Finset.sum_comm
    _ = ∑ j, ∑ p : (ι × ι) × ι, g ((l p.1.1, l p.1.2), (l p.2, l j)) * msq (cube Y p * Y j) :=
        Finset.sum_congr rfl fun j _ => (Fintype.sum_prod_type fun p : (ι × ι) × ι =>
          g ((l p.1.1, l p.1.2), (l p.2, l j)) * msq (cube Y p * Y j)).symm

/-- The probabilities add up to `1`. -/
theorem sum_quad (hd : 0 < d) (l : ι → Fin (M + 1)) {Y : ι → Mat d} (hY : Full Y) : ∑ c, quad l Y c = 1 := by
  have h1 : ∑ r, (1 : ℝ) * msq (rows Y r) = ∑ c, (1 : ℝ) * quad l Y c := sum_rows l Y fun _ => 1
  have h2 : ∑ r, msq (rows Y r) = 1 := lsq_full hd ((hY.lmul hY).lmul (hY.lmul hY))
  simp only [one_mul] at h1
  rw [← h1, h2]

/-! ### The matrix `R` -/

/-- `∑ (a b) (a b)*` over the members `a` with the first label and the members `b` with the second one. -/
def tee (l : ι → Fin (M + 1)) (Y : ι → Mat d) (a b : Fin (M + 1)) : Mat d := gramL (lmul (pick l a Y) (pick l b Y))

theorem gramR_tee {l : ι → Fin (M + 1)} {Y : ι → Mat d} (h : LabSym l Y) (a b : Fin (M + 1)) :
    gramR (lmul (pick l a Y) (pick l b Y)) = tee l Y b a := by
  have h1 : cov (ladj (lmul (pick l a Y) (pick l b Y))) = cov (lmul (pick l b Y) (pick l a Y)) :=
    (cov_ladj_lmul _ _).trans (cov_lmul_congr (h b) (h a))
  rw [← gramL_ladj]
  exact gramL_congr h1

theorem tee_herm (l : ι → Fin (M + 1)) (Y : ι → Mat d) (a b : Fin (M + 1)) : (tee l Y a b)ᴴ = tee l Y a b := by
  simp only [tee, gramL, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]

theorem quad_eq {l : ι → Fin (M + 1)} {Y : ι → Mat d} (h : LabSym l Y) (c : Four M) :
    quad l Y c = ntr (tee l Y c.1.2 c.1.1 * tee l Y c.2.1 c.2.2) := by
  rw [quad, lsq_lmul, gramR_tee h]
  rfl

/-- The row may be read backwards. -/
theorem quad_rev {l : ι → Fin (M + 1)} {Y : ι → Mat d} (h : LabSym l Y) (a b a' b' : Fin (M + 1)) :
    quad l Y ((b', a'), (b, a)) = quad l Y ((a, b), (a', b')) := by
  have h1 : quad l Y ((b', a'), (b, a)) = ntr (tee l Y a' b' * tee l Y b a) := quad_eq h _
  have h2 : quad l Y ((a, b), (a', b')) = ntr (tee l Y b a * tee l Y a' b') := quad_eq h _
  rw [h1, h2]
  exact ntr_mul_comm _ _

/-- `R = ∑ (a b) (a b)*` over the pairs in which the label of `a` is at least the label of `b`. -/
def arr (l : ι → Fin (M + 1)) (Y : ι → Mat d) : Mat d :=
  ∑ c : Fin (M + 1) × Fin (M + 1), if c.2 ≤ c.1 then tee l Y c.1 c.2 else 0

theorem arr_swap (l : ι → Fin (M + 1)) (Y : ι → Mat d) :
    arr l Y = ∑ c : Fin (M + 1) × Fin (M + 1), if c.1 ≤ c.2 then tee l Y c.2 c.1 else 0 :=
  ((Equiv.prodComm (Fin (M + 1)) (Fin (M + 1))).sum_comp fun c => if c.2 ≤ c.1 then tee l Y c.1 c.2 else 0).symm

theorem arr_herm (l : ι → Fin (M + 1)) (Y : ι → Mat d) : (arr l Y)ᴴ = arr l Y := by
  unfold arr
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · exact tee_herm l Y _ _
  · exact conjTranspose_zero

/-- Of the pairs `a, b` and `b*, a*` at least one counts. -/
theorem half_le_ntr_arr (hd : 0 < d) {l : ι → Fin (M + 1)} {Y : ι → Mat d} (hY : Full Y) (hs : LabSym l Y) :
    1 / 2 ≤ ntr (arr l Y) := by
  have hpos : ∀ a b, 0 ≤ ntr (tee l Y a b) := fun a b => by
    rw [tee, ← lsq_eq_gramL]
    exact lsq_nonneg _
  have hswap : ∀ a b, ntr (tee l Y b a) = ntr (tee l Y a b) := fun a b => by
    rw [← gramR_tee hs a b, ← lsq_eq_gramR, lsq_eq_gramL]
    rfl
  have h1 : ntr (arr l Y) = ∑ c : Fin (M + 1) × Fin (M + 1), if c.2 ≤ c.1 then ntr (tee l Y c.1 c.2) else 0 := by
    rw [arr, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rfl
    · exact map_zero ntr
  have h2 : ntr (arr l Y) = ∑ c : Fin (M + 1) × Fin (M + 1), if c.1 ≤ c.2 then ntr (tee l Y c.1 c.2) else 0 := by
    rw [arr_swap, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · exact hswap c.1 c.2
    · exact map_zero ntr
  have h3 : ∑ c : Fin (M + 1) × Fin (M + 1), ntr (tee l Y c.1 c.2) = 1 := by
    have h4 : ∀ c : Fin (M + 1) × Fin (M + 1),
        ∑ i, msq (pick (Prod.map l l) c (lmul Y Y) i) = ntr (tee l Y c.1 c.2) := fun c => by
      rw [pick_lmul, tee, ← lsq_eq_gramL]
      rfl
    have h5 : ∑ c : Fin (M + 1) × Fin (M + 1), (1 : ℝ) * ∑ i, msq (pick (Prod.map l l) c (lmul Y Y) i)
        = ∑ i, (1 : ℝ) * msq (lmul Y Y i) := sum_pick (Prod.map l l) (lmul Y Y) (f := msq) msq_zero fun _ => 1
    have h6 : ∑ i, msq (lmul Y Y i) = 1 := lsq_full hd (hY.lmul hY)
    simp only [one_mul, h4, h6] at h5
    exact h5
  have h7 : ∑ c : Fin (M + 1) × Fin (M + 1), ntr (tee l Y c.1 c.2) ≤ ntr (arr l Y) + ntr (arr l Y) := by
    calc ∑ c : Fin (M + 1) × Fin (M + 1), ntr (tee l Y c.1 c.2)
        ≤ ∑ c : Fin (M + 1) × Fin (M + 1), ((if c.2 ≤ c.1 then ntr (tee l Y c.1 c.2) else 0)
          + if c.1 ≤ c.2 then ntr (tee l Y c.1 c.2) else 0) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h8 := hpos c.1 c.2
          rcases le_total c.1 c.2 with h9 | h9
          · rw [if_pos h9]
            split_ifs <;> linarith
          · rw [if_pos h9]
            split_ifs <;> linarith
      _ = ntr (arr l Y) + ntr (arr l Y) := by rw [Finset.sum_add_distrib, ← h1, ← h2]
  linarith

/-- The probability of `j(a₂) ≥ j(a₁)` and `j(a₃) ≥ j(a₄)` is the average of the diagonal of `R R`. -/
theorem sum_mid {l : ι → Fin (M + 1)} {Y : ι → Mat d} (hs : LabSym l Y) :
    ∑ c : Four M, (if c.1.1 ≤ c.1.2 ∧ c.2.2 ≤ c.2.1 then (1 : ℝ) else 0) * quad l Y c = ntr (arr l Y * arr l Y) := by
  have h1 : arr l Y * arr l Y = ∑ a : Fin (M + 1) × Fin (M + 1), ∑ b : Fin (M + 1) × Fin (M + 1),
      (if a.1 ≤ a.2 then tee l Y a.2 a.1 else 0) * (if b.2 ≤ b.1 then tee l Y b.1 b.2 else 0) := by
    rw [← Finset.sum_mul_sum, ← arr_swap]
    rfl
  rw [h1, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : quad l Y (a, b) = ntr (tee l Y a.2 a.1 * tee l Y b.1 b.2) := quad_eq hs (a, b)
  show (if a.1 ≤ a.2 ∧ b.2 ≤ b.1 then (1 : ℝ) else 0) * quad l Y (a, b)
    = ntr ((if a.1 ≤ a.2 then tee l Y a.2 a.1 else 0) * (if b.2 ≤ b.1 then tee l Y b.1 b.2 else 0))
  rw [e]
  by_cases h2 : a.1 ≤ a.2
  · by_cases h3 : b.2 ≤ b.1
    · rw [if_pos (show a.1 ≤ a.2 ∧ b.2 ≤ b.1 from ⟨h2, h3⟩), if_pos h2, if_pos h3, one_mul]
    · rw [if_neg (show ¬(a.1 ≤ a.2 ∧ b.2 ≤ b.1) from fun h => h3 h.2), if_neg h3, Matrix.mul_zero, map_zero, zero_mul]
  · rw [if_neg (show ¬(a.1 ≤ a.2 ∧ b.2 ≤ b.1) from fun h => h2 h.1), if_neg h2, Matrix.zero_mul, map_zero, zero_mul]

theorem quarter_le (hd : 0 < d) {l : ι → Fin (M + 1)} {Y : ι → Mat d} (hY : Full Y) (hs : LabSym l Y) :
    1 / 4 ≤ ∑ c : Four M, (if c.1.1 ≤ c.1.2 ∧ c.2.2 ≤ c.2.1 then (1 : ℝ) else 0) * quad l Y c := by
  have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (half_le_ntr_arr hd hY hs) 2
  have h2 := ntr_sq_le (arr l Y)
  rw [msq_eq_ntr, arr_herm] at h2
  rw [sum_mid hs]
  norm_num at h1
  linarith

/-! ### Bad rows -/

/-- **A row is bad with probability at most `3/8`.** -/
theorem bad_le (hd : 0 < d) {l : ι → Fin (M + 1)} {Y : ι → Mat d} (hY : Full Y) (hs : LabSym l Y) :
    ∑ c : Four M, (if c.1.1 < c.2.2 ∧ c.1.2 < c.2.2 ∧ c.2.1 < c.2.2 then (1 : ℝ) else 0) * quad l Y c ≤ 3 / 8 := by
  have h1 : ∑ c : Four M, (if c.1.1 < c.2.2 ∧ c.1.2 < c.2.2 ∧ c.2.1 < c.2.2 then (1 : ℝ) else 0) * quad l Y c
      = ∑ c : Four M, (if c.2.2 < c.1.1 ∧ c.2.1 < c.1.1 ∧ c.1.2 < c.1.1 then (1 : ℝ) else 0) * quad l Y c := by
    refine (((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.prodComm _ _))).sum_comp
      fun c : Four M => (if c.1.1 < c.2.2 ∧ c.1.2 < c.2.2 ∧ c.2.1 < c.2.2 then (1 : ℝ) else 0) * quad l Y c).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    show (if c.2.2 < c.1.1 ∧ c.2.1 < c.1.1 ∧ c.1.2 < c.1.1 then (1 : ℝ) else 0)
        * quad l Y ((c.2.2, c.2.1), (c.1.2, c.1.1))
      = (if c.2.2 < c.1.1 ∧ c.2.1 < c.1.1 ∧ c.1.2 < c.1.1 then (1 : ℝ) else 0) * quad l Y ((c.1.1, c.1.2), (c.2.1, c.2.2))
    rw [quad_rev hs]
  have h2 : ∑ c : Four M, (if c.1.1 < c.2.2 ∧ c.1.2 < c.2.2 ∧ c.2.1 < c.2.2 then (1 : ℝ) else 0) * quad l Y c
      + ∑ c : Four M, (if c.2.2 < c.1.1 ∧ c.2.1 < c.1.1 ∧ c.1.2 < c.1.1 then (1 : ℝ) else 0) * quad l Y c
      + ∑ c : Four M, (if c.1.1 ≤ c.1.2 ∧ c.2.2 ≤ c.2.1 then (1 : ℝ) else 0) * quad l Y c ≤ ∑ c, quad l Y c := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← add_mul, ← add_mul]
    refine mul_le_of_le_one_left (quad_nonneg l Y c) ?_
    by_cases h4 : c.1.1 < c.2.2 ∧ c.1.2 < c.2.2 ∧ c.2.1 < c.2.2
    · have h5 : ¬(c.2.2 < c.1.1 ∧ c.2.1 < c.1.1 ∧ c.1.2 < c.1.1) := fun h => lt_irrefl _ (h4.1.trans h.1)
      have h6 : ¬(c.1.1 ≤ c.1.2 ∧ c.2.2 ≤ c.2.1) := fun h => lt_irrefl _ (h4.2.2.trans_le h.2)
      rw [if_pos h4, if_neg h5, if_neg h6]
      norm_num
    · by_cases h5 : c.2.2 < c.1.1 ∧ c.2.1 < c.1.1 ∧ c.1.2 < c.1.1
      · have h6 : ¬(c.1.1 ≤ c.1.2 ∧ c.2.2 ≤ c.2.1) := fun h => lt_irrefl _ (h5.2.2.trans_le h.1)
        rw [if_neg h4, if_pos h5, if_neg h6]
        norm_num
      · rw [if_neg h4, if_neg h5]
        split_ifs <;> norm_num
  have h3 := quarter_le hd hY hs
  rw [← h1, sum_quad hd l hY] at h2
  linarith

/-- **The label `L` is rare.** -/
theorem top_le (hd : 0 < d) (hM : 128000 * (d : ℝ) ^ 2 ≤ 2 ^ M) {l : ι → Fin (M + 1)} {Y : ι → Mat d} (hY : Full Y)
    (hh : Honest Y fun i => weight (l i)) :
    ∑ c : Four M, (if c.2.2 = Fin.last M then (1 : ℝ) else 0) * quad l Y c ≤ 1 / 1000 := by
  have h1 : ∑ c : Four M, (if c.2.2 = Fin.last M then (1 : ℝ) else 0) * quad l Y c
      = ∑ j, (if l j = Fin.last M then (1 : ℝ) else 0) * msq (Y j) := by
    refine (sum_rows l Y fun c => if c.2.2 = Fin.last M then (1 : ℝ) else 0).symm.trans
      ((sum_rows_cube l Y fun c => if c.2.2 = Fin.last M then (1 : ℝ) else 0).trans ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    show ∑ p, (if l j = Fin.last M then (1 : ℝ) else 0) * msq (cube Y p * Y j) = _
    rw [← Finset.mul_sum, sum_msq_full (full_cube hY).1]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, (if l j = Fin.last M then (1 : ℝ) else 0) * msq (Y j) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (msq_nonneg _)
    split_ifs <;> norm_num
  have h2 : weight (Fin.last M) * S ≤ (d : ℝ) ^ 2 := by
    rw [hS, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_weight_le hd hh)
    show weight (Fin.last M) * ((if l j = Fin.last M then (1 : ℝ) else 0) * msq (Y j)) ≤ weight (l j) * msq (Y j)
    by_cases h : l j = Fin.last M
    · exact le_of_eq (by rw [if_pos h, one_mul, h])
    · rw [if_neg h, zero_mul, mul_zero]
      exact mul_nonneg (weight_nonneg _) (msq_nonneg _)
  have h3 : 1000 * (d : ℝ) ^ 2 ≤ weight (Fin.last M) := by
    show 1000 * (d : ℝ) ^ 2 ≤ 2 ^ M / 128
    linarith
  have h4 : (d : ℝ) ^ 2 * (1000 * S) ≤ (d : ℝ) ^ 2 * 1 := by
    have h5 := mul_le_mul_of_nonneg_right h3 hS0
    linarith
  have h6 : 1000 * S ≤ 1 := le_of_mul_le_mul_left h4 (pow_pos (Nat.cast_pos.2 hd) 2)
  rw [h1, ← hS]
  linarith

/-- The new label wins against the last member of the row, except if the row is bad or the last label is `L`. -/
def score (c : Four M) : ℝ :=
  if (c.1.1 < c.2.2 ∧ c.1.2 < c.2.2 ∧ c.2.1 < c.2.2) ∨ c.2.2 = Fin.last M then -1 else 1

theorem le_sum_score (hd : 0 < d) (hM : 128000 * (d : ℝ) ^ 2 ≤ 2 ^ M) {l : ι → Fin (M + 1)} {Y : ι → Mat d}
    (hY : Full Y) (hs : LabSym l Y) (hh : Honest Y fun i => weight (l i)) :
    1 / 4 - 1 / 500 ≤ ∑ c : Four M, score c * quad l Y c := by
  have h1 := bad_le hd hY hs
  have h2 := top_le hd hM hY hh
  have h3 := sum_quad hd l hY
  have h4 : ∑ c, quad l Y c
      - 2 * ∑ c : Four M, (if c.1.1 < c.2.2 ∧ c.1.2 < c.2.2 ∧ c.2.1 < c.2.2 then (1 : ℝ) else 0) * quad l Y c
      - 2 * ∑ c : Four M, (if c.2.2 = Fin.last M then (1 : ℝ) else 0) * quad l Y c
      ≤ ∑ c : Four M, score c * quad l Y c := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h5 := quad_nonneg l Y c
    unfold score
    by_cases h6 : c.1.1 < c.2.2 ∧ c.1.2 < c.2.2 ∧ c.2.1 < c.2.2
    · rw [if_pos h6, if_pos (Or.inl h6)]
      split_ifs <;> linarith
    · by_cases h7 : c.2.2 = Fin.last M
      · rw [if_neg h6, if_pos h7, if_pos (Or.inr h7)]
        linarith
      · rw [if_neg h6, if_neg h7, if_neg (not_or.2 ⟨h6, h7⟩)]
        linarith
  linarith

theorem score_le_win (l : ι → Fin (M + 1)) (j : ι) (p : ((ι × ι) × ι) × ((ι × ι) × ι)) :
    score ((l p.2.1.1, l p.2.1.2), (l p.2.2, l j)) ≤ win (l j) (best l p) := by
  show (if (l p.2.1.1 < l j ∧ l p.2.1.2 < l j ∧ l p.2.2 < l j) ∨ l j = Fin.last M then (-1 : ℝ) else 1) ≤ _
  by_cases h : (l p.2.1.1 < l j ∧ l p.2.1.2 < l j ∧ l p.2.2 < l j) ∨ l j = Fin.last M
  · rw [if_pos h]
    exact (abs_le.1 (abs_win_le _ _)).1
  · have h1 : l j ≤ max (top3 l p.1) (top3 l p.2) := by
      by_contra hc
      have h2 : top3 l p.2 < l j := (le_max_right _ _).trans_lt (not_le.1 hc)
      have h3 : max (l p.2.1.1) (l p.2.1.2) < l j := (le_max_left _ (l p.2.2)).trans_lt h2
      exact h (Or.inl ⟨(le_max_left _ _).trans_lt h3, (le_max_right _ _).trans_lt h3,
        (le_max_right _ (l p.2.2)).trans_lt h2⟩)
    have h4 : l j < best l p := lt_up h1 fun e => h (Or.inr e)
    rw [if_neg h, win, if_pos h4]

/-- The lemma for one switch `x`. -/
theorem le_gain_around1 (hd : 0 < d) (hM : 128000 * (d : ℝ) ^ 2 ≤ 2 ^ M) {l : ι → Fin (M + 1)} {Y : ι → Mat d}
    (hY : Full Y) (hs : LabSym l Y) (hh : Honest Y fun i => weight (l i)) (x : UMat d) :
    1 / 4 - 1 / 500 ≤ gain l Y (best l) (around1 (x : Mat d) Y) := by
  have h1 : ∀ m : Mat d, ∑ p, msq (cube Y p * (x : Mat d) * m) = msq m := sum_msq_full (full_mulu (full_cube hY) x).1
  have h2 : ∀ j, ∑ q : (ι × ι) × ι, score ((l q.1.1, l q.1.2), (l q.2, l j)) * msq (cube Y q * Y j)
      = ∑ p : ((ι × ι) × ι) × ((ι × ι) × ι),
        score ((l p.2.1.1, l p.2.1.2), (l p.2.2, l j)) * msq (around1 (x : Mat d) Y p * Y j) := fun j => by
    calc ∑ q : (ι × ι) × ι, score ((l q.1.1, l q.1.2), (l q.2, l j)) * msq (cube Y q * Y j)
        = ∑ q : (ι × ι) × ι, ∑ p : (ι × ι) × ι,
            score ((l q.1.1, l q.1.2), (l q.2, l j)) * msq (cube Y p * (x : Mat d) * cube Y q * Y j) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_sum, ← h1 (cube Y q * Y j)]
          simp only [Matrix.mul_assoc]
      _ = ∑ p : (ι × ι) × ι, ∑ q : (ι × ι) × ι,
            score ((l q.1.1, l q.1.2), (l q.2, l j)) * msq (cube Y p * (x : Mat d) * cube Y q * Y j) := Finset.sum_comm
      _ = ∑ p : ((ι × ι) × ι) × ((ι × ι) × ι),
            score ((l p.2.1.1, l p.2.1.2), (l p.2.2, l j)) * msq (around1 (x : Mat d) Y p * Y j) :=
          (Fintype.sum_prod_type fun p : ((ι × ι) × ι) × ((ι × ι) × ι) =>
            score ((l p.2.1.1, l p.2.1.2), (l p.2.2, l j)) * msq (around1 (x : Mat d) Y p * Y j)).symm
  refine (le_sum_score hd hM hY hs hh).trans ?_
  rw [← sum_rows l Y score, sum_rows_cube]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [h2]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (score_le_win l j p) (msq_nonneg _)

/-- **One higher than the best of six wins.** -/
theorem best_of_six_wins (hd : 0 < d) (hM : 128000 * (d : ℝ) ^ 2 ≤ 2 ^ M) {l : ι → Fin (M + 1)} {Y : ι → Mat d}
    (hY : Full Y) (hs : LabSym l Y) (hh : Honest Y fun i => weight (l i)) [Nonempty κ] (x : κ → UMat d) :
    1 / 4 - 1 / 500 ≤ gain l Y (fun c : κ × (((ι × ι) × ι) × ((ι × ι) × ι)) => best l c.2)
      (lavg fun b => around1 (x b : Mat d) Y) := by
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have e : gain l Y (fun c : κ × (((ι × ι) × ι) × ((ι × ι) × ι)) => best l c.2) (lavg fun b => around1 (x b : Mat d) Y)
      = (Fintype.card κ : ℝ)⁻¹ * ∑ b, gain l Y (best l) (around1 (x b : Mat d) Y) := by
    calc gain l Y (fun c : κ × (((ι × ι) × ι) × ((ι × ι) × ι)) => best l c.2) (lavg fun b => around1 (x b : Mat d) Y)
        = ∑ j, ∑ b, ∑ p, (Fintype.card κ : ℝ)⁻¹ * (win (l j) (best l p) * msq (around1 (x b : Mat d) Y p * Y j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => ?_
          show win (l j) (best l p) * msq (((√(Fintype.card κ : ℝ))⁻¹ • around1 (x b : Mat d) Y p) * Y j) = _
          rw [Matrix.smul_mul, msq_real_smul, inv_sqrt_card_sq]
          ring
      _ = ∑ b, ∑ j, ∑ p, (Fintype.card κ : ℝ)⁻¹ * (win (l j) (best l p) * msq (around1 (x b : Mat d) Y p * Y j)) :=
          Finset.sum_comm
      _ = (Fintype.card κ : ℝ)⁻¹ * ∑ b, gain l Y (best l) (around1 (x b : Mat d) Y) := by
          simp only [gain, Finset.mul_sum]
  have h1 : (Fintype.card κ : ℝ) * (1 / 4 - 1 / 500) ≤ ∑ b, gain l Y (best l) (around1 (x b : Mat d) Y) := by
    have h2 := Finset.card_nsmul_le_sum (Finset.univ : Finset κ)
      (fun b => gain l Y (best l) (around1 (x b : Mat d) Y)) (1 / 4 - 1 / 500) fun b _ =>
        le_gain_around1 hd hM hY hs hh (x b)
    rwa [Finset.card_univ, nsmul_eq_mul] at h2
  rw [e]
  calc (1 / 4 - 1 / 500 : ℝ) = (Fintype.card κ : ℝ)⁻¹ * ((Fintype.card κ : ℝ) * (1 / 4 - 1 / 500)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hcard.le)

end

end GroupApproximation.TwoTapes.Labels
