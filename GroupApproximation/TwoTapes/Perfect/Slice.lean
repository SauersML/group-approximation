import GroupApproximation.TwoTapes.Lamps.CornerOp
import GroupApproximation.TwoTapes.Perfect.Rival
import Mathlib.Data.Finset.Card

/-!
# Where to cut

Let `C` and `T` be unitary matrices such that `T * C` is close to `C * C * T` in the operator norm.  In a basis of eigenvectors the
matrix `C + Cᴴ` is diagonal, with entries `lam a` between `-2` and `2`; the entry is `2` where `C` is `1`.  The matrix `T` nearly
carries `lam` to `lam ^ 2 - 2`, so it moves everything that is near `2`, but not at `2`, away from `2`.  By counting we see:

* if all entries are at least `7/4`, then `C` is close to `1` (`norm_sq_le_of_near`);
* the number of entries below `7/4` is at most three times the number of entries below `3/2` (`card_far_le`).

Hence between `3/2` and `7/4` there is a short interval that contains only a small part of the entries below it (`exists_step`).  This
is the place where we cut: a unitary matrix that nearly commutes with `C` moves little across it (`fsq_leak_pick_le`).
-/

namespace GroupApproximation.TwoTapes.Perfect

open Matrix Lamps
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Rows and columns -/

theorem row_sum (U : unitaryGroup n ℂ) (a : n) : ∑ b, ‖(U : Matrix n n ℂ) a b‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun (unit_right U) a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ((∑ b, ‖(U : Matrix n n ℂ) a b‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  exact_mod_cast h2

theorem sum_col_le (E : Matrix n n ℂ) (b : n) : ∑ a, ‖E a b‖ ^ 2 ≤ ‖E‖ ^ 2 := by
  have h1 := fsq_mul_le_norm E (cols (fun _ : Unit => b) : Matrix n Unit ℂ)
  have h2 : fsq (cols (fun _ : Unit => b) : Matrix n Unit ℂ) = 1 := by
    rw [fsq_of_iso (cols_iso (f := fun _ : Unit => b) (Function.injective_of_subsingleton _)), Fintype.card_unit, Nat.cast_one]
  have h3 : fsq (E.submatrix id fun _ : Unit => b) = ∑ a, ‖E a b‖ ^ 2 := by
    show ∑ a, ∑ _j : Unit, ‖E a b‖ ^ 2 = _
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.univ_unique, Finset.sum_singleton]
  rwa [h2, mul_one, mul_cols, h3] at h1

theorem sum_row_le (E : Matrix n n ℂ) (a : n) : ∑ b, ‖E a b‖ ^ 2 ≤ ‖E‖ ^ 2 := by
  have h1 := sum_col_le Eᴴ a
  rw [l2_opNorm_conjTranspose] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) h1
  rw [conjTranspose_apply, norm_star]

/-- The entries of a unitary matrix in the columns `B`. -/
theorem sum_box_le (U : unitaryGroup n ℂ) (I B : Finset n) : ∑ a ∈ I, ∑ b ∈ B, ‖(U : Matrix n n ℂ) a b‖ ^ 2 ≤ B.card := by
  rw [Finset.sum_comm]
  have h1 : ∀ b ∈ B, ∑ a ∈ I, ‖(U : Matrix n n ℂ) a b‖ ^ 2 ≤ 1 := fun b _ => by
    refine le_trans ?_ (col_sum U b).le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => sq_nonneg _
  refine (Finset.sum_le_card_nsmul B _ _ h1).trans_eq ?_
  rw [nsmul_eq_mul, mul_one]

/-- Entries that are small because a multiple of them occurs in a matrix with a small norm. -/
theorem sum_far_le {U E : Matrix n n ℂ} {I B : Finset n} {w ε : ℝ} (hw : 0 < w) (hE : ‖E‖ ≤ ε)
    (h : ∀ a ∈ I, ∀ b ∈ B, w * ‖U a b‖ ≤ ‖E a b‖) : ∑ a ∈ I, ∑ b ∈ B, ‖U a b‖ ^ 2 ≤ (ε / w) ^ 2 * I.card := by
  have h1 : ∀ a ∈ I, ∑ b ∈ B, ‖U a b‖ ^ 2 ≤ (ε / w) ^ 2 := fun a ha => by
    have h2 : w ^ 2 * ∑ b ∈ B, ‖U a b‖ ^ 2 ≤ ε ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ B, w ^ 2 * ‖U a b‖ ^ 2 ≤ ∑ b ∈ B, ‖E a b‖ ^ 2 := Finset.sum_le_sum fun b hb => by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (mul_nonneg hw.le (norm_nonneg _)) (h a ha b hb) 2
        _ ≤ ∑ b, ‖E a b‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ => sq_nonneg _
        _ ≤ ‖E‖ ^ 2 := sum_row_le E a
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
    rw [div_pow, le_div_iff₀ (pow_pos hw 2), mul_comm]
    exact h2
  refine (Finset.sum_le_card_nsmul I _ _ h1).trans_eq ?_
  rw [nsmul_eq_mul, mul_comm]

/-- **Counting.**  If the unitary matrix `T` sends the rows `I` mostly into the columns `K`, then `I` is hardly larger than `K`. -/
theorem card_le_card {T : unitaryGroup n ℂ} {E : Matrix n n ℂ} {I K : Finset n} {w ε : ℝ} (hw : 0 < w) (hE : ‖E‖ ≤ ε)
    (h : ∀ a ∈ I, ∀ b ∉ K, w * ‖(T : Matrix n n ℂ) a b‖ ≤ ‖E a b‖) : (I.card : ℝ) ≤ (ε / w) ^ 2 * I.card + K.card := by
  have h1 : (I.card : ℝ) = ∑ a ∈ I, (∑ b ∈ K, ‖(T : Matrix n n ℂ) a b‖ ^ 2 + ∑ b ∈ Kᶜ, ‖(T : Matrix n n ℂ) a b‖ ^ 2) := by
    simp only [Finset.sum_add_sum_compl, row_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib] at h1
  have h2 := sum_box_le T I K
  have h3 := sum_far_le (U := (T : Matrix n n ℂ)) (I := I) (B := Kᶜ) hw hE fun a ha b hb => h a ha b (Finset.mem_compl.1 hb)
  linarith

/-! ### Cutting out some of the basis vectors -/

/-- The elements of `S`, with numbers. -/
def pick (S : Finset n) (i : Fin S.card) : n := (S.equivFin.symm i : n)

theorem pick_mem (S : Finset n) (i : Fin S.card) : pick S i ∈ S := (S.equivFin.symm i).2

theorem pick_inj (S : Finset n) : Function.Injective (pick S) := fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)

theorem sum_pick (S : Finset n) (g : n → ℝ) : ∑ i, g (pick S i) = ∑ a ∈ S, g a :=
  (Equiv.sum_comp S.equivFin.symm fun a : S => g a).trans (Finset.sum_coe_sort S g)

/-- What leaks out of `S`: a part goes from `S` to the rest of `K`, which is not large, and a part goes out of `K`, which is far. -/
theorem fsq_leak_pick_le {U : unitaryGroup n ℂ} {E : Matrix n n ℂ} {S K : Finset n} (hSK : S ⊆ K) {w ε : ℝ} (hw : 0 < w)
    (hE : ‖E‖ ≤ ε) (h : ∀ a ∈ S, ∀ b ∉ K, w * ‖(U : Matrix n n ℂ) a b‖ ≤ ‖E a b‖) :
    fsq (leak (cols (pick S)) (U : Matrix n n ℂ)) ≤ (ε / w) ^ 2 * S.card + (K.card - S.card) := by
  have h1 : fsq ((U : Matrix n n ℂ).submatrix (pick S) (pick S)) = ∑ a ∈ S, ∑ b ∈ S, ‖(U : Matrix n n ℂ) a b‖ ^ 2 := by
    have h2 : ∀ i, ∑ j, ‖(U : Matrix n n ℂ) (pick S i) (pick S j)‖ ^ 2 = ∑ b ∈ S, ‖(U : Matrix n n ℂ) (pick S i) b‖ ^ 2 := fun i =>
      sum_pick S fun b => ‖(U : Matrix n n ℂ) (pick S i) b‖ ^ 2
    show ∑ i, ∑ j, ‖(U : Matrix n n ℂ) (pick S i) (pick S j)‖ ^ 2 = _
    exact (Finset.sum_congr rfl fun i _ => h2 i).trans (sum_pick S fun a => ∑ b ∈ S, ‖(U : Matrix n n ℂ) a b‖ ^ 2)
  have h2 : (S.card : ℝ) = ∑ a ∈ S, (∑ b ∈ K \ S, ‖(U : Matrix n n ℂ) a b‖ ^ 2 + ∑ b ∈ S, ‖(U : Matrix n n ℂ) a b‖ ^ 2
      + ∑ b ∈ Kᶜ, ‖(U : Matrix n n ℂ) a b‖ ^ 2) := by
    simp only [Finset.sum_sdiff hSK, Finset.sum_add_sum_compl, row_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  have h3 := sum_box_le U S (K \ S)
  have h4 : ((K \ S).card : ℝ) + S.card = K.card := by
    rw [← Nat.cast_add, Finset.card_sdiff_add_card_eq_card hSK]
  have h5 := sum_far_le (U := (U : Matrix n n ℂ)) (I := S) (B := Kᶜ) hw hE fun a ha b hb => h a ha b (Finset.mem_compl.1 hb)
  rw [fsq_leak (cols_iso (pick_inj S)) (unit_left U), cols_press, h1, Fintype.card_fin]
  linarith

/-! ### Unitary matrices and the operator norm -/

theorem norm_unit_le (U : unitaryGroup n ℂ) : ‖(U : Matrix n n ℂ)‖ ≤ 1 := norm_le_of_fsq zero_le_one fun Y =>
  (fsq_unit_mul U Y).le.trans_eq (by rw [one_pow, one_mul])

theorem norm_star_unit_le (U : unitaryGroup n ℂ) : ‖(U : Matrix n n ℂ)ᴴ‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose]
  exact norm_unit_le U

theorem norm_mul_mul_le {A X B : Matrix n n ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * X * B‖ ≤ ‖X‖ := by
  have h1 : ‖A * X‖ ≤ ‖X‖ := (l2_opNorm_mul A X).trans
    ((mul_le_mul_of_nonneg_right hA (norm_nonneg X)).trans_eq (one_mul _))
  exact (l2_opNorm_mul (A * X) B).trans
    ((mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans ((mul_one _).trans_le h1))

theorem norm_conj (W : unitaryGroup n ℂ) (X : Matrix n n ℂ) : ‖(W : Matrix n n ℂ)ᴴ * X * (W : Matrix n n ℂ)‖ = ‖X‖ := by
  refine le_antisymm (norm_mul_mul_le (norm_star_unit_le W) (norm_unit_le W)) ?_
  have h1 : (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * X * (W : Matrix n n ℂ)) * (W : Matrix n n ℂ)ᴴ = X := by
    calc (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * X * (W : Matrix n n ℂ)) * (W : Matrix n n ℂ)ᴴ
        = (W : Matrix n n ℂ) * (W : Matrix n n ℂ)ᴴ * X * ((W : Matrix n n ℂ) * (W : Matrix n n ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [unit_right, Matrix.one_mul, Matrix.mul_one]
  have h2 := norm_mul_mul_le (X := (W : Matrix n n ℂ)ᴴ * X * (W : Matrix n n ℂ)) (norm_unit_le W) (norm_star_unit_le W)
  rwa [h1] at h2

/-! ### The diagonal of `C + Cᴴ` -/

theorem ring_double {R : Type*} [Ring R] {c d t : R} (h1 : c * d = 1) (h2 : d * c = 1) :
    t * c - c * c * t - d * d * (t * c - c * c * t) * d = t * (c + d) - ((c + d) * (c + d) - (1 + 1)) * t := by
  have e1 : d * d * (t * c) * d = d * d * t := by rw [mul_assoc, mul_assoc t c d, h1, mul_one]
  have e2 : d * d * (c * c * t) = t := by
    calc d * d * (c * c * t) = d * (d * c) * c * t := by simp only [mul_assoc]
      _ = t := by rw [h2, mul_one, h2, one_mul]
  have e3 : d * d * (t * c - c * c * t) * d = d * d * t - t * d := by rw [mul_sub, sub_mul, e1, e2]
  have e4 : (c + d) * (c + d) - (1 + 1) = c * c + d * d := by
    rw [add_mul, mul_add, mul_add, h1, h2]
    abel
  rw [e3, e4, mul_add, add_mul]
  abel

theorem ring_comm {R : Type*} [Ring R] {c d u : R} (h1 : c * d = 1) (h2 : d * c = 1) :
    c * u - u * c - d * (c * u - u * c) * d = (c + d) * u - u * (c + d) := by
  have e1 : d * (c * u) * d = u * d := by rw [← mul_assoc d c u, h2, one_mul]
  have e2 : d * (u * c) * d = d * u := by rw [mul_assoc, mul_assoc u c d, h1, mul_one]
  have e3 : d * (c * u - u * c) * d = u * d - d * u := by rw [mul_sub, sub_mul, e1, e2]
  rw [e3, mul_add, add_mul]
  abel

/-- The same with the multiplication of matrices. -/
theorem mat_double {c d t : Matrix n n ℂ} (h1 : c * d = 1) (h2 : d * c = 1) :
    t * c - c * c * t - d * d * (t * c - c * c * t) * d = t * (c + d) - ((c + d) * (c + d) - (1 + 1)) * t := ring_double h1 h2

theorem mat_comm {c d u : Matrix n n ℂ} (h1 : c * d = 1) (h2 : d * c = 1) :
    c * u - u * c - d * (c * u - u * c) * d = (c + d) * u - u * (c + d) := ring_comm h1 h2

theorem weight_le {w x : ℝ} {u e : ℂ} (he : e = (x : ℂ) * u) (h : w ≤ |x|) : w * ‖u‖ ≤ ‖e‖ := by
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The entries below `s`. -/
def far (lam : n → ℝ) (s : ℝ) : Finset n := Finset.univ.filter fun a => lam a < s

theorem mem_far {lam : n → ℝ} {s : ℝ} {a : n} : a ∈ far lam s ↔ lam a < s := by
  rw [far, Finset.mem_filter, and_iff_right (Finset.mem_univ a)]

section diag

variable {C : unitaryGroup n ℂ} {lam : n → ℝ} (hA : (C : Matrix n n ℂ) + (C : Matrix n n ℂ)ᴴ = diagonal fun a => (lam a : ℂ))

include hA

theorem lam_eq (a : n) : lam a = 2 * ((C : Matrix n n ℂ) a a).re := by
  have h1 := congrArg Complex.re (congrFun (congrFun hA a) a)
  rw [diagonal_apply_eq, Complex.ofReal_re] at h1
  have h2 : ((C : Matrix n n ℂ) + (C : Matrix n n ℂ)ᴴ) a a = (C : Matrix n n ℂ) a a + star ((C : Matrix n n ℂ) a a) := rfl
  rw [h2, Complex.add_re, Complex.star_def, Complex.conj_re] at h1
  linarith

theorem lam_le (a : n) : lam a ≤ 2 := by
  rw [lam_eq hA a]
  linarith [(Complex.re_le_norm ((C : Matrix n n ℂ) a a)).trans (norm_entry_le C a a)]

/-- A matrix that nearly commutes with `C` has small entries between places where `lam` is different. -/
theorem exists_comm_entries {U : unitaryGroup n ℂ} {ε : ℝ}
    (hU : ‖(C : Matrix n n ℂ) * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * (C : Matrix n n ℂ)‖ ≤ ε) :
    ∃ E : Matrix n n ℂ, ‖E‖ ≤ 2 * ε ∧ ∀ a b, E a b = ((lam a - lam b : ℝ) : ℂ) * (U : Matrix n n ℂ) a b := by
  have e := mat_comm (u := (U : Matrix n n ℂ)) (unit_right C) (unit_left C)
  obtain ⟨X, hX⟩ : ∃ X, X = (C : Matrix n n ℂ) * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * (C : Matrix n n ℂ) := ⟨_, rfl⟩
  rw [← hX] at hU e
  rw [hA] at e
  refine ⟨X - (C : Matrix n n ℂ)ᴴ * X * (C : Matrix n n ℂ)ᴴ, ?_, fun a b => ?_⟩
  · have h1 := norm_mul_mul_le (X := X) (norm_star_unit_le C) (norm_star_unit_le C)
    refine (norm_sub_le _ _).trans ?_
    linarith
  · rw [e, Matrix.sub_apply, diagonal_mul, mul_diagonal]
    push_cast
    ring

/-- The matrix `T` nearly carries `lam` to `lam ^ 2 - 2`. -/
theorem exists_double_entries {T : unitaryGroup n ℂ} {ε : ℝ} (hT : ‖(T : Matrix n n ℂ) * (C : Matrix n n ℂ)
      - (C : Matrix n n ℂ) * (C : Matrix n n ℂ) * (T : Matrix n n ℂ)‖ ≤ ε) :
    ∃ E : Matrix n n ℂ, ‖E‖ ≤ 2 * ε ∧ ∀ a b, E a b = ((lam b - (lam a ^ 2 - 2) : ℝ) : ℂ) * (T : Matrix n n ℂ) a b := by
  have e := mat_double (t := (T : Matrix n n ℂ)) (unit_right C) (unit_left C)
  obtain ⟨X, hX⟩ : ∃ X, X = (T : Matrix n n ℂ) * (C : Matrix n n ℂ)
      - (C : Matrix n n ℂ) * (C : Matrix n n ℂ) * (T : Matrix n n ℂ) := ⟨_, rfl⟩
  rw [← hX] at hT e
  rw [hA, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (diagonal fun a => (lam a : ℂ))] at e
  refine ⟨X - (C : Matrix n n ℂ)ᴴ * (C : Matrix n n ℂ)ᴴ * X * (C : Matrix n n ℂ)ᴴ, ?_, fun a b => ?_⟩
  · have h0 : ‖(C : Matrix n n ℂ)ᴴ * (C : Matrix n n ℂ)ᴴ‖ ≤ 1 :=
      (l2_opNorm_mul _ _).trans (mul_le_one₀ (norm_star_unit_le C) (norm_nonneg _) (norm_star_unit_le C))
    have h1 := norm_mul_mul_le (X := X) h0 (norm_star_unit_le C)
    refine (norm_sub_le _ _).trans ?_
    linarith
  · rw [e, Matrix.sub_apply, mul_diagonal, Matrix.sub_apply, diagonal_mul, diagonal_mul, Matrix.add_apply]
    push_cast
    ring

variable {T : unitaryGroup n ℂ} {E : Matrix n n ℂ} {ε : ℝ} (hE : ‖E‖ ≤ ε)
  (hET : ∀ a b, E a b = ((lam b - (lam a ^ 2 - 2) : ℝ) : ℂ) * (T : Matrix n n ℂ) a b)

include hE hET

/-- **Near `1` there is nothing but `1`.** -/
theorem norm_sq_le_of_near (hnear : ∀ a, 7 / 4 ≤ lam a) : ‖(C : Matrix n n ℂ) - 1‖ ^ 2 ≤ ε := by
  have hε : 0 ≤ ε := (norm_nonneg E).trans hE
  have h1 : ∀ a, 2 - lam a ≤ ε := by
    intro a₀
    haveI : Nonempty n := ⟨a₀⟩
    obtain ⟨m, hm⟩ := Finite.exists_min lam
    have h2 : 2 - lam m ≤ ε := by
      by_contra hno
      have hw : ε < 2 - lam m := not_le.1 hno
      have hw0 : 0 < 2 - lam m := lt_of_le_of_lt hε hw
      have h3 := card_le_card (T := T) (I := {m}) (K := ∅) hw0 hE fun a ha b _ => by
        rw [Finset.mem_singleton.1 ha]
        refine weight_le (hET m b) (le_trans ?_ (le_abs_self _))
        nlinarith [hm b, hnear m, mul_nonneg hw0.le (le_trans (by norm_num) (hnear m) : (0 : ℝ) ≤ lam m)]
      rw [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, add_zero, mul_one] at h3
      have h4 : (ε / (2 - lam m)) ^ 2 < 1 :=
        pow_lt_one₀ (div_nonneg hε hw0.le) ((div_lt_one hw0).2 hw) two_ne_zero
      linarith
    linarith [hm a₀]
  have h3 : ((C : Matrix n n ℂ) - 1)ᴴ * ((C : Matrix n n ℂ) - 1) = diagonal fun a => ((2 - lam a : ℝ) : ℂ) := by
    have h4 : ((C : Matrix n n ℂ) - 1)ᴴ * ((C : Matrix n n ℂ) - 1) = 1 + 1 - ((C : Matrix n n ℂ) + (C : Matrix n n ℂ)ᴴ) := by
      rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, unit_left, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [h4, hA]
    ext i j
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, diagonal_apply, diagonal_apply]
    split_ifs
    · push_cast
      ring
    · ring
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, h3, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hε]
  intro a
  show ‖((2 - lam a : ℝ) : ℂ)‖ ≤ ε
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [lam_le hA a])]
  exact h1 a

omit hA in
/-- **Few entries come near `1`.** -/
theorem card_far_le (hε : ε ≤ 1 / 10) : ((far lam (7 / 4)).card : ℝ) ≤ 3 * (far lam (3 / 2)).card := by
  have hε0 : 0 ≤ ε := (norm_nonneg E).trans hE
  obtain ⟨I, hI⟩ : ∃ I : Finset n, I = Finset.univ.filter fun a => -1 ≤ lam a ∧ lam a < 7 / 4 := ⟨_, rfl⟩
  have hmem : ∀ a, a ∈ I ↔ -1 ≤ lam a ∧ lam a < 7 / 4 := fun a => by
    rw [hI, Finset.mem_filter, and_iff_right (Finset.mem_univ a)]
  have h1 := card_le_card (T := T) (I := I) (K := far lam (3 / 2)) (w := 2 / 5) (by norm_num) hE fun a ha b hb => by
    obtain ⟨h2, h3⟩ := (hmem a).1 ha
    have h4 : 3 / 2 ≤ lam b := not_lt.1 fun h5 => hb (mem_far.2 h5)
    refine weight_le (hET a b) (le_trans ?_ (le_abs_self _))
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 7 / 4 - lam a) (by linarith : (0 : ℝ) ≤ lam a + 7 / 4)]
  have h2 : (ε / (2 / 5)) ^ 2 ≤ 1 / 16 := by
    have h3 : ε / (2 / 5) ≤ 1 / 4 := (div_le_iff₀ (by norm_num)).2 (hε.trans (by norm_num))
    refine (pow_le_pow_left₀ (div_nonneg hε0 (by norm_num)) h3 2).trans_eq (by norm_num)
  have h3 : ((far lam (7 / 4)).card : ℝ) ≤ I.card + (far lam (3 / 2)).card := by
    have h4 : far lam (7 / 4) ⊆ I ∪ far lam (3 / 2) := by
      intro a ha
      rcases lt_or_ge (lam a) (-1) with h5 | h5
      · exact Finset.mem_union_right _ (mem_far.2 (by linarith))
      · exact Finset.mem_union_left _ ((hmem a).2 ⟨h5, mem_far.1 ha⟩)
    exact_mod_cast (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) I.card)
  have h5 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ (far lam (3 / 2)).card := Nat.cast_nonneg _
  linarith

end diag

/-- **A slow step.**  A sequence that grows at most by the factor `3` in `m` steps grows at one of them at most by the factor
`1 + η`, if `m * η` is larger than `2`. -/
theorem exists_step {m : ℕ} {N : ℕ → ℝ} {η : ℝ} (hη : 0 < η) (hm : 2 < m * η) (h0 : 0 < N 0) (h : N m ≤ 3 * N 0) :
    ∃ j < m, N (j + 1) ≤ (1 + η) * N j := by
  by_contra hno
  have h1 : ∀ j ≤ m, (1 + j * η) * N 0 ≤ N j := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.cast_zero, zero_mul, add_zero, one_mul]
    | succ j ih =>
      intro hj
      have h2 : (1 + η) * N j < N (j + 1) := not_le.1 fun h3 => hno ⟨j, by omega, h3⟩
      have h3 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ 1 + η)
      have h4 : (0 : ℝ) ≤ j * η * η * N 0 := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hη.le) hη.le) h0.le
      push_cast
      linarith
  have h2 := h1 m le_rfl
  have h3 := mul_lt_mul_of_pos_right hm h0
  linarith

end

end GroupApproximation.TwoTapes.Perfect
