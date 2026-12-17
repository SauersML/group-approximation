import GroupApproximation.TwoTapes.Crew.Rows
import GroupApproximation.TwoTapes.Silent.Litter

/-!
# Two are better than one

Two parents live in the rooms `k` and `k'`, and an opponent lives in the room `i`.  All three are drawn from copies of one full
list `X`.  A product of the parents is one generation later than both of them.  So it loses only if the opponent is later than
both parents.

* `rowGain`: what the product gains against the opponent, with a matrix `m` between the parents;
* `gain_litter`: without the lamp `m` is `1`, with the lamp it is `x`, and each of these cases has half of the weight;
* `le_rowGain_one`, `le_rowGain_lamp`: if all three are drawn from one full list, the product gains at least `1/8` without the
  lamp, by the lemma on rows of three in `Crew/Rows.lean`, and at least `0` with it;
* `exists_good_rooms`: on average over all rooms the gain is at least `1/16`.  So there are rooms `k, k'` that differ from `i`
  with a gain of at least `1/16 - 2/n`.

As the generations stop at `M`, a product can only draw against a member of the last generation.  This costs at most the
weight of the last generation.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace GroupApproximation.TwoTapes.Silent

open Labels
open Crew (sel sel_add_not sel_comp sel_congr sel_drop_first Gens row2 row3 full_two lsq_row2 half_le_two le_not_last_latest)

noncomputable section

variable {d M : ℕ} {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-! ### The later generation wins -/

theorem le_up {a b : Fin (M + 1)} (h : a ≤ b) : a ≤ up b := by
  have h1 : (a : ℕ) ≤ (b : ℕ) := h
  have h2 := a.isLt
  show (a : ℕ) ≤ min M ((b : ℕ) + 1)
  omega

theorem win_nonneg {a b : Fin (M + 1)} (h : a ≤ b) : 0 ≤ win a b := by
  unfold win
  by_cases h1 : a < b
  · rw [if_pos h1]
    exact zero_le_one
  · rw [if_neg h1, if_neg (not_lt.2 h)]

/-! ### Rows of three -/

/-- A row of three, with `m` between the first two members. -/
def row (m : Mat d) (U V W : ι → Mat d) (q : (ι × ι) × ι) : Mat d := U q.1.1 * m * V q.1.2 * W q.2

/-- What the product of the first two members gains against the last one. -/
def rowGain (l : ι → Fin (M + 1)) (m : Mat d) (U V W : ι → Mat d) : ℝ :=
  ∑ q : (ι × ι) × ι, win (l q.2) (up (max (l q.1.1) (l q.1.2))) * msq (row m U V W q)

/-- The product wins if one parent is at least as late as the opponent, except against the last generation. -/
theorem le_rowGain (l : ι → Fin (M + 1)) {P : (ι × ι) × ι → Prop} (hP : ∀ q, P q → l q.2 ≤ max (l q.1.1) (l q.1.2))
    (m : Mat d) (U V W : ι → Mat d) :
    sel P (row m U V W) - sel (fun q => ¬ P q) (row m U V W) - sel (fun q => l q.2 = Fin.last M) (row m U V W)
      ≤ rowGain l m U V W := by
  unfold sel rowGain
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h0 := msq_nonneg (row m U V W q)
  have h1 := mul_le_mul_of_nonneg_right (abs_le.1 (abs_win_le (l q.2) (up (max (l q.1.1) (l q.1.2))))).1 h0
  by_cases h : P q
  · rw [if_pos h, if_neg (not_not.2 h)]
    have h2 := mul_nonneg (win_nonneg (le_up (hP q h))) h0
    by_cases h3 : l q.2 = Fin.last M
    · rw [if_pos h3]
      linarith
    · have h4 : win (l q.2) (up (max (l q.1.1) (l q.1.2))) = 1 := if_pos (lt_up (hP q h) h3)
      rw [if_neg h3, h4]
      linarith
  · rw [if_neg h, if_pos h]
    by_cases h3 : l q.2 = Fin.last M
    · rw [if_pos h3]
      linarith
    · rw [if_neg h3]
      linarith

/-- The first member of a row and a unitary matrix may be left out. -/
theorem sel_row {U : ι → Mat d} (hU : gramR U = 1) (V W : ι → Mat d) (u : UMat d) (P : ι × ι → Prop) :
    sel (fun q : (ι × ι) × ι => P (q.1.2, q.2)) (row (u : Mat d) U V W) = sel P (lmul V W) := by
  have h1 : sel (fun q : (ι × ι) × ι => P (q.1.2, q.2)) (row (u : Mat d) U V W)
      = sel (fun q : ι × (ι × ι) => P q.2) (fun q => U q.1 * ((u : Mat d) * lmul V W q.2)) := by
    rw [← sel_comp (Equiv.prodAssoc ι ι ι) (fun q : ι × (ι × ι) => P q.2)
      (fun q => U q.1 * ((u : Mat d) * lmul V W q.2))]
    refine sel_congr (fun q => Iff.rfl) fun q => ?_
    show msq (U q.1.1 * (u : Mat d) * V q.1.2 * W q.2) = msq (U q.1.1 * ((u : Mat d) * (V q.1.2 * W q.2)))
    simp only [Matrix.mul_assoc]
  rw [h1, sel_drop_first hU P (fun k => (u : Mat d) * lmul V W k)]
  exact sel_congr (fun _ => Iff.rfl) fun k => msq_unitary_mul u _

theorem sel_true (A : κ → Mat d) : sel (fun _ => True) A = lsq A := by
  unfold sel lsq
  exact Finset.sum_congr rfl fun _ _ => if_pos trivial

theorem lsq_row (hd : 0 < d) {U V W : ι → Mat d} (hU : gramR U = 1) (hV : Full V) (hW : Full W) (u : UMat d) :
    lsq (row (u : Mat d) U V W) = 1 := by
  calc lsq (row (u : Mat d) U V W) = sel (fun _ => True) (row (u : Mat d) U V W) := (sel_true _).symm
    _ = sel (fun _ => True) (lmul V W) := sel_row hU V W u fun _ => True
    _ = lsq (lmul V W) := sel_true _
    _ = 1 := lsq_full hd (hV.lmul hW)

theorem rowGain_le (hd : 0 < d) (l : ι → Fin (M + 1)) {U V W : ι → Mat d} (hU : gramR U = 1) (hV : Full V) (hW : Full W)
    (u : UMat d) : rowGain l (u : Mat d) U V W ≤ 1 := by
  refine le_of_le_of_eq ?_ (lsq_row hd hU hV hW u)
  unfold rowGain lsq
  exact Finset.sum_le_sum fun q _ => mul_le_of_le_one_left (msq_nonneg _) (abs_le.1 (abs_win_le _ _)).2

/-- If `P` has the weight `t`, then the product gains at least `t - (1 - t)`, up to the weight of the last generation. -/
theorem le_rowGain_of_sel (hd : 0 < d) {Y : ι → Mat d} (hY : Full Y) (l : ι → Fin (M + 1)) (u : UMat d)
    {P : (ι × ι) × ι → Prop} (hP : ∀ q, P q → l q.2 ≤ max (l q.1.1) (l q.1.2)) {t : ℝ}
    (ht : t ≤ sel P (row (u : Mat d) Y Y Y)) :
    2 * t - 1 - sel (fun j => l j = Fin.last M) Y ≤ rowGain l (u : Mat d) Y Y Y := by
  have h1 := le_rowGain l hP (u : Mat d) Y Y Y
  have h2 := sel_add_not P (row (u : Mat d) Y Y Y)
  rw [lsq_row hd hY.1 hY hY u] at h2
  have h3 : sel (fun q : (ι × ι) × ι => l q.2 = Fin.last M) (row (u : Mat d) Y Y Y) = sel (fun j => l j = Fin.last M) Y :=
    (sel_row hY.1 Y Y u fun q => l q.2 = Fin.last M).trans (sel_drop_first hY.1 (fun j => l j = Fin.last M) Y)
  rw [h3] at h1
  linarith

section OneList

variable {Y : ι → Mat d} {l : ι → Fin (M + 1)} {e : ι ≃ ι}

/-- The matrix `1` at the end of a row changes nothing. -/
theorem one_spec (hd : 0 < d) (hY : Gens Y l e) :
    msq (1 : Mat d) = 1 ∧ mnorm (1 : Mat d) ≤ 1 ∧ lnorm (Crew.comm (1 : Mat d) Y) ≤ 0 := by
  have e2 : row2 Y 1 = lmul Y Y := funext fun q => Matrix.mul_one _
  have h1 : msq (1 : Mat d) = 1 := by
    have h := lsq_row2 (m := 1) hY
    rw [e2, lsq_full hd (full_two hY)] at h
    exact h.symm
  refine ⟨h1, ?_, ?_⟩
  · rw [mnorm, h1, Real.sqrt_one]
  · have e3 : Crew.comm (1 : Mat d) Y = 0 := funext fun k => by
      show Y k * 1 - 1 * Y k = 0
      rw [Matrix.mul_one, Matrix.one_mul, sub_self]
    rw [e3, lnorm_zero]

/-- **Without the lamp** the product gains at least `1/8`: in a row of three, the last member is later than both others with
probability at most `7/16`. -/
theorem le_rowGain_one (hd : 0 < d) (hY : Gens Y l e) :
    1 / 8 - sel (fun j => l j = Fin.last M) Y ≤ rowGain l ((1 : UMat d) : Mat d) Y Y Y := by
  obtain ⟨h1, h2, h3⟩ := one_spec hd hY
  have h4 := le_not_last_latest hY conjTranspose_one h2 h3
  have h5 : sel (fun q : (ι × ι) × ι => ¬ (l q.1.1 < l q.2 ∧ l q.1.2 < l q.2)) (row3 Y 1)
      = sel (fun q : (ι × ι) × ι => ¬ (l q.1.1 < l q.2 ∧ l q.1.2 < l q.2)) (row ((1 : UMat d) : Mat d) Y Y Y) :=
    sel_congr (fun _ => Iff.rfl) fun q => by
      show msq (Y q.1.1 * Y q.1.2 * Y q.2 * 1) = msq (Y q.1.1 * 1 * Y q.1.2 * Y q.2)
      rw [Matrix.mul_one, Matrix.mul_one]
  rw [h1, h5] at h4
  have h6 := le_rowGain_of_sel hd hY.full l 1 (P := fun q => ¬ (l q.1.1 < l q.2 ∧ l q.1.2 < l q.2)) (t := 9 / 16)
    (fun q hq => by
      rcases not_and_or.1 hq with h | h
      · exact (not_lt.1 h).trans (le_max_left _ _)
      · exact (not_lt.1 h).trans (le_max_right _ _)) (by linarith)
  linarith

/-- **With the lamp** already the second parent makes the game fair. -/
theorem le_rowGain_lamp (hd : 0 < d) (hY : Gens Y l e) (x : UMat d) :
    -sel (fun j => l j = Fin.last M) Y ≤ rowGain l (x : Mat d) Y Y Y := by
  obtain ⟨h1, h2, h3⟩ := one_spec hd hY
  have h4 := half_le_two hY conjTranspose_one h2 h3
  have e2 : row2 Y 1 = lmul Y Y := funext fun q => Matrix.mul_one _
  rw [h1, e2] at h4
  have h5 : sel (fun q : (ι × ι) × ι => l q.2 ≤ l q.1.2) (row (x : Mat d) Y Y Y)
      = sel (fun q : ι × ι => l q.2 ≤ l q.1) (lmul Y Y) := sel_row hY.full.1 Y Y x fun q => l q.2 ≤ l q.1
  have h6 := le_rowGain_of_sel hd hY.full l x (P := fun q => l q.2 ≤ l q.1.2) (t := 1 / 2)
    (fun q hq => hq.trans (le_max_right _ _)) (by
      rw [h5]
      linarith)
  linarith

end OneList

/-! ### The litter -/

/-- **The four sorts of products:** both orders, without and with the lamp. -/
theorem gain_litter (l : ι → Fin (M + 1)) (x : UMat d) (A B W : ι → Mat d) :
    gain l W (litterGen l) (litter x A B) = 1 / 4 * (rowGain l ((1 : UMat d) : Mat d) A B W
      + rowGain l ((1 : UMat d) : Mat d) B A W + rowGain l (x : Mat d) A B W + rowGain l (x : Mat d) B A W) := by
  have key : ∀ (m : Mat d) (U V : ι → Mat d) (H : ι × ι → Mat d), (∀ p, H p = (1 / 2 : ℝ) • (U p.1 * m * V p.2)) →
      ∑ p : ι × ι, ∑ i, win (l i) (up (max (l p.1) (l p.2))) * msq (H p * W i) = 1 / 4 * rowGain l m U V W := by
    intro m U V H hH
    have e : rowGain l m U V W = ∑ p : ι × ι, ∑ i, win (l i) (up (max (l p.1) (l p.2)))
        * msq (U p.1 * m * V p.2 * W i) := Fintype.sum_prod_type _
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH, Matrix.smul_mul, msq_real_smul]
    ring
  have k1 : ∑ p : ι × ι, ∑ i, win (l i) (litterGen l (false, false, p)) * msq (litter x A B (false, false, p) * W i)
      = 1 / 4 * rowGain l ((1 : UMat d) : Mat d) A B W :=
    key _ A B (fun p => litter x A B (false, false, p)) fun p => by
      show (1 / 2 : ℝ) • (A p.1 * B p.2) = (1 / 2 : ℝ) • (A p.1 * 1 * B p.2)
      rw [Matrix.mul_one]
  have k2 : ∑ p : ι × ι, ∑ i, win (l i) (litterGen l (false, true, p)) * msq (litter x A B (false, true, p) * W i)
      = 1 / 4 * rowGain l ((1 : UMat d) : Mat d) B A W :=
    key _ B A (fun p => litter x A B (false, true, p)) fun p => by
      show (1 / 2 : ℝ) • (B p.1 * A p.2) = (1 / 2 : ℝ) • (B p.1 * 1 * A p.2)
      rw [Matrix.mul_one]
  have k3 : ∑ p : ι × ι, ∑ i, win (l i) (litterGen l (true, false, p)) * msq (litter x A B (true, false, p) * W i)
      = 1 / 4 * rowGain l (x : Mat d) A B W := key _ A B (fun p => litter x A B (true, false, p)) fun _ => rfl
  have k4 : ∑ p : ι × ι, ∑ i, win (l i) (litterGen l (true, true, p)) * msq (litter x A B (true, true, p) * W i)
      = 1 / 4 * rowGain l (x : Mat d) B A W := key _ B A (fun p => litter x A B (true, true, p)) fun _ => rfl
  have h1 : gain l W (litterGen l) (litter x A B) = ∑ θ : Bool, ∑ o : Bool, ∑ p : ι × ι, ∑ i,
      win (l i) (litterGen l (θ, o, p)) * msq (litter x A B (θ, o, p) * W i) := by
    rw [gain, Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun θ _ => Fintype.sum_prod_type _
  rw [h1]
  simp only [Fintype.sum_bool]
  rw [k1, k2, k3, k4]
  ring

theorem gain_litter_le (hd : 0 < d) (l : ι → Fin (M + 1)) (x : UMat d) {A B W : ι → Mat d} (hA : Full A) (hB : Full B)
    (hW : Full W) : gain l W (litterGen l) (litter x A B) ≤ 1 := by
  rw [gain_litter]
  have h1 := rowGain_le hd l hA.1 hB hW 1
  have h2 := rowGain_le hd l hB.1 hA hW 1
  have h3 := rowGain_le hd l hA.1 hB hW x
  have h4 := rowGain_le hd l hB.1 hA hW x
  linarith

/-! ### Rooms by lot -/

/-- Three members of the mixture are three rooms and three members of the lists. -/
def sortRooms (τ ι : Type*) : ((τ × ι) × (τ × ι)) × (τ × ι) ≃ τ × (τ × (τ × ((ι × ι) × ι))) where
  toFun q := (q.2.1, (q.1.1.1, (q.1.2.1, ((q.1.1.2, q.1.2.2), q.2.2))))
  invFun z := (((z.2.1, z.2.2.2.1.1), (z.2.2.1, z.2.2.2.1.2)), (z.1, z.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_mul_sq [Nonempty τ] : (Fintype.card τ : ℝ) * (√(Fintype.card τ : ℝ))⁻¹ ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The sum over all rooms is the gain in the mixture of all lists. -/
theorem sum_rowGain [Nonempty τ] (l : ι → Fin (M + 1)) (m : Mat d) (X : τ → ι → Mat d) :
    ∑ i, ∑ k, ∑ k', rowGain l m (X k) (X k') (X i)
      = (Fintype.card τ : ℝ) ^ 3 * rowGain (fun p : τ × ι => l p.2) m (lavg X) (lavg X) (lavg X) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (√(Fintype.card τ : ℝ))⁻¹ := ⟨_, rfl⟩
  have h1 : (Fintype.card τ : ℝ) * c ^ 2 = 1 := by
    rw [hc]
    exact card_mul_sq
  have h2 : ∀ p, lavg X p = c • X p.1 p.2 := fun p => by
    rw [hc]
    rfl
  have h3 : ∀ q : ((τ × ι) × (τ × ι)) × (τ × ι), (Fintype.card τ : ℝ) ^ 3 * msq (row m (lavg X) (lavg X) (lavg X) q)
      = msq (row m (X q.1.1.1) (X q.1.2.1) (X q.2.1) ((q.1.1.2, q.1.2.2), q.2.2)) := fun q => by
    obtain ⟨R, hR⟩ : ∃ R, R = row m (X q.1.1.1) (X q.1.2.1) (X q.2.1) ((q.1.1.2, q.1.2.2), q.2.2) := ⟨_, rfl⟩
    have e : row m (lavg X) (lavg X) (lavg X) q = c • c • c • R := by
      rw [hR]
      show lavg X q.1.1 * m * lavg X q.1.2 * lavg X q.2
        = c • c • c • (X q.1.1.1 q.1.1.2 * m * X q.1.2.1 q.1.2.2 * X q.2.1 q.2.2)
      rw [h2, h2, h2]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [e, ← hR, msq_real_smul, msq_real_smul, msq_real_smul]
    linear_combination (msq R * (1 + Fintype.card τ * c ^ 2 + (Fintype.card τ * c ^ 2) ^ 2)) * h1
  calc ∑ i, ∑ k, ∑ k', rowGain l m (X k) (X k') (X i)
      = ∑ z : τ × (τ × (τ × ((ι × ι) × ι))), win (l z.2.2.2.2) (up (max (l z.2.2.2.1.1) (l z.2.2.2.1.2)))
          * msq (row m (X z.2.1) (X z.2.2.1) (X z.1) z.2.2.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun k _ => Eq.symm (Fintype.sum_prod_type _)
    _ = ∑ q : ((τ × ι) × (τ × ι)) × (τ × ι), win (l q.2.2) (up (max (l q.1.1.2) (l q.1.2.2)))
          * msq (row m (X q.1.1.1) (X q.1.2.1) (X q.2.1) ((q.1.1.2, q.1.2.2), q.2.2)) :=
        (Equiv.sum_comp (sortRooms τ ι) fun z => win (l z.2.2.2.2) (up (max (l z.2.2.2.1.1) (l z.2.2.2.1.2)))
          * msq (row m (X z.2.1) (X z.2.2.1) (X z.1) z.2.2.2)).symm
    _ = (Fintype.card τ : ℝ) ^ 3 * rowGain (fun p : τ × ι => l p.2) m (lavg X) (lavg X) (lavg X) := by
        rw [rowGain, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => Eq.trans ?_ (mul_left_comm _ _ _)
        exact congrArg (fun y => win (l q.2.2) (up (max (l q.1.1.2) (l q.1.2.2))) * y) (h3 q).symm

theorem sel_of_msq {A B : κ → Mat d} {c : ℝ} (h : ∀ k, msq (A k) = c * msq (B k)) (P : κ → Prop) :
    sel P A = c * sel P B := by
  unfold sel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · rw [if_pos hP, if_pos hP, h k]
  · rw [if_neg hP, if_neg hP, mul_zero]

section Rooms

variable [Nonempty τ] {X : ι → Mat d} {l : ι → Fin (M + 1)} {e : ι ≃ ι}

/-- In the mixture of all copies, each part has the same weight as in the list itself. -/
theorem sel_lavg (r : τ → UMat d) (X : ι → Mat d) (P : ι → Prop) :
    sel (fun p : τ × ι => P p.2) (lavg fun i => lconj (r i) X) = sel P X := by
  have h1 : ∀ i j, msq (lavg (fun i => lconj (r i) X) (i, j)) = (√(Fintype.card τ : ℝ))⁻¹ ^ 2 * msq (X j) := fun i j => by
    show msq ((√(Fintype.card τ : ℝ))⁻¹ • ((r i : Mat d) * X j * (r i : Mat d)ᴴ)) = _
    rw [msq_real_smul, msq_conj]
  calc sel (fun p : τ × ι => P p.2) (lavg fun i => lconj (r i) X)
      = ∑ i : τ, sel P (fun j => lavg (fun i => lconj (r i) X) (i, j)) := Fintype.sum_prod_type _
    _ = ∑ _i : τ, (√(Fintype.card τ : ℝ))⁻¹ ^ 2 * sel P X := Finset.sum_congr rfl fun i _ => sel_of_msq (h1 i) P
    _ = sel P X := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, card_mul_sq, one_mul]

theorem gens_lavg (hX : Full X) (he : ∀ i, X (e i) = (X i)ᴴ) (hl : ∀ i, l (e i) = l i) (r : τ → UMat d) :
    Gens (lavg fun i => lconj (r i) X) (fun p : τ × ι => l p.2) (Equiv.prodCongrRight fun _ => e) where
  full := Full.lavg fun i => hX.lconj (r i)
  star p := by
    show (√(Fintype.card τ : ℝ))⁻¹ • ((r p.1 : Mat d) * X (e p.2) * (r p.1 : Mat d)ᴴ)
      = ((√(Fintype.card τ : ℝ))⁻¹ • ((r p.1 : Mat d) * X p.2 * (r p.1 : Mat d)ᴴ))ᴴ
    rw [he, conjTranspose_smul, star_trivial, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  lab p := hl p.2

/-- **On average over all rooms** the products gain at least `1/16`, up to the weight of the last generation. -/
theorem le_sum_gain (hd : 0 < d) (hX : Full X) (he : ∀ i, X (e i) = (X i)ᴴ) (hl : ∀ i, l (e i) = l i) (r : τ → UMat d)
    (x : UMat d) : (Fintype.card τ : ℝ) ^ 3 * (1 / 16 - sel (fun j => l j = Fin.last M) X)
      ≤ ∑ i, ∑ k, ∑ k', gain l (lconj (r i) X) (litterGen l) (litter x (lconj (r k) X) (lconj (r k') X)) := by
  have hY := gens_lavg hX he hl r
  have h1 := le_rowGain_one hd hY
  have h2 := le_rowGain_lamp hd hY x
  have h0 : sel (fun p : τ × ι => l p.2 = Fin.last M) (lavg fun i => lconj (r i) X) = sel (fun j => l j = Fin.last M) X :=
    sel_lavg r X fun j => l j = Fin.last M
  rw [h0] at h1 h2
  have h3 : ∀ m : Mat d, ∑ i, ∑ k, ∑ k', rowGain l m (lconj (r k') X) (lconj (r k) X) (lconj (r i) X)
      = ∑ i, ∑ k, ∑ k', rowGain l m (lconj (r k) X) (lconj (r k') X) (lconj (r i) X) := fun m =>
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h4 : ∀ m : Mat d, ∑ i, ∑ k, ∑ k', rowGain l m (lconj (r k) X) (lconj (r k') X) (lconj (r i) X)
      = (Fintype.card τ : ℝ) ^ 3 * rowGain (fun p : τ × ι => l p.2) m (lavg fun i => lconj (r i) X)
        (lavg fun i => lconj (r i) X) (lavg fun i => lconj (r i) X) := fun m => sum_rowGain l m fun i => lconj (r i) X
  simp only [gain_litter, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h3, h3, h4, h4]
  have h5 : (0 : ℝ) ≤ (Fintype.card τ : ℝ) ^ 3 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h1 h5
  have h7 := mul_le_mul_of_nonneg_left h2 h5
  linarith

end Rooms

/-- **Two are better than one.**  There are rooms `k` and `k'` for the parents, both different from the room `i` of the opponent,
such that the products gain at least `1/16 - 2/n`, up to the weight of the last generation. -/
theorem exists_good_rooms {n : ℕ} (hd : 0 < d) (hn : 0 < n) {X : ι → Mat d} {l : ι → Fin (M + 1)} {e : ι ≃ ι} (hX : Full X)
    (he : ∀ i, X (e i) = (X i)ᴴ) (hl : ∀ i, l (e i) = l i) (r : Fin n → UMat d) (x : UMat d)
    (hw : 0 ≤ 1 / 16 - 2 / n - ∑ j, (if l j = Fin.last M then msq (X j) else 0)) :
    ∃ i k k' : Fin n, k ≠ i ∧ k' ≠ i ∧ 1 / 16 - 2 / n - ∑ j, (if l j = Fin.last M then msq (X j) else 0)
      ≤ gain l (lconj (r i) X) (litterGen l) (litter x (lconj (r k) X) (lconj (r k') X)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin n → Fin n → Fin n → ℝ, ∀ i k k', W i k k'
      = gain l (lconj (r i) X) (litterGen l) (litter x (lconj (r k) X) (lconj (r k') X)) := ⟨_, fun _ _ _ => rfl⟩
  have hlate : sel (fun j => l j = Fin.last M) X = ∑ j, (if l j = Fin.last M then msq (X j) else 0) := by
    unfold sel
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : l j = Fin.last M
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have h1 := le_sum_gain hd hX he hl r x
  rw [hlate, Fintype.card_fin] at h1
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ j, (if l j = Fin.last M then msq (X j) else 0) := ⟨_, rfl⟩
  rw [← hb] at h1 hw
  rw [← hb]
  obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = 1 / 16 - 2 / n - b := ⟨_, rfl⟩
  rw [← hw'] at hw
  rw [← hw']
  simp only [← hW] at h1 ⊢
  by_contra hcon
  have h2 : ∀ i k k', k ≠ i → k' ≠ i → W i k k' < w := fun i k k' h h' => not_le.1 fun h3 => hcon ⟨i, k, k', h, h', h3⟩
  have h3 : ∀ i k k', W i k k' ≤ 1 := fun i k k' => by
    rw [hW]
    exact gain_litter_le hd l x (hX.lconj _) (hX.lconj _) (hX.lconj _)
  have h4 : ∀ i k k', W i k k' ≤ w + (if k = i then (1 : ℝ) else 0) + (if k' = i then (1 : ℝ) else 0) := fun i k k' => by
    have h5 := h3 i k k'
    by_cases h : k = i
    · have h6 : (0 : ℝ) ≤ if k' = i then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      rw [if_pos h]
      linarith
    · rw [if_neg h]
      by_cases h' : k' = i
      · rw [if_pos h']
        linarith
      · rw [if_neg h']
        linarith [h2 i k k' h h']
  -- If all three rooms are the same, the bound is not reached.
  have h5 : ∑ i, ∑ k, ∑ k', W i k k'
      < ∑ i : Fin n, ∑ k : Fin n, ∑ k' : Fin n, (w + (if k = i then (1 : ℝ) else 0) + (if k' = i then (1 : ℝ) else 0)) := by
    obtain ⟨i₀⟩ : Nonempty (Fin n) := inferInstance
    have h6 : W i₀ i₀ i₀ < w + (if i₀ = i₀ then (1 : ℝ) else 0) + (if i₀ = i₀ then (1 : ℝ) else 0) := by
      rw [if_pos (Eq.refl i₀)]
      linarith [h3 i₀ i₀ i₀]
    exact Finset.sum_lt_sum
      (fun i _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => h4 i k k')
      ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum fun k' _ => h4 i₀ k k')
        ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun k' _ => h4 i₀ i₀ k') ⟨i₀, Finset.mem_univ _, h6⟩⟩⟩
  have h6 : ∀ (i : Fin n) (c : ℝ), ∑ k : Fin n, (c + if k = i then (1 : ℝ) else 0) = n * c + 1 := fun i c => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i)]
  have h7 : ∑ i : Fin n, ∑ k : Fin n, ∑ k' : Fin n, (w + (if k = i then (1 : ℝ) else 0) + (if k' = i then (1 : ℝ) else 0))
      = (n : ℝ) ^ 3 * w + 2 * (n : ℝ) ^ 2 := by
    have h8 : ∀ i : Fin n, ∑ k : Fin n, ∑ k' : Fin n,
        (w + (if k = i then (1 : ℝ) else 0) + (if k' = i then (1 : ℝ) else 0)) = n * (n * w + 1) + n := fun i => by
      calc _ = ∑ k : Fin n, ((n : ℝ) * (w + if k = i then (1 : ℝ) else 0) + 1) := Finset.sum_congr rfl fun k _ => h6 i _
        _ = n * (n * w + 1) + n := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, h6 i w, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    calc _ = ∑ _i : Fin n, ((n : ℝ) * (n * w + 1) + n) := Finset.sum_congr rfl fun i _ => h8 i
      _ = (n : ℝ) ^ 3 * w + 2 * (n : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h8 : (n : ℝ) ^ 3 * (2 / n) = 2 * (n : ℝ) ^ 2 := by
    calc (n : ℝ) ^ 3 * (2 / n) = 2 * (n : ℝ) ^ 2 * (n / n) := by ring
      _ = 2 * (n : ℝ) ^ 2 := by rw [div_self hn', mul_one]
  have h9 : (n : ℝ) ^ 3 * w + 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 * (1 / 16 - b) := by
    rw [hw', ← h8]
    ring
  linarith

end

end GroupApproximation.TwoTapes.Silent
