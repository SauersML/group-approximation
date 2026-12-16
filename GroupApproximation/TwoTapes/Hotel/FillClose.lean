import GroupApproximation.TwoTapes.Hotel.Fill

/-!
# Filling up changes little, for every `η` between `0` and `1`

This is part (ii) of the lemma "Filling up" (Lemma 6) in version 14 of the paper `notes/short-proof/lamps.tex`, with its
proof: one inner product in place of two lengths.  If the bounded list `Z` is within `η` of a full list `x`, then the
filled list `fill η Z` is within `2 √η` of `x`, with a `0` added to `x`.

* `lsq_fill_sub_le`: the square of the distance is even at most `3 η`;
* `lnorm_fill_sub_le_two_sqrt`: the statement of the paper.

`lnorm_fill_sub_le` in `Fill.lean` is the older version, with an older proof, for `η ≤ 1/4`.  Here `Z` need not be
symmetric.

`Thirteen.paperGroup_theorem_as_in_text` in `PaperWeigh.lean` uses this file.  `Thirteen.paperGroup_theorem` does
not: its proof follows version 13 of the paper.
-/

open Matrix

namespace GroupApproximation.TwoTapes.Hotel

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem lip_sub_left (A B X : ι → Mat d) : lip (A - B) X = lip A X - lip B X := by
  have e : A - B = A + (-1 : ℝ) • B := by rw [neg_smul, one_smul, sub_eq_add_neg]
  rw [e, lip_add_left, lip_smul_left]
  ring

theorem lsq_sub (A B : ι → Mat d) : lsq (A - B) = lsq A + lsq B - 2 * lip A B := by
  rw [← lip_self (A - B), lip_sub_left A B (A - B), lip_comm A (A - B), lip_comm B (A - B), lip_sub_left A B A,
    lip_sub_left A B B, lip_self A, lip_self B, lip_comm B A]
  ring

variable {η : ℝ}

/-- The square of the distance is at most `3 η`. -/
theorem lsq_fill_sub_le (h0 : 0 < η) (h1 : η ≤ 1) (hd : d ≠ 0) {x Z : ι → Mat d} (hx : Full x) (hB : Bdd Z)
    (h : lnorm (Z - x) ≤ η) : lsq (fill η Z - pad x) ≤ 3 * η := by
  obtain ⟨a1, a2, -⟩ := root_spec hB h0.le h1
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - η) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - η := by
    rw [hr]
    exact Real.sq_sqrt (sub_nonneg.2 h1)
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
  have hx1 : lsq x = 1 := by rw [← lnorm_sq, lnorm_full hd hx, one_pow]
  -- the inner product of `Z` and `x` is large, by Cauchy--Schwarz
  have h2 : 1 - η ≤ lip Z x := by
    have h3 := (le_abs_self _).trans (abs_lip_le (x - Z) x)
    rw [lip_sub_left, lip_self, hx1, lnorm_full hd hx, mul_one, lnorm_sub_rev] at h3
    linarith
  -- the new member
  have h4 : msq (root η (gramR Z)) = 1 - (1 - η) * lsq Z := by
    have e1 : ntr (1 : Mat d) = 1 := by
      rw [ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re]
      exact div_self (Nat.cast_ne_zero.2 hd)
    rw [msq_eq_ntr, a1, a2, map_sub, map_smul, e1, ← lsq_eq_gramR, smul_eq_mul]
  -- the squares add up
  have h5 : lsq (fill η Z - pad x) = lsq (r • Z - x) + msq (root η (gramR Z)) := by
    have e : fill η Z - pad x = Sum.elim (r • Z - x) fun _ => root η (gramR Z) := by
      rw [fill, pad, hr]
      funext p
      rcases p with i | i
      · rfl
      · exact sub_zero (root η (gramR Z))
    rw [e, lsq_sum, lnorm_unit_sq]
  have h6 : lsq (r • Z - x) = r ^ 2 * lsq Z + 1 - 2 * (r * lip Z x) := by
    have e : lsq (r • Z) = r ^ 2 * lsq Z := by
      rw [← lip_self (r • Z), lip_smul_left, lip_comm Z (r • Z), lip_smul_left, lip_self]
      ring
    rw [lsq_sub, e, hx1, lip_smul_left]
  have h7 : r * (1 - η) ≤ r * lip Z x := mul_le_mul_of_nonneg_left h2 hr0
  -- `(1 - η) ^ (3 / 2)` is at least `1 - 3 η / 2`
  have h8 : 0 ≤ (1 - r) ^ 2 * (1 + 2 * r) := mul_nonneg (sq_nonneg _) (by linarith)
  have h9 : (1 - r) ^ 2 * (1 + 2 * r) = 1 - 3 * r ^ 2 + 2 * (r * r ^ 2) := by ring
  rw [h9, hr2] at h8
  rw [h5, h6, h4, hr2]
  linarith

/-- **Filling up**, part (ii): if `Z` is within `η` of a full list `x`, then the filled list is within `2 √η` of `x`. -/
theorem lnorm_fill_sub_le_two_sqrt (h0 : 0 < η) (h1 : η ≤ 1) (hd : d ≠ 0) {x Z : ι → Mat d} (hx : Full x) (hB : Bdd Z)
    (h : lnorm (Z - x) ≤ η) : lnorm (fill η Z - pad x) ≤ 2 * √η := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt h0.le]
  linarith [lsq_fill_sub_le h0 h1 hd hx hB h]

end

end GroupApproximation.TwoTapes.Hotel
