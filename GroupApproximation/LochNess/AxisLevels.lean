import GroupApproximation.LochNess.Axis

/-!
# The axes of different levels are disjoint

For `1 ≤ n < m` no product of letters carries a point of `arc n 0` to a point of `arc m 0`. So the circles
of different levels are disjoint on the surface.

The piece `arc n i` lies near the point `i - n - 1 / 2`. If two pieces of the levels `n < m` lie near the
same point, then the one of level `m` is nested in the one of level `n`, or they lie next to each other.
In all other cases the bounds of `piece_bounds` are enough.
-/

namespace GroupApproximation.LochNess.PingPong

open Set

theorem inv_lt_inv_of_lt' {a b : ℝ} (ha : 0 < a) (h : a < b) : b⁻¹ < a⁻¹ := by
  apply inv_lt_of_one_lt (ha.trans h)
  have h1 := mul_lt_mul_of_pos_left h (inv_pos.2 ha)
  rwa [inv_mul_cancel₀ ha.ne'] at h1

theorem cast_sub_eq {n m : ℕ} {i j : ℤ} (h : i - n = j - m) : (i : ℝ) - n = j - m := by
  exact_mod_cast h

/-- Near the same point, the level with the smaller `w` has its left end further to the right. -/
theorem lft_lt_lft {n m : ℕ} {i j : ℤ} (h : i - n = j - m)
    (h1 : shift m - lev m j < shift n - lev n i) (h2 : shift n - lev n i < 0) :
    lft n i < lft m j := by
  have h3 := cast_sub_eq h
  have h4 := inv_lt_inv_of_lt' (a := lev n i - shift n) (b := lev m j - shift m) (by linarith)
    (by linarith)
  have e1 : (shift n - lev n i)⁻¹ = -(lev n i - shift n)⁻¹ := by rw [← inv_neg, neg_sub]
  have e2 : (shift m - lev m j)⁻¹ = -(lev m j - shift m)⁻¹ := by rw [← inv_neg, neg_sub]
  unfold lft
  rw [e1, e2]
  linarith

theorem rgt_lt_rgt {n m : ℕ} {i j : ℤ} (h : i - n = j - m)
    (h1 : 4 * n + 4 - shift n - lev n i < 4 * m + 4 - shift m - lev m j)
    (h2 : 0 < 4 * n + 4 - shift n - lev n i) : rgt m j < rgt n i := by
  have h3 := cast_sub_eq h
  have h4 := inv_lt_inv_of_lt' h2 h1
  unfold rgt
  linarith

theorem lev_le_add (n : ℕ) (i : ℤ) : lev n i ≤ 2 * i + 2 := by
  rcases le_or_gt i (n : ℤ) with h | h
  · rw [lev_low h]
    linarith
  · rw [lev_high h]

theorem lev_eq_of_sub_eq {n m : ℕ} {i j : ℤ} (h : i - n = j - m) :
    lev m j = lev n i + 2 * (m - n) := by
  have h3 := cast_sub_eq h
  rcases le_or_gt i (n : ℤ) with h1 | h1
  · rw [lev_low h1, lev_low (by omega)]
    linarith
  · rw [lev_high h1, lev_high (by omega)]
    linarith

/-- The axis of level `n` and a piece of level `m`. -/
theorem axis_piece_disjoint {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) {j : ℤ} (j1 : 1 ≤ j)
    (j2 : j ≤ 2 * m) {z : Plane} (hi : z ∈ arc n 0) (hj : z ∈ arc m j) : False := by
  have hm : 1 ≤ m := by omega
  obtain ⟨p0, p1, -⟩ := shift_spec hn
  obtain ⟨q0, q1, -⟩ := shift_spec hm
  have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a1, a2, a3, a4⟩ := axis_bounds hn
  obtain ⟨b1, b2, b3, b4⟩ := piece_bounds hm j1 j2
  have hi' : side (rgt n 0) (lft n 0) z = 0 := mem_axis_iff.1 hi
  have hj' : side (lft m j) (rgt m j) z = 0 := hj
  obtain ⟨u1, u2⟩ := side_bounds (by linarith) hi'.le
  obtain ⟨v1, v2⟩ := side_bounds (by linarith) hj'.le
  rcases lt_trichotomy (j - m) (-(n : ℤ)) with h | h | h
  · have h1 : (j : ℝ) - m + 1 ≤ -n := by exact_mod_cast h
    linarith
  · have h1 : (j : ℝ) - m = -n := by exact_mod_cast h
    have h2 : rgt m j < rgt n 0 := by
      refine rgt_lt_rgt (by omega) ?_ ?_
      · rw [lev_zero, lev_low (by omega)]
        linarith
      · rw [lev_zero]
        linarith
    linarith
  rcases lt_trichotomy (j - m) ((n : ℤ) + 1) with h' | h' | h'
  · have h1 : -(n : ℝ) + 1 ≤ j - m := by exact_mod_cast h
    have h2 : (j : ℝ) - m + 1 ≤ n + 1 := by exact_mod_cast h'
    have h3 := side_neg_of_nested (x := rgt n 0) (y := lft n 0) (by linarith) (by linarith)
      (by linarith) hj'.le
    exact h3.ne hi'
  · have h1 : (j : ℝ) - m = n + 1 := by exact_mod_cast h'
    have h2 : lft n (2 * n + 1) < lft m j := by
      refine lft_lt_lft (by omega) ?_ ?_
      · rw [lev_last, lev_high (by omega)]
        linarith
      · rw [lev_last]
        linarith
    rw [lft_last hn] at h2
    linarith
  · have h1 : (n : ℝ) + 1 + 1 ≤ j - m := by exact_mod_cast h'
    linarith

/-- Two pieces of the levels `n < m` that are not the axes. -/
theorem piece_piece_disjoint {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) {i j : ℤ} (i1 : 1 ≤ i)
    (i2 : i ≤ 2 * n) (j1 : 1 ≤ j) (j2 : j ≤ 2 * m) {z : Plane} (hi : z ∈ arc n i)
    (hj : z ∈ arc m j) : False := by
  have hm : 1 ≤ m := by omega
  obtain ⟨p0, p1, -⟩ := shift_spec hn
  obtain ⟨q0, q1, -⟩ := shift_spec hm
  have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  have i1' : (1 : ℝ) ≤ i := by exact_mod_cast i1
  have i2' : (i : ℝ) ≤ 2 * n := by exact_mod_cast i2
  obtain ⟨a1, a2, a3, a4⟩ := piece_bounds hn i1 i2
  obtain ⟨b1, b2, b3, b4⟩ := piece_bounds hm j1 j2
  have hi' : side (lft n i) (rgt n i) z = 0 := hi
  have hj' : side (lft m j) (rgt m j) z = 0 := hj
  obtain ⟨u1, u2⟩ := side_bounds (by linarith) hi'.le
  obtain ⟨v1, v2⟩ := side_bounds (by linarith) hj'.le
  have c1 := lev_ge n i
  have c2 := lev_le i2
  have d1 := lev_ge m j
  have d2 := lev_le_add m j
  rcases lt_trichotomy (j - m) (i - n) with h | h | h
  · rcases (Int.add_one_le_iff.2 h).eq_or_lt with h' | h'
    · -- the piece of level `m` is the left neighbour
      have h1 : (j : ℝ) - m + 1 = i - n := by exact_mod_cast h'
      have r := rgt_bounds (n := m) (i := j) (B := 1 / 4) (by linarith) (by linarith)
      linarith [r.2]
    · have h1 : (j : ℝ) - m + 1 + 1 ≤ i - n := by exact_mod_cast h'
      linarith
  · have h1 := lev_eq_of_sub_eq h.symm
    have h2 : lft n i < lft m j := lft_lt_lft h.symm (by linarith) (by linarith)
    have h3 : rgt m j < rgt n i := rgt_lt_rgt h.symm (by linarith) (by linarith)
    have h4 := side_neg_of_nested h2 (by linarith) h3 hj'.le
    exact h4.ne hi'
  · rcases (Int.add_one_le_iff.2 h).eq_or_lt with h' | h'
    · -- the piece of level `m` is the right neighbour
      have h1 : (i : ℝ) - n + 1 = j - m := by exact_mod_cast h'
      have l := lft_bounds (n := m) (i := j) (B := 1 / 4) (by linarith) (by linarith)
      linarith [l.1]
    · have h1 : (i : ℝ) - n + 1 + 1 ≤ j - m := by exact_mod_cast h'
      linarith

/-- The pieces of two different levels are disjoint. -/
theorem levels_disjoint {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) {i j : ℤ} (i0 : 0 ≤ i)
    (i2 : i ≤ 2 * n) (j0 : 0 ≤ j) (j2 : j ≤ 2 * m) {z : Plane} (hi : z ∈ arc n i)
    (hj : z ∈ arc m j) : False := by
  rcases j0.eq_or_lt with h | h
  · subst h
    have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    obtain ⟨-, b2, b3, -⟩ := axis_bounds (n := m) (by omega)
    have hj' : side (rgt m 0) (lft m 0) z = 0 := mem_axis_iff.1 hj
    rcases i0.eq_or_lt with h' | h'
    · subst h'
      obtain ⟨a1, a2, a3, a4⟩ := axis_bounds hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 := side_neg_of_nested (x := rgt m 0) (y := lft m 0) (by linarith) (by linarith)
        (by linarith) (mem_axis_iff.1 hi).le
      exact h1.ne hj'
    · obtain ⟨a1, a2, a3, a4⟩ := piece_bounds hn (by omega : 1 ≤ i) i2
      have i1' : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : (1 : ℤ) ≤ i)
      have i2' : (i : ℝ) ≤ 2 * n := by exact_mod_cast i2
      have hi' : side (lft n i) (rgt n i) z = 0 := hi
      have h1 := side_neg_of_nested (x := rgt m 0) (y := lft m 0) (by linarith) (by linarith)
        (by linarith) hi'.le
      exact h1.ne hj'
  · rcases i0.eq_or_lt with h' | h'
    · subst h'
      exact axis_piece_disjoint hn hnm (by omega) j2 hi hj
    · exact piece_piece_disjoint hn hnm (by omega) i2 (by omega) j2 hi hj

/-- **Circles of different levels.** No product of letters carries a point of the axis of level `n` to a
point of the axis of level `m`. -/
theorem levels_smul_ne {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) {γ : Plane ≃ₜ Plane}
    (hγ : γ ∈ Subgroup.closure (range letterMap)) {x y : Plane} (hx : x ∈ arc n 0)
    (hy : y ∈ arc m 0) : γ x ≠ y := by
  have hm : 1 ≤ m := by omega
  refine (axisTrack n hn).smul_ne (axisTrack m hm) (fun k l x hx y hy h => ?_) hγ hx hy
  have h1 := prods_smul_mem hn hx k
  have h2 := prods_smul_mem hm hy l
  have h' : (prods n k)⁻¹ • x = (prods m l)⁻¹ • y := h
  rw [h'] at h1
  exact levels_disjoint hn hnm (Int.emod_nonneg k (period_pos n).ne')
    (Int.lt_add_one_iff.1 (Int.emod_lt_of_pos k (period_pos n)))
    (Int.emod_nonneg l (period_pos m).ne')
    (Int.lt_add_one_iff.1 (Int.emod_lt_of_pos l (period_pos m))) h1 h2

end GroupApproximation.LochNess.PingPong
