import Mathlib

/-!
# Two arcs in a rectangle

Let `s' ≤ s` be functions on the interval `[-W, W]`, and consider the points `(τ, ω)` with `|ω| ≤ W` and
`s' ω ≤ τ ≤ s ω`. The boundary of this set consists of two arcs with the same ends `(s' (-W), -W)` and `(s W, W)`:

* the first arc runs along `τ = s' ω` and then along `ω = W` (`OnArc s' s W`);
* the second one runs along `ω = -W` and then along `τ = s ω`. The map `(τ, ω) ↦ (-τ, -ω)` turns it into an arc of
  the first kind, for the functions `arcOpp s` and `arcOpp s'`.

Both are parametrised by their length, where `τ` is measured by its size and `ω` by `e` times its size. The points
with the same parameter `t` in `[0, 1]` have almost the same `τ` (`arc_err`). They are equal if `s' = s`
(`arcsMeet_of_eq`), and at the points with `ω = W` or `ω = -W` that lie on both arcs (`arcsMeet_of_end`).

All formulas make sense for `W = 0` and for `s' = s`, where the arcs degenerate, and they are continuous there
(`continuous_circleArc`).
-/

namespace SmoothCAT

/-- The coordinate `ω` of the point of the first arc after the length `r`. -/
noncomputable def arcH (W e r : ℝ) : ℝ := min (-W + r / e) W

/-- The coordinate `τ` of the point of the first arc after the length `r`. -/
noncomputable def arcT (s' : ℝ → ℝ) (W e r : ℝ) : ℝ := s' (arcH W e r) + max (r - 2 * e * W) 0

/-- The length of the first arc. -/
def arcLen (s' s : ℝ → ℝ) (W e : ℝ) : ℝ := 2 * e * W + (s W - s' W)

/-- The function with the opposite graph. -/
def arcOpp (s : ℝ → ℝ) (ω : ℝ) : ℝ := -s (-ω)

/-- The points of the first arc. -/
def OnArc (s' s : ℝ → ℝ) (W τ ω : ℝ) : Prop := |ω| ≤ W ∧ (τ = s' ω ∨ (ω = W ∧ s' W ≤ τ ∧ τ ≤ s W))

/-- The points of the two arcs with the parameter `t` are equal. -/
def ArcsMeet (s' s : ℝ → ℝ) (W e t : ℝ) : Prop :=
  arcH W e (t * arcLen s' s W e) = -arcH W e ((1 - t) * arcLen (arcOpp s) (arcOpp s') W e) ∧
    arcT s' W e (t * arcLen s' s W e) = -arcT (arcOpp s) W e ((1 - t) * arcLen (arcOpp s) (arcOpp s') W e)

variable {W e r t t' m τ ω : ℝ} {s s' : ℝ → ℝ}

theorem arcOpp_arcOpp (s : ℝ → ℝ) : arcOpp (arcOpp s) = s := by
  funext ω
  unfold arcOpp
  rw [neg_neg, neg_neg]

theorem ArcsMeet.symm (h : ArcsMeet (arcOpp s) (arcOpp s') W e (1 - t)) : ArcsMeet s' s W e t := by
  obtain ⟨h1, h2⟩ := h
  rw [arcOpp_arcOpp, arcOpp_arcOpp, sub_sub_cancel] at h1 h2
  exact ⟨by rw [h1, neg_neg], by rw [h2, neg_neg]⟩

/-! ### One arc -/

theorem arcH_low (e0 : 0 < e) (h : r ≤ 2 * e * W) : arcH W e r = -W + r / e := by
  have k : r / e ≤ 2 * W := (div_le_iff₀ e0).2 (by linarith only [h])
  unfold arcH
  exact min_eq_left (by linarith only [k])

theorem arcH_high (e0 : 0 < e) (h : 2 * e * W ≤ r) : arcH W e r = W := by
  have k : 2 * W ≤ r / e := (le_div_iff₀ e0).2 (by linarith only [h])
  unfold arcH
  exact min_eq_right (by linarith only [k])

theorem arcT_low (h : r ≤ 2 * e * W) : arcT s' W e r = s' (arcH W e r) := by
  unfold arcT
  rw [max_eq_right (by linarith only [h]), add_zero]

theorem arcT_high (e0 : 0 < e) (h : 2 * e * W ≤ r) : arcT s' W e r = s' W + (r - 2 * e * W) := by
  unfold arcT
  rw [arcH_high e0 h, max_eq_left (by linarith only [h])]

/-- The length is determined by the point. -/
theorem arc_inv (e0 : 0 < e) : e * (arcH W e r + W) + (arcT s' W e r - s' (arcH W e r)) = r := by
  rcases le_total r (2 * e * W) with h | h
  · have k : r / e * e = r := div_mul_cancel₀ r e0.ne'
    rw [arcT_low h, arcH_low e0 h]
    linear_combination k
  · rw [arcT_high e0 h, arcH_high e0 h]
    ring

theorem arcH_abs (e0 : 0 < e) (W0 : 0 ≤ W) (r0 : 0 ≤ r) : |arcH W e r| ≤ W := by
  have k := div_nonneg r0 e0.le
  exact abs_le.2 ⟨le_min (by linarith only [k]) (by linarith only [W0]), min_le_right _ _⟩

theorem arcLen_nonneg (e0 : 0 < e) (W0 : 0 ≤ W) (le : s' W ≤ s W) : 0 ≤ arcLen s' s W e := by
  have k := mul_nonneg e0.le W0
  unfold arcLen
  linarith only [k, le]

theorem onArc_pos (e0 : 0 < e) (W0 : 0 ≤ W) (le : s' W ≤ s W) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    OnArc s' s W (arcT s' W e (t * arcLen s' s W e)) (arcH W e (t * arcLen s' s W e)) := by
  have L0 := arcLen_nonneg e0 W0 le
  have r0 := mul_nonneg t0 L0
  have r1 := mul_le_of_le_one_left L0 t1
  obtain ⟨r, hr⟩ : ∃ r, r = t * arcLen s' s W e := ⟨_, rfl⟩
  rw [← hr] at r0 r1 ⊢
  refine ⟨arcH_abs e0 W0 r0, ?_⟩
  rcases le_total r (2 * e * W) with k | k
  · exact Or.inl (arcT_low k)
  · refine Or.inr ⟨arcH_high e0 k, ?_⟩
    rw [arcT_high e0 k]
    unfold arcLen at r1
    exact ⟨by linarith only [k], by linarith only [r1]⟩

theorem exists_frac {L : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ L) : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ t * L = r := by
  rcases (r0.trans r1).eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; exact le_antisymm r0 (by rw [h]; exact r1)⟩
  · exact ⟨r / L, div_nonneg r0 h.le, (div_le_one h).2 r1, div_mul_cancel₀ r h.ne'⟩

theorem arc_surj (e0 : 0 < e) (W0 : 0 ≤ W) (le : s' W ≤ s W) (h : OnArc s' s W τ ω) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ arcT s' W e (t * arcLen s' s W e) = τ ∧ arcH W e (t * arcLen s' s W e) = ω := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  have p1 := mul_le_mul_of_nonneg_left h3 e0.le
  have p2 := mul_le_mul_of_nonneg_left h4 e0.le
  have p3 := mul_nonneg e0.le W0
  have key : ∃ r, 0 ≤ r ∧ r ≤ arcLen s' s W e ∧ arcT s' W e r = τ ∧ arcH W e r = ω := by
    rcases h2 with h5 | ⟨h5, h6, h7⟩
    · have k : e * (ω + W) ≤ 2 * e * W := by linarith only [p2]
      have H : arcH W e (e * (ω + W)) = ω := by
        rw [arcH_low e0 k, mul_div_cancel_left₀ _ e0.ne']
        ring
      refine ⟨e * (ω + W), by linarith only [p1], ?_, ?_, H⟩
      · unfold arcLen
        linarith only [k, le]
      · rw [arcT_low k, H]
        exact h5.symm
    · have k : 2 * e * W ≤ 2 * e * W + (τ - s' W) := by linarith only [h6]
      refine ⟨2 * e * W + (τ - s' W), by linarith only [k, p3], ?_, ?_, ?_⟩
      · unfold arcLen
        linarith only [h7]
      · rw [arcT_high e0 k]
        ring
      · rw [arcH_high e0 k]
        exact h5.symm
  obtain ⟨r, r0, r1, k1, k2⟩ := key
  obtain ⟨t, t0, t1, ht⟩ := exists_frac r0 r1
  exact ⟨t, t0, t1, by rw [ht]; exact k1, by rw [ht]; exact k2⟩

/-- If a point has the same length on the first arc for two parameters, then also on the second arc. -/
theorem arc_ker (e0 : 0 < e) (W0 : 0 ≤ W) (le : s' W ≤ s W) (h : t * arcLen s' s W e = t' * arcLen s' s W e) :
    (1 - t) * arcLen (arcOpp s) (arcOpp s') W e = (1 - t') * arcLen (arcOpp s) (arcOpp s') W e := by
  by_cases k : arcLen s' s W e = 0
  · have k0 := k
    unfold arcLen at k0
    have p := mul_nonneg e0.le W0
    have k1 : e * W = 0 := le_antisymm (by linarith only [k0, le]) p
    have k2 : W = 0 := (mul_eq_zero.1 k1).resolve_left e0.ne'
    have k3 : arcLen (arcOpp s) (arcOpp s') W e = 0 := by
      unfold arcLen arcOpp
      rw [k2] at k0 ⊢
      rw [neg_zero]
      linear_combination k0
    rw [k3, mul_zero, mul_zero]
  · rw [mul_right_cancel₀ k h]

/-! ### Both arcs -/

/-- The points of the two arcs with the parameter `t` have almost the same coordinate `τ`. -/
theorem arc_err (e0 : 0 < e) (W0 : 0 ≤ W) (t0 : 0 ≤ t) (t1 : t ≤ 1) (m0 : 0 ≤ m) (le : s' W ≤ s W)
    (le' : s' (-W) ≤ s (-W)) (h' : ∀ ω ω', |ω| ≤ W → |ω'| ≤ W → |s' ω - s' ω'| ≤ m)
    (h : ∀ ω ω', |ω| ≤ W → |ω'| ≤ W → |s ω - s ω'| ≤ m) :
    |arcT s' W e (t * arcLen s' s W e) + arcT (arcOpp s) W e ((1 - t) * arcLen (arcOpp s) (arcOpp s') W e)| ≤
      4 * m + 6 * (e * W) := by
  have L0 := mul_nonneg t0 (arcLen_nonneg e0 W0 le)
  have L1 : 0 ≤ (1 - t) * arcLen (arcOpp s) (arcOpp s') W e :=
    mul_nonneg (sub_nonneg.2 t1) (arcLen_nonneg e0 W0 (neg_le_neg le'))
  have d1 : t * arcLen s' s W e + (1 - t) * arcLen (arcOpp s) (arcOpp s') W e =
      2 * e * W + (s W - s' W) + (1 - t) * ((s (-W) - s W) - (s' (-W) - s' W)) := by
    unfold arcLen arcOpp
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = t * arcLen s' s W e := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (1 - t) * arcLen (arcOpp s) (arcOpp s') W e := ⟨_, rfl⟩
  rw [← hr] at L0 d1 ⊢
  rw [← hq] at L1 d1 ⊢
  have i1 := arc_inv (s' := s') (W := W) (r := r) e0
  have i2 := arc_inv (s' := arcOpp s) (W := W) (r := q) e0
  have a1 := arcH_abs e0 W0 L0
  have a2 := arcH_abs e0 W0 L1
  obtain ⟨ω, hω⟩ : ∃ ω, ω = arcH W e r := ⟨_, rfl⟩
  obtain ⟨ω', hω'⟩ : ∃ ω', ω' = arcH W e q := ⟨_, rfl⟩
  rw [← hω] at i1 a1
  rw [← hω'] at i2 a2
  have e3 : arcOpp s ω' = -s (-ω') := rfl
  rw [e3] at i2
  have w1 : |W| ≤ W := (abs_of_nonneg W0).le
  have w2 : |-W| ≤ W := by
    rw [abs_neg]
    exact w1
  obtain ⟨c1, c1'⟩ := abs_le.1 (h' ω W a1 w1)
  obtain ⟨c2, c2'⟩ := abs_le.1 (h (-ω') W (by rw [abs_neg]; exact a2) w1)
  obtain ⟨c3, c3'⟩ := abs_le.1 (h (-W) W w2 w1)
  obtain ⟨c4, c4'⟩ := abs_le.1 (h' (-W) W w2 w1)
  have T0 : 0 ≤ 1 - t := sub_nonneg.2 t1
  have x1 : (1 - t) * ((s (-W) - s W) - (s' (-W) - s' W)) ≤ (1 - t) * (2 * m) :=
    mul_le_mul_of_nonneg_left (by linarith only [c3', c4]) T0
  have x2 : (1 - t) * (-(2 * m)) ≤ (1 - t) * ((s (-W) - s W) - (s' (-W) - s' W)) :=
    mul_le_mul_of_nonneg_left (by linarith only [c3, c4']) T0
  have x3 : (1 - t) * (2 * m) ≤ 2 * m :=
    mul_le_of_le_one_left (by linarith only [m0]) (by linarith only [t0])
  obtain ⟨b1, b1'⟩ := abs_le.1 a1
  obtain ⟨b2, b2'⟩ := abs_le.1 a2
  have p1 := mul_le_mul_of_nonneg_left b1 e0.le
  have p2 := mul_le_mul_of_nonneg_left b1' e0.le
  have p3 := mul_le_mul_of_nonneg_left b2 e0.le
  have p4 := mul_le_mul_of_nonneg_left b2' e0.le
  have p5 := mul_nonneg e0.le W0
  exact abs_le.2 ⟨by linarith only [d1, i1, i2, c1, c2', x2, x3, p2, p4, p5],
    by linarith only [d1, i1, i2, c1', c2, x1, x3, p1, p3, p5]⟩

theorem arcsMeet_of_eq (e0 : 0 < e) (W0 : 0 ≤ W) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : ∀ ω, |ω| ≤ W → s' ω = s ω) :
    ArcsMeet s' s W e t := by
  have w1 : |W| ≤ W := (abs_of_nonneg W0).le
  have w2 : |-W| ≤ W := by
    rw [abs_neg]
    exact w1
  have L2 : arcLen s' s W e = 2 * e * W := by
    unfold arcLen
    rw [h W w1]
    ring
  have L1 : arcLen (arcOpp s) (arcOpp s') W e = 2 * e * W := by
    unfold arcLen arcOpp
    rw [h (-W) w2]
    ring
  have p : 0 ≤ 2 * e * W := mul_nonneg (by linarith only [e0]) W0
  have k1 : t * (2 * e * W) ≤ 2 * e * W := mul_le_of_le_one_left p t1
  have k2 : (1 - t) * (2 * e * W) ≤ 2 * e * W := mul_le_of_le_one_left p (by linarith only [t0])
  have k3 : 0 ≤ (1 - t) * (2 * e * W) := mul_nonneg (sub_nonneg.2 t1) p
  have c : ∀ x : ℝ, x * (2 * e * W) / e = 2 * x * W := fun _ => by
    rw [div_eq_iff e0.ne']
    ring
  have H : arcH W e (t * (2 * e * W)) = -arcH W e ((1 - t) * (2 * e * W)) := by
    rw [arcH_low e0 k1, arcH_low e0 k2, c, c]
    ring
  unfold ArcsMeet
  rw [L1, L2]
  refine ⟨H, ?_⟩
  rw [arcT_low k1, arcT_low k2, H]
  show s' (-arcH W e ((1 - t) * (2 * e * W))) = - -s (-arcH W e ((1 - t) * (2 * e * W)))
  rw [neg_neg]
  exact h _ (by rw [abs_neg]; exact arcH_abs e0 W0 k3)

theorem arcsMeet_of_end (e0 : 0 < e) (W0 : 0 ≤ W) (t0 : 0 ≤ t) (t1 : t ≤ 1) (le : s' W ≤ s W)
    (le' : s' (-W) ≤ s (-W)) (h : OnArc (arcOpp s) (arcOpp s') W (-arcT s' W e (t * arcLen s' s W e))
      (-arcH W e (t * arcLen s' s W e)))
    (hω : arcH W e (t * arcLen s' s W e) = W ∨ arcH W e (t * arcLen s' s W e) = -W) : ArcsMeet s' s W e t := by
  obtain ⟨t', -, -, k1, k2⟩ := arc_surj (s' := arcOpp s) (s := arcOpp s') e0 W0 (neg_le_neg le') h
  suffices q : (1 - t) * arcLen (arcOpp s) (arcOpp s') W e = t' * arcLen (arcOpp s) (arcOpp s') W e by
    exact ⟨by rw [q, k2, neg_neg], by rw [q, k1, neg_neg]⟩
  have g := (onArc_pos e0 W0 le t0 t1).2
  have h2 := h.2
  have i1 := arc_inv (s' := s') (W := W) (r := t * arcLen s' s W e) e0
  have i2 := arc_inv (s' := arcOpp s) (W := W) (r := t' * arcLen (arcOpp s) (arcOpp s') W e) e0
  rw [k1, k2] at i2
  obtain ⟨H, hH⟩ : ∃ H, H = arcH W e (t * arcLen s' s W e) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = arcT s' W e (t * arcLen s' s W e) := ⟨_, rfl⟩
  rw [← hH] at hω g h2 i1 i2
  rw [← hT] at g h2 i1 i2
  have e3 : arcOpp s (-H) = -s H := by
    unfold arcOpp
    rw [neg_neg]
  rw [e3] at h2 i2
  -- the case of an interval of length 0
  have zero : W = 0 → (1 - t) * arcLen (arcOpp s) (arcOpp s') W e = t' * arcLen (arcOpp s) (arcOpp s') W e := by
    intro k0
    have H0 : H = 0 := by
      rcases hω with k | k
      · rw [k, k0]
      · rw [k, k0, neg_zero]
    have z1 : arcLen (arcOpp s) (arcOpp s') W e = s 0 - s' 0 := by
      unfold arcLen arcOpp
      rw [k0, neg_zero]
      ring
    have z2 : arcLen s' s W e = s 0 - s' 0 := by
      unfold arcLen
      rw [k0]
      ring
    rw [z2, H0, k0] at i1
    rw [z1, H0, k0] at i2
    rw [z1]
    linear_combination i1 + i2
  rcases hω with k | k
  · rcases h2 with h3 | ⟨h3, -, -⟩
    · have T1 : T = s W := by
        rw [k] at h3
        linarith only [h3]
      have j : t * arcLen s' s W e = 1 * arcLen s' s W e := by
        rw [← i1, k, T1]
        unfold arcLen
        ring
      rw [arc_ker e0 W0 le j, ← i2, k, T1]
      ring
    · exact zero (by linarith only [h3, k])
  · rcases g with g3 | ⟨g3, -, -⟩
    · have T1 : T = s' (-W) := by
        rw [k] at g3
        exact g3
      have j : t * arcLen s' s W e = 0 * arcLen s' s W e := by
        rw [← i1, k, T1]
        ring
      rw [arc_ker e0 W0 le j, ← i2, k, T1]
      unfold arcLen arcOpp
      ring
    · exact zero (by linarith only [g3, k])

/-! ### Continuity -/

/-- The point of the arc is a continuous function of all data. -/
theorem continuous_circleArc {P : Type*} [TopologicalSpace P] {W t : P → ℝ} {e : ℝ} (hW : Continuous W)
    (W0 : ∀ q, 0 ≤ W q) (ht : Continuous t) (t0 : ∀ q, 0 ≤ t q) (e0 : 0 < e) {s' s : P → ℝ → ℝ}
    (c' : ∀ ω : P → ℝ, Continuous ω → (∀ q, |ω q| ≤ W q) → Continuous fun q => s' q (ω q))
    (c : ∀ ω : P → ℝ, Continuous ω → (∀ q, |ω q| ≤ W q) → Continuous fun q => s q (ω q))
    (le : ∀ q, s' q (W q) ≤ s q (W q)) :
    (Continuous fun q => arcH (W q) e (t q * arcLen (s' q) (s q) (W q) e)) ∧
      Continuous fun q => arcT (s' q) (W q) e (t q * arcLen (s' q) (s q) (W q) e) := by
  have w1 : ∀ q, |W q| ≤ W q := fun q => (abs_of_nonneg (W0 q)).le
  have cL : Continuous fun q => t q * arcLen (s' q) (s q) (W q) e :=
    ht.mul ((continuous_const.mul hW).add ((c W hW w1).sub (c' W hW w1)))
  have cH : Continuous fun q => arcH (W q) e (t q * arcLen (s' q) (s q) (W q) e) :=
    (hW.neg.add (cL.div_const e)).min hW
  have cT := (c' _ cH fun q => arcH_abs e0 (W0 q) (mul_nonneg (t0 q) (arcLen_nonneg e0 (W0 q) (le q)))).add
    ((cL.sub ((continuous_const : Continuous fun _ : P => 2 * e).mul hW)).max
      (continuous_const : Continuous fun _ : P => (0 : ℝ)))
  exact ⟨cH, cT⟩

end SmoothCAT
