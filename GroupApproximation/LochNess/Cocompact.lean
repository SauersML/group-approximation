import GroupApproximation.LochNess.InnerGroup

/-!
# The part inside a circle is compact, up to the point `p`

`exists_compact_core`: there is a compact set `K` in the half-plane such that every point is carried, by an
element of the inner group, into `K`, into the horoball at `0`, or outside the circle. The horoball belongs
to the point `p`.

The proof takes the highest point of the orbit under the small letters. It lies outside the regions of all
small letters. If it is low, it lies in the horoball or under one of the small pieces of the axis, and the
letters along the axis carry the points under a small piece outside the circle.

`mem_zpowers_loop`: only the powers of the loop around `p` carry a point of the horoball to a point of it.
-/

namespace GroupApproximation.LochNess.PingPong

open Set

/-- The products of small letters, of any length. -/
def SmallProd (n : ℕ) (γ : Plane ≃ₜ Plane) : Prop :=
  ∃ l : List Letter, (∀ i ∈ l, i.Small n) ∧ wordProd letters l = γ

theorem SmallProd.one (n : ℕ) : SmallProd n 1 :=
  ⟨[], fun _ hi => absurd hi List.not_mem_nil, rfl⟩

theorem SmallProd.letter {n : ℕ} {i : Letter} (h : i.Small n) : SmallProd n (letterMap i) := by
  refine ⟨[i], fun j hj => ?_, ?_⟩
  · rw [List.mem_singleton.1 hj]
    exact h
  · rw [wordProd_cons, wordProd_nil, mul_one]
    rfl

theorem SmallProd.mul {n : ℕ} {γ δ : Plane ≃ₜ Plane} (h : SmallProd n γ) (h' : SmallProd n δ) :
    SmallProd n (γ * δ) := by
  obtain ⟨l, h1, rfl⟩ := h
  obtain ⟨l', h2, rfl⟩ := h'
  refine ⟨l ++ l', fun i hi => ?_, wordProd_append letters l l'⟩
  rcases List.mem_append.1 hi with hi | hi
  · exact h1 i hi
  · exact h2 i hi

theorem smallProd_axisElt (n : ℕ) : SmallProd n (axisElt n) := by
  obtain ⟨l, -, h1, h2⟩ := exists_list_axisElt n
  exact ⟨l, h1, h2⟩

theorem smallProd_prods (n k : ℕ) : SmallProd n (prods n k) := by
  induction k with
  | zero => exact SmallProd.one n
  | succ k ih =>
    have h : prods n ((k : ℤ) + 1) = prods n k * letterMap (along n k) := intProd_succ _ _
    rw [Nat.cast_succ, h]
    exact ih.mul (SmallProd.letter (small_along _))

/-! ### The highest point of an orbit -/

/-- Only finitely many heights above a given one occur in an orbit. -/
theorem finite_heights (z : Plane) :
    {y : ℝ | z.1.2 ≤ y ∧ ∃ γ : Plane ≃ₜ Plane, IsIntegral γ ∧ (γ z).1.2 = y}.Finite := by
  obtain ⟨R, hR, hb⟩ := exists_bound (isCompact_singleton (x := z))
  obtain ⟨b1, b2, b3⟩ := hb z rfl
  obtain ⟨N, hN⟩ : ∃ N : ℤ, 1 + R * R + R ≤ (N : ℝ) := ⟨⌈1 + R * R + R⌉, Int.le_ceil _⟩
  have hbox : (Icc (-N) N ×ˢ Icc (-N) N).Finite := (finite_Icc _ _).prod (finite_Icc _ _)
  refine (hbox.image fun p : ℤ × ℤ =>
    z.1.2 / (((p.1 : ℝ) * z.1.1 + (p.2 + p.1 / 2)) ^ 2 + ((p.1 : ℝ) * z.1.2) ^ 2)).subset ?_
  rintro y ⟨hy, γ, ⟨a, b, c, d, h⟩, rfl⟩
  have hM := den_pos h.det z.1.1 z.2
  have him := h.im z
  have hle : ((c : ℝ) * z.1.1 + (d + c / 2)) ^ 2 + ((c : ℝ) * z.1.2) ^ 2 ≤ 1 ^ 2 := by
    by_contra h1
    have h2 := mul_lt_mul_of_pos_left (not_le.1 h1) (γ z).2
    rw [him, one_pow, mul_one] at h2
    exact absurd h2 (not_lt.2 hy)
  obtain ⟨h1, h2⟩ := row_bound hR zero_le_one b1 z.2 b3 hle
  have h3 : |(c : ℝ)| ≤ N := by nlinarith
  have h4 : |(d : ℝ)| ≤ N := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have key : ∀ x : ℤ, |(x : ℝ)| ≤ N → x ∈ Icc (-N) N := by
    intro x hx
    obtain ⟨h5, h6⟩ := abs_le.1 hx
    exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
  exact ⟨(c, d), ⟨key c h3, key d h4⟩, ((eq_div_iff hM.ne').2 him).symm⟩

theorem exists_highest (n : ℕ) (z : Plane) : ∃ γ : Plane ≃ₜ Plane, SmallProd n γ ∧
    ∀ δ : Plane ≃ₜ Plane, SmallProd n δ → (δ z).1.2 ≤ (γ z).1.2 := by
  have hint : ∀ γ, SmallProd n γ → IsIntegral γ := by
    rintro _ ⟨l, -, rfl⟩
    exact isIntegral_of_word (word_wordProd l)
  let V : Set ℝ := {y | z.1.2 ≤ y ∧ ∃ γ : Plane ≃ₜ Plane, SmallProd n γ ∧ (γ z).1.2 = y}
  have hV : V.Finite := (finite_heights z).subset (by
    rintro y ⟨h1, γ, h2, h3⟩
    exact ⟨h1, γ, hint γ h2, h3⟩)
  have hne : V.Nonempty := ⟨z.1.2, le_rfl, 1, SmallProd.one n, rfl⟩
  obtain ⟨y, ⟨h1, γ, h2, h3⟩, hmax⟩ := V.exists_max_image id hV hne
  refine ⟨γ, h2, fun δ hδ => ?_⟩
  rw [h3]
  rcases le_total z.1.2 (δ z).1.2 with h | h
  · exact hmax _ ⟨h, δ, hδ, rfl⟩
  · exact h.trans h1

/-- A point that a Moebius map does not lift. -/
theorem one_le_of_height {a b c d : ℝ} (h : a * d - b * c = 1) {w : Plane}
    (hw : (mob a b c d h w).1.2 ≤ w.1.2) : 1 ≤ (c * w.1.1 + d) ^ 2 + (c * w.1.2) ^ 2 := by
  have hM := den_pos h w.1.1 w.2
  have e : (mob a b c d h w).1.2 * ((c * w.1.1 + d) ^ 2 + (c * w.1.2) ^ 2) = w.1.2 :=
    div_mul_cancel₀ _ hM.ne'
  by_contra h1
  have h2 := mul_lt_mul_of_pos_left (not_le.1 h1) (mob a b c d h w).2
  rw [e, mul_one] at h2
  exact absurd h2 (not_lt.2 hw)

/-- The highest point lies outside the regions of the small letters. -/
theorem side_nonneg_of_highest {n : ℕ} {w : Plane}
    (h : ∀ i : Letter, i.Small n → (letterMap i w).1.2 ≤ w.1.2) {i : Letter} (hi : i.Small n) :
    0 ≤ side i.lo i.hi w := by
  unfold side
  cases i with
  | turn j hj =>
    have h1 := one_le_of_height _ (h (.turn j hj) hi)
    simp only [Letter.lo, Letter.hi]
    linarith
  | par =>
    have h1 := one_le_of_height (a := 1) (b := -0) (c := - -4) (d := 1) (by norm_num) (w := w)
      (h .parInv trivial)
    simp only [Letter.lo, Letter.hi]
    linarith
  | parInv =>
    have h1 := one_le_of_height _ (h .par trivial)
    simp only [Letter.lo, Letter.hi]
    linarith

/-! ### Low points -/

/-- The horoball at `0`. -/
def horoball : Set Plane := {z | 2 * (z.1.1 ^ 2 + z.1.2 ^ 2) < z.1.2}

/-- A low point near the middle of a small piece lies under it. -/
theorem side_piece_neg {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * n) {μ : ℝ}
    (hμ : μ * (4 * n + 4) = 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 8) {w : Plane} (hw : w.1.2 < μ / 2)
    (e1 : -(4 * w.1.2 ^ 2) ≤ w.1.1 - (i - n - 1 / 2)) (e2 : w.1.1 - (i - n - 1 / 2) ≤ 4 * w.1.2 ^ 2) :
    side (lft n i) (rgt n i) w < 0 := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  have h3 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have h4 := lev_ge n i
  have h5 := lev_le h2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : (4 * n + 4 : ℝ)⁻¹ = μ := inv_eq_of_mul_eq_one_left hμ
  have a1 : μ < (lev n i - shift n)⁻¹ := by
    rw [← hinv]
    exact inv_lt_inv_of_lt' (by linarith) (by linarith)
  have a2 : μ < (4 * n + 4 - shift n - lev n i)⁻¹ := by
    rw [← hinv]
    exact inv_lt_inv_of_lt' (by linarith) (by linarith)
  have e : (shift n - lev n i)⁻¹ = -(lev n i - shift n)⁻¹ := by rw [← inv_neg, neg_sub]
  have l1 : lft n i < i - n - 1 / 2 - μ := by
    unfold lft
    rw [e]
    linarith
  have r1 : i - n - 1 / 2 + μ < rgt n i := by
    unfold rgt
    linarith
  have hv := w.2
  have v1 : 4 * w.1.2 ^ 2 ≤ μ * μ := by nlinarith
  have v2 : μ * μ ≤ μ / 8 := by nlinarith
  have p1 : 7 / 8 * μ < w.1.1 - lft n i := by linarith
  have p2 : 7 / 8 * μ < rgt n i - w.1.1 := by linarith
  have p3 := mul_lt_mul'' p1 p2 (by linarith) (by linarith)
  unfold side
  nlinarith

/-- A point outside a region of width `L`: its distance `t` to the end is small if its height is. -/
theorem near_end {t L v : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ L / 2) (h : 0 ≤ t * (t - L) + v ^ 2) :
    t * (L / 2) ≤ v ^ 2 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- A low point close to the line over `0` lies in the horoball. -/
theorem horoball_aux {t v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1 / 16) (h0 : 0 ≤ t)
    (h : t ≤ 4 * v ^ 2) : 2 * (t ^ 2 + v ^ 2) < v := by
  have a : v ^ 2 ≤ v / 16 := by nlinarith [mul_nonneg hv.le (sub_nonneg.2 hv1)]
  have b : t ^ 2 ≤ (v / 4) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have c : (v / 4) ^ 2 = v ^ 2 / 16 := by ring
  rw [c] at b
  linarith

/-- A low point over the regions of the two parabolic letters, but outside them. -/
theorem near_zero {x v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1 / 16) (h1 : -(1 / 2) ≤ x) (h2 : x ≤ 1 / 2)
    (hp : 0 ≤ x * (x + 1 / 2) + v ^ 2) (hq : 0 ≤ x * (x - 1 / 2) + v ^ 2) :
    2 * (x ^ 2 + v ^ 2) < v ∨ |x - 1 / 2| ≤ 4 * v ^ 2 ∨ |x - -(1 / 2)| ≤ 4 * v ^ 2 := by
  have v0 : 0 ≤ v ^ 2 := sq_nonneg v
  rcases le_total 0 x with h | h
  · rcases le_total x (1 / 4) with h' | h'
    · have h3 := near_end (t := x) (L := 1 / 2) (v := v) h (by linarith) hq
      exact Or.inl (horoball_aux hv hv1 h (by linarith))
    · have h3 := near_end (t := 1 / 2 - x) (L := 1 / 2) (v := v) (by linarith) (by linarith)
        (hq.trans_eq (by ring))
      exact Or.inr (Or.inl (abs_le.2 ⟨by linarith, by linarith⟩))
  · rcases le_total (-(1 / 4)) x with h' | h'
    · have h3 := near_end (t := -x) (L := 1 / 2) (v := v) (by linarith) (by linarith)
        (hp.trans_eq (by ring))
      have h4 := horoball_aux (t := -x) hv hv1 (by linarith) (by linarith)
      rw [neg_sq] at h4
      exact Or.inl h4
    · have h3 := near_end (t := x + 1 / 2) (L := 1 / 2) (v := v) (by linarith) (by linarith)
        (hp.trans_eq (by ring))
      exact Or.inr (Or.inr (abs_le.2 ⟨by linarith, by linarith⟩))

/-- A low point over the region of a half-turn, but outside it. -/
theorem near_turn {J x v : ℝ} (h1 : -(1 / 2) ≤ x - J) (h2 : x - J ≤ 1 / 2)
    (hj : 0 ≤ (x - (J - 1 / 2)) * (x - (J + 1 / 2)) + v ^ 2) :
    |x - (J + 1 / 2)| ≤ 4 * v ^ 2 ∨ |x - (J - 1 / 2)| ≤ 4 * v ^ 2 := by
  have v0 : 0 ≤ v ^ 2 := sq_nonneg v
  rcases le_total J x with h | h
  · have h3 := near_end (t := J + 1 / 2 - x) (L := 1) (v := v) (by linarith) (by linarith)
      (hj.trans_eq (by ring))
    exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
  · have h3 := near_end (t := x - (J - 1 / 2)) (L := 1) (v := v) (by linarith) (by linarith)
      (hj.trans_eq (by ring))
    exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The integer next to a point under the axis. -/
theorem exists_nearest {n : ℕ} {x : ℝ} (h1 : -(n : ℝ) - 1 / 2 < x) (h2 : x < n + 1 / 2) :
    ∃ J : ℤ, -(n : ℤ) ≤ J ∧ J ≤ n ∧ -(1 / 2) ≤ x - J ∧ x - J ≤ 1 / 2 := by
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, |x - J| ≤ 1 / 2 := ⟨round x, abs_sub_round x⟩
  obtain ⟨j1, j2⟩ := abs_le.1 hJ
  have J1 : (J : ℝ) < n + 1 := by linarith
  have J2 : -(n : ℝ) - 1 < J := by linarith
  have J1' : J < n + 1 := by exact_mod_cast J1
  have J2' : -(n : ℤ) - 1 < J := by exact_mod_cast J2
  exact ⟨J, by omega, by omega, j1, j2⟩

/-- The ends of the axis have distance at least `μ` from the outermost points. -/
theorem axis_ends {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : μ * (4 * n + 4) = 1) :
    -(n : ℝ) - 1 / 2 + μ < rgt n 0 ∧ lft n 0 < n + 1 / 2 - μ := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : (4 * n + 4 : ℝ)⁻¹ = μ := inv_eq_of_mul_eq_one_left hμ
  have hinv' : μ < (4 * n + 4 - shift n)⁻¹ := by
    rw [← hinv]
    exact inv_lt_inv_of_lt' (by linarith) (by linarith)
  constructor
  · unfold rgt
    rw [lev_zero, sub_zero, Int.cast_zero]
    linarith
  · rw [← lft_last hn]
    unfold lft
    have e : (shift n - (4 * n + 4))⁻¹ = -(4 * n + 4 - shift n)⁻¹ := by rw [← inv_neg, neg_sub]
    rw [lev_last, e]
    push_cast
    linarith

/-- The square of a low height is small against `μ`. -/
theorem low_aux {μ v : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 8) (hv : 0 < v) (hw : v < μ / 2) :
    4 * v ^ 2 < μ := by
  have a := mul_lt_mul'' hw hw hv.le hv.le
  have b := mul_nonneg hμ0.le (sub_nonneg.2 hμ1)
  nlinarith

/-- A low point outside the small regions and inside the axis lies in the horoball or under a small
piece. -/
theorem low_point {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : μ * (4 * n + 4) = 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1 / 8) {w : Plane} (hw : w.1.2 < μ / 2)
    (hs : ∀ i : Letter, i.Small n → 0 ≤ side i.lo i.hi w) (ha : axisSide n w ≤ 0) :
    w ∈ horoball ∨ ∃ i : ℤ, 1 ≤ i ∧ i ≤ 2 * n ∧ side (lft n i) (rgt n i) w < 0 := by
  have hv : 0 < w.1.2 := w.2
  have v2 := low_aux hμ0 hμ1 hv hw
  have piece : ∀ (i : ℤ) (c : ℝ), c = i - n - 1 / 2 → 1 ≤ i → i ≤ 2 * n →
      |w.1.1 - c| ≤ 4 * w.1.2 ^ 2 →
      ∃ i : ℤ, 1 ≤ i ∧ i ≤ 2 * n ∧ side (lft n i) (rgt n i) w < 0 := by
    rintro i c rfl h1 h2 h
    exact ⟨i, h1, h2, side_piece_neg hn h1 h2 hμ hμ0 hμ1 hw (abs_le.1 h).1 (abs_le.1 h).2⟩
  have hle : rgt n 0 ≤ lft n 0 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨-, b2, b3, -⟩ := axis_bounds hn
    linarith
  obtain ⟨u1, u2⟩ := side_bounds hle ha
  obtain ⟨r1, l1⟩ := axis_ends hn hμ
  have x1 : -(n : ℝ) - 1 / 2 + μ < w.1.1 := r1.trans u1
  have x2 : w.1.1 < n + 1 / 2 - μ := u2.trans l1
  obtain ⟨J, J1, J2, j1, j2⟩ := exists_nearest (n := n) (x := w.1.1) (by linarith) (by linarith)
  by_cases h0 : J = 0
  · have hp := hs .par trivial
    have hq := hs .parInv trivial
    unfold side at hp hq
    simp only [Letter.lo, Letter.hi] at hp hq
    rw [h0, Int.cast_zero, sub_zero] at j1 j2
    rcases near_zero hv (by linarith) j1 j2 (hp.trans_eq (by ring)) (hq.trans_eq (by ring)) with
      h | h | h
    · exact Or.inl h
    · refine Or.inr (piece (n + 1) (1 / 2) ?_ (by omega) (by omega) h)
      push_cast
      ring
    · refine Or.inr (piece n (-(1 / 2)) ?_ (by omega) (by omega) h)
      push_cast
      ring
  · have hj := hs (.turn J h0) ⟨J1, J2⟩
    unfold side at hj
    simp only [Letter.lo, Letter.hi] at hj
    rcases near_turn j1 j2 hj with h | h
    · have h4 : J ≠ n := by
        intro h5
        have h6 : (J : ℝ) = n := by exact_mod_cast h5
        have h7 := (abs_le.1 h).1
        linarith
      refine Or.inr (piece (J + n + 1) (J + 1 / 2) ?_ (by omega) (by omega) h)
      push_cast
      ring
    · have h4 : J ≠ -n := by
        intro h5
        have h6 : (J : ℝ) = -n := by exact_mod_cast h5
        have h7 := (abs_le.1 h).2
        linarith
      refine Or.inr (piece (J + n) (J - 1 / 2) ?_ (by omega) (by omega) h)
      push_cast
      ring

/-- The letters along the axis carry the points under a small piece outside. -/
theorem axisSide_prods_pos {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i : ℤ) ≤ 2 * n)
    {w : Plane} (hw : side (lft n i) (rgt n i) w < 0) : 0 < axisSide n (prods n i w) := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have h4 := lev_ge n i
  have h5 := lev_le h2
  rw [Int.cast_natCast] at h4
  have h := (prods_moves hn i (by omega)).mixed w
  have s2 : sgs n i * sgs n i = 1 := by
    unfold sgs
    split_ifs <;> norm_num
  have w0 : 0 < wl n 0 := by
    unfold wl
    rw [lev_zero]
    linarith
  have w1 : wl n i < 0 := by
    unfold wl
    linarith
  have v0 : 0 < wr n 0 := by
    unfold wr
    rw [lev_zero]
    linarith
  have v1 : 0 < wr n i := by
    unfold wr
    linarith
  have hf : sgs n i * (wl n 0 / wl n i) * (sgs n i * (wr n 0 / wr n i)) < 0 := by
    have e : sgs n i * (wl n 0 / wl n i) * (sgs n i * (wr n 0 / wr n i)) =
        sgs n i * sgs n i * (wl n 0 / wl n i * (wr n 0 / wr n i)) := by ring
    rw [e, s2, one_mul]
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg w0 w1) (div_pos v0 v1)
  have r : 0 < w.1.2 / (prods n i w).1.2 := div_pos w.2 (prods n i w).2
  unfold axisSide
  rw [side_comm]
  by_contra h6
  have h7 := mul_nonneg (mul_nonneg_of_nonpos' (not_lt.1 h6) hf.le) r.le
  rw [h] at h7
  exact absurd hw (not_lt.2 h7)

/-! ### The compact set -/

/-- A rectangle in the half-plane. -/
theorem isCompact_box {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    IsCompact {z : Plane | |z.1.1| ≤ R ∧ δ ≤ z.1.2 ∧ z.1.2 ≤ R} := by
  let f : ℝ × ℝ → Plane := fun p => ⟨(p.1, max p.2 δ), hδ.trans_le (le_max_right _ _)⟩
  have hf : Continuous f :=
    Continuous.subtype_mk (continuous_fst.prodMk (continuous_snd.max continuous_const)) _
  have e : {z : Plane | |z.1.1| ≤ R ∧ δ ≤ z.1.2 ∧ z.1.2 ≤ R} = f '' (Icc (-R) R ×ˢ Icc δ R) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨z.1, ⟨abs_le.1 h1, h2, h3⟩, Subtype.ext (Prod.ext rfl (max_eq_left h2))⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      have h3 : max p.2 δ = p.2 := max_eq_left h2.1
      refine ⟨abs_le.2 h1, ?_, ?_⟩
      · exact le_max_right _ _
      · change max p.2 δ ≤ R
        rw [h3]
        exact h2.2
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image hf

/-- The size of the image point under the parabolic letter. -/
theorem parabolic_mem_horoball {z : Plane} (hz : z ∈ horoball) : parabolic z ∈ horoball := by
  have hd : (1 : ℝ) * 1 - 0 * -4 = 1 := by norm_num
  have h := isMob_mob hd
  have hM := den_pos hd z.1.1 z.2
  have h1 := norm_aux hd rfl hM.ne' (h.re z) (h.im z)
  have h2 := h.im z
  have hz' : 2 * (z.1.1 ^ 2 + z.1.2 ^ 2) < z.1.2 := hz
  change 2 * ((parabolic z).1.1 ^ 2 + (parabolic z).1.2 ^ 2) < (parabolic z).1.2
  have e : parabolic z = mob 1 0 (-4) 1 hd z := rfl
  rw [e]
  by_contra h3
  have h4 := mul_le_mul_of_nonneg_right (not_lt.1 h3) hM.le
  rw [h2, mul_assoc, h1] at h4
  linarith

theorem smallProd_even {n : ℕ} {γ : Plane ≃ₜ Plane} (h : SmallProd n γ) :
    (∃ g ∈ innerGroup n, g.1 = γ) ∨ ∃ l : List Letter, ¬ Even l.length ∧ (∀ i ∈ l, i.Small n) ∧
      wordProd letters l = γ := by
  obtain ⟨l, h1, rfl⟩ := h
  by_cases hl : Even l.length
  · exact Or.inl ⟨evenElt l hl, evenElt_mem h1, rfl⟩
  · exact Or.inr ⟨l, hl, h1, rfl⟩

/-- The product of two odd products of small letters is in the inner group. -/
theorem odd_mul_odd {n : ℕ} {l l' : List Letter} (hl : ¬ Even l.length) (hl' : ¬ Even l'.length)
    (h : ∀ i ∈ l, i.Small n) (h' : ∀ i ∈ l', i.Small n) :
    ∃ g ∈ innerGroup n, g.1 = wordProd letters l * wordProd letters l' := by
  have he : Even (l ++ l').length := by
    rw [List.length_append]
    exact (Nat.not_even_iff_odd.1 hl).add_odd (Nat.not_even_iff_odd.1 hl')
  refine ⟨evenElt (l ++ l') he, evenElt_mem fun i hi => ?_, wordProd_append letters l l'⟩
  rcases List.mem_append.1 hi with hi | hi
  · exact h i hi
  · exact h' i hi

/-- **The inner part is compact, up to the horoball.** -/
theorem exists_compact_core {n : ℕ} (hn : 1 ≤ n) : ∃ K : Set Plane, IsCompact K ∧
    ∀ z : Plane, ∃ g ∈ innerGroup n, g • z ∈ K ∨ g • z ∈ horoball ∨ 0 < axisSide n (g • z) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have p0 : (0 : ℝ) < 4 * n + 4 := by linarith
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ : ℝ, μ * (4 * n + 4) = 1 ∧ 0 < μ :=
    ⟨(4 * n + 4)⁻¹, inv_mul_cancel₀ p0.ne', inv_pos.2 p0⟩
  have hμ1 : μ ≤ 1 / 8 := by nlinarith [mul_nonneg hμ0.le (sub_nonneg.2 hn')]
  let K : Set Plane := {z | |z.1.1| ≤ n + 1 ∧ μ / 2 ≤ z.1.2 ∧ z.1.2 ≤ (n : ℝ) + 1}
  have hK : IsCompact K := isCompact_box (half_pos hμ0) _
  -- first with products of any length
  have key : ∀ z : Plane, ∃ γ, SmallProd n γ ∧
      (γ z ∈ K ∨ γ z ∈ horoball ∨ 0 < axisSide n (γ z)) := by
    intro z
    obtain ⟨γ, h1, h2⟩ := exists_highest n z
    have hs : ∀ i : Letter, i.Small n → 0 ≤ side i.lo i.hi (γ z) := fun i hi =>
      side_nonneg_of_highest (fun j hj => h2 _ ((SmallProd.letter hj).mul h1)) hi
    by_cases ha : 0 < axisSide n (γ z)
    · exact ⟨γ, h1, Or.inr (Or.inr ha)⟩
    have ha' := not_lt.1 ha
    by_cases hl : (γ z).1.2 < μ / 2
    · rcases low_point hn hμ hμ0 hμ1 hl hs ha' with h3 | ⟨i, i1, i2, h3⟩
      · exact ⟨γ, h1, Or.inr (Or.inl h3)⟩
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
        refine ⟨prods n k * γ, (smallProd_prods n k).mul h1, Or.inr (Or.inr ?_)⟩
        exact axisSide_prods_pos hn (by omega) i2 h3
    · refine ⟨γ, h1, Or.inl ⟨?_, not_lt.1 hl, ?_⟩⟩
      · obtain ⟨b1, b2, b3, b4⟩ := axis_bounds hn
        obtain ⟨u1, u2⟩ := side_bounds (by linarith) ha'
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · obtain ⟨b1, b2, b3, b4⟩ := axis_bounds hn
        obtain ⟨u1, u2⟩ := side_bounds (by linarith) ha'
        have h3 : ((γ z).1.1 - rgt n 0) * ((γ z).1.1 - lft n 0) + (γ z).1.2 ^ 2 ≤ 0 := ha'
        have hv := (γ z).2
        by_contra h4
        have h5 := not_le.1 h4
        have h6 : lft n 0 - rgt n 0 < 2 * (n + 1) := by linarith
        have h7 : (lft n 0 - rgt n 0) ^ 2 < (2 * (n + 1)) ^ 2 :=
          pow_lt_pow_left₀ h6 (by linarith) two_ne_zero
        nlinarith [sq_nonneg (2 * (γ z).1.1 - rgt n 0 - lft n 0)]
  -- then with an even number of letters
  refine ⟨K ∪ axisElt n '' K, hK.union (hK.image (axisElt n).continuous), fun z => ?_⟩
  obtain ⟨γ, h1, h2⟩ := key z
  rcases smallProd_even h1 with ⟨g, hg, rfl⟩ | ⟨l, hl, hs, rfl⟩
  · refine ⟨g, hg, ?_⟩
    rcases h2 with h2 | h2 | h2
    · exact Or.inl (Or.inl h2)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  · obtain ⟨m, m1, m2, m3⟩ := exists_list_axisElt n
    have hm : ¬ Even m.length := by
      rw [m1]
      rintro ⟨r, hr⟩
      omega
    obtain ⟨g, hg, e⟩ := odd_mul_odd hm hl m2 hs
    rw [m3] at e
    have e' : ∀ z, g • z = axisElt n (wordProd letters l z) := fun z =>
      DFunLike.congr_fun e z
    rcases h2 with h2 | h2 | h2
    · refine ⟨g, hg, Or.inl (Or.inr ?_)⟩
      rw [e']
      exact ⟨_, h2, rfl⟩
    · obtain ⟨g', hg', e1⟩ := odd_mul_odd (n := n) (l := [.par]) (l' := l)
        (by rw [List.length_singleton]; decide) hl
        (fun i hi => by rw [List.mem_singleton.1 hi]; trivial) hs
      refine ⟨g', hg', Or.inr (Or.inl ?_)⟩
      have e2 : g' • z = parabolic (wordProd letters l z) := by
        change g'.1 z = _
        rw [e1, wordProd_cons, wordProd_nil, mul_one]
        rfl
      rw [e2]
      exact parabolic_mem_horoball h2
    · refine ⟨g, hg, Or.inr (Or.inr ?_)⟩
      rw [e']
      by_contra h3
      rcases (not_lt.1 h3).lt_or_eq with h4 | h4
      · exact absurd ((axisSide_axisElt hn _).1 h4) (not_lt.2 h2.le)
      · -- a point of the axis comes from a point of the axis
        have h5 := (axisElt_moves hn).zero_iff (by
          obtain ⟨q0, q1, -⟩ := shift_spec hn
          have q2 : 0 < 4 * n + 4 - shift n := by linarith
          exact mul_ne_zero (div_pos q2 q0).ne' (div_pos q0 q2).ne') (wordProd letters l z)
        exact h2.ne' (h5.1 h4)

/-! ### The horoball -/

theorem isOpen_horoball : IsOpen horoball := by
  have hu : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtype_val
  have hv : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtype_val
  exact isOpen_lt (continuous_const.mul ((hu.pow 2).add (hv.pow 2))) hv

theorem IsMob.neg {γ : Plane ≃ₜ Plane} {a b c d : ℝ} (h : IsMob γ a b c d) :
    IsMob γ (-a) (-b) (-c) (-d) := by
  refine ⟨by linear_combination h.det, fun z => ?_, fun z => ?_⟩
  · linear_combination h.im z
  · linear_combination h.re z

/-- The upper right entry is small if two points of the horoball correspond. -/
theorem entry_small {a b c d u v U V M : ℝ} (h : a * d - b * c = 1)
    (hM : M = (c * u + d) ^ 2 + (c * v) ^ 2) (hM0 : 0 < M)
    (hU : U * M = (a * u + b) * (c * u + d) + a * c * v ^ 2) (hV : V * M = v) (hv : 0 < v)
    (h1 : 2 * (u ^ 2 + v ^ 2) < v) (h2 : 2 * (U ^ 2 + V ^ 2) < V) : 4 * b ^ 2 < 1 := by
  have h3 := norm_aux h hM hM0.ne' hU hV
  have h4 : 2 * ((a * u + b) ^ 2 + (a * v) ^ 2) < v := by
    have h5 := mul_lt_mul_of_pos_right h2 hM0
    rw [hV, mul_assoc, h3] at h5
    exact h5
  have p1 : 0 ≤ (a * u + b) ^ 2 + (a * v) ^ 2 := by positivity
  have p2 : 0 < u ^ 2 + v ^ 2 := by positivity
  have h6 : (u ^ 2 + v ^ 2) * ((a * u + b) ^ 2 + (a * v) ^ 2) =
      (a * (u ^ 2 + v ^ 2) + b * u) ^ 2 + (b * v) ^ 2 := by ring
  have h7 : 2 * (u ^ 2 + v ^ 2) * (2 * ((a * u + b) ^ 2 + (a * v) ^ 2)) < v * v :=
    mul_lt_mul'' h1 h4 (by positivity) (by positivity)
  have h8 : 4 * b ^ 2 * (v * v) < 1 * (v * v) := by
    nlinarith [sq_nonneg (a * (u ^ 2 + v ^ 2) + b * u)]
  exact lt_of_mul_lt_mul_right h8 (mul_pos hv hv).le

/-- **The horoball is embedded.** -/
theorem mem_zpowers_loop {γ : surfaceGroup} {z : Plane} (hz : z ∈ horoball)
    (hz' : γ • z ∈ horoball) : γ ∈ Subgroup.zpowers loop := by
  obtain ⟨k, hk⟩ := γ.2
  obtain ⟨r, t, s, q, h⟩ := entries_of_word hk
  have hb := entry_small h.det rfl (den_pos h.det z.1.1 z.2) (h.re z) (h.im z) z.2 hz hz'
  have hdet := h.det
  push_cast at hb hdet
  -- the upper right entry is zero
  have e1 : 4 * t + 4 * k + 2 * (r - q) - s = 0 := by
    have h1 : ((4 * t + 4 * k + 2 * (r - q) - s : ℤ) : ℝ) ^ 2 < 1 := by
      push_cast
      nlinarith
    have h2 : (4 * t + 4 * k + 2 * (r - q) - s) ^ 2 < 1 := by exact_mod_cast h1
    have h3 := sq_nonneg (4 * t + 4 * k + 2 * (r - q) - s)
    have h4 : (4 * t + 4 * k + 2 * (r - q) - s) ^ 2 = 0 :=
      le_antisymm (by linarith) h3
    exact pow_eq_zero_iff two_ne_zero |>.1 h4
  have e1' : 4 * (t : ℝ) + 4 * k + 2 * (r - q) - s = 0 := by exact_mod_cast e1
  -- the diagonal entries are both `1` or both `-1`
  have e2 : (2 * r + 1 - s) * (2 * q + 1 + s) = 1 := by
    have h1 : (2 * (r : ℝ) + 1 - s) * (2 * q + 1 + s) = 1 := by
      linear_combination hdet + (s : ℝ) * e1'
    exact_mod_cast h1
  have h' := h
  push_cast at h'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' e2 with ⟨a1, d1⟩ | ⟨a1, d1⟩
  · have a1' : 2 * (r : ℝ) + 1 - s = 1 := by exact_mod_cast a1
    have d1' : 2 * (q : ℝ) + 1 + s = 1 := by exact_mod_cast d1
    refine Subgroup.mem_zpowers_iff.2 ⟨t + k, Subtype.ext ?_⟩
    refine (isMob_loop_zpow (t + k)).unique (h'.congr a1' ?_ ?_ d1')
    · linear_combination (1 / 2 : ℝ) * e1'
    · push_cast
      linear_combination (2 : ℝ) * e1' - 2 * a1' + 2 * d1'
  · have a1' : 2 * (r : ℝ) + 1 - s = -1 := by exact_mod_cast a1
    have d1' : 2 * (q : ℝ) + 1 + s = -1 := by exact_mod_cast d1
    refine Subgroup.mem_zpowers_iff.2 ⟨-(t + k), Subtype.ext ?_⟩
    refine (isMob_loop_zpow (-(t + k))).unique (h'.neg.congr ?_ ?_ ?_ ?_)
    · linear_combination -a1'
    · linear_combination (-1 / 2 : ℝ) * e1'
    · push_cast
      linear_combination (-2 : ℝ) * e1' + 2 * a1' - 2 * d1'
    · linear_combination -d1'

end GroupApproximation.LochNess.PingPong
