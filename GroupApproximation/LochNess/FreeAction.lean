import GroupApproximation.LochNess.Discrete
import GroupApproximation.LochNess.EvenFree
import GroupApproximation.LochNess.AxisLevels

/-!
# The group of the surface acts freely, and its circles are lines

After the shift by `1 / 2` every letter is congruent to `(1, 1; 0, 1)` modulo two. So a product of an even
number of letters is congruent to the identity modulo two, and its trace is `2` modulo four. A Moebius
map with a fixed point in the half-plane that is not the identity has a trace between `-2` and `2`. So
`surfaceGroup` acts freely (`eq_one_of_smul_eq`).

`exists_line` collects what the proof needs about the `n`-th circle.
-/

namespace GroupApproximation.LochNess.PingPong

open Set

/-- The entries of a product of `n` letters. -/
theorem entries_of_word {n : ℕ} {γ : Plane ≃ₜ Plane} (h : Word letters n γ) :
    ∃ r t s q : ℤ, IsMob γ (2 * r + 1 - s) (2 * t + n + (r - q) - s / 2) (2 * s) (2 * q + 1 + s) := by
  have hl : ∀ i, ∃ r t s q : ℤ, IsMob (letterMap i) (2 * r + 1 - s) (2 * t + 1 + (r - q) - s / 2)
      (2 * s) (2 * q + 1 + s) := by
    intro i
    cases i with
    | turn j h =>
      refine ⟨j, -j ^ 2 - j - 1, 1, -j - 1, ?_⟩
      refine (isMob_mob _ : IsMob (halfTurn j) _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring
    | par =>
      refine ⟨-1, 0, -2, 1, ?_⟩
      refine (isMob_mob _ : IsMob parabolic _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
    | parInv =>
      refine ⟨1, -1, 2, -1, ?_⟩
      refine (isMob_inv _ : IsMob parabolic⁻¹ _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
  induction h with
  | nil =>
    refine ⟨0, 0, 0, 0, ?_⟩
    refine isMob_one.congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
  | cons i n γ _ ih =>
    obtain ⟨r, t, s, q, h⟩ := hl i
    obtain ⟨r', t', s', q', h'⟩ := ih
    refine ⟨2 * r * r' + r + r' + (2 * t + 1) * s', t' + r * (2 * t' + n) + t + q' * (2 * t + 1),
      s * (2 * r' + 1) + (2 * q + 1) * s', s * (2 * t' + n) + 2 * q * q' + q + q', ?_⟩
    refine (h.comp h').congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring

/-- The equations at a fixed point. -/
theorem fixed_aux {a b c d u v : ℝ} (h : a * d - b * c = 1) (hv : 0 < v)
    (him : v * ((c * u + d) ^ 2 + (c * v) ^ 2) = v)
    (hre : u * ((c * u + d) ^ 2 + (c * v) ^ 2) = (a * u + b) * (c * u + d) + a * c * v ^ 2) :
    a + d = 2 * (c * u + d) ∧ (c * u + d) ^ 2 + (c * v) ^ 2 = 1 := by
  have hM : (c * u + d) ^ 2 + (c * v) ^ 2 = 1 :=
    mul_left_cancel₀ hv.ne' (him.trans (mul_one v).symm)
  refine ⟨?_, hM⟩
  linear_combination (-a + c * u) * hM + (c * u + d) * h - c * hre

theorem fixed_aux' {a b c d u v : ℝ} (hv : 0 < v)
    (hre : u * ((c * u + d) ^ 2 + (c * v) ^ 2) = (a * u + b) * (c * u + d) + a * c * v ^ 2)
    (h1 : a + d = 2 * (c * u + d)) (hM : (c * u + d) ^ 2 + (c * v) ^ 2 = 1)
    (h2 : (c * u + d) ^ 2 = 1) : c = 0 ∧ a = d ∧ b = 0 ∧ d ^ 2 = 1 := by
  have h3 : (c * v) ^ 2 = 0 := by linarith
  have h4 : c = 0 := by
    rcases mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3) with h | h
    · exact h
    · exact absurd h hv.ne'
  subst h4
  have h5 : d ^ 2 = 1 := by linear_combination h2
  have h6 : a = d := by linear_combination h1
  rw [h6] at hre
  have h7 : b * d = 0 := by linear_combination -hre
  have h8 : d ≠ 0 := by
    intro h
    rw [h] at h5
    norm_num at h5
  exact ⟨rfl, h6, (mul_eq_zero.1 h7).resolve_right h8, h5⟩

/-- A multiple of the identity matrix is the identity map. -/
theorem IsMob.eq_one {γ : Plane ≃ₜ Plane} {d : ℝ} (h : IsMob γ d 0 0 d) (hd : d ^ 2 = 1) : γ = 1 := by
  refine Homeomorph.ext fun w => Subtype.ext (Prod.ext ?_ ?_)
  · change (γ w).1.1 = w.1.1
    linear_combination h.re w + (w.1.1 - (γ w).1.1) * hd
  · change (γ w).1.2 = w.1.2
    linear_combination h.im w - (γ w).1.2 * hd

/-- An odd integer whose square is at most one has square one. -/
theorem sq_eq_one_of_odd {x w : ℤ} (h : x = 2 * w + 1) (h1 : x ^ 2 ≤ 1) : x ^ 2 = 1 := by
  have h2 : x ≤ 1 := by
    by_contra hc
    have h3 : 2 ≤ x := by omega
    nlinarith
  have h3 : -1 ≤ x := by
    by_contra hc
    have h4 : x ≤ -2 := by omega
    nlinarith
  rcases (by omega : x = 1 ∨ x = -1) with rfl | rfl <;> norm_num

/-- **The action is free.** -/
theorem eq_one_of_apply_eq {γ : Plane ≃ₜ Plane} (hγ : γ ∈ surfaceGroup) {z : Plane}
    (h : γ z = z) : γ = 1 := by
  obtain ⟨k, hk⟩ := hγ
  obtain ⟨r, t, s, q, hm⟩ := entries_of_word hk
  have him := hm.im z
  have hre := hm.re z
  rw [h] at him hre
  have hdet := hm.det
  obtain ⟨h1, h2⟩ := fixed_aux hdet z.2 him hre
  -- half of the trace is an odd integer
  have e1 : (r : ℝ) + q = 2 * ((t + k) * s - r * q) := by
    push_cast at hdet
    linear_combination (1 / 2 : ℝ) * hdet
  have e2 : r + q = 2 * ((t + k) * s - r * q) := by exact_mod_cast e1
  have e3 : 2 * (s : ℝ) * z.1.1 + (2 * q + 1 + s) = ((r + q + 1 : ℤ) : ℝ) := by
    push_cast
    linear_combination (-1 / 2 : ℝ) * h1
  have e4 : (r + q + 1) ^ 2 ≤ 1 := by
    have h3 : ((r + q + 1 : ℤ) : ℝ) ^ 2 ≤ 1 := by
      rw [← e3]
      linarith [sq_nonneg (2 * (s : ℝ) * z.1.2)]
    exact_mod_cast h3
  have e5 : (r + q + 1) ^ 2 = 1 := sq_eq_one_of_odd (w := (t + k) * s - r * q) (by rw [e2]) e4
  have e6 : (2 * (s : ℝ) * z.1.1 + (2 * q + 1 + s)) ^ 2 = 1 := by
    rw [e3]
    exact_mod_cast e5
  obtain ⟨c0, a0, b0, d0⟩ := fixed_aux' z.2 hre h1 h2 e6
  exact (hm.congr a0 b0 c0 rfl).eq_one d0

/-! ### The surface group as an acting group -/

theorem surfaceGroup_smul_def (γ : surfaceGroup) (z : Plane) : γ • z = γ.1 z := rfl

instance : ContinuousConstSMul surfaceGroup Plane := ⟨fun γ => γ.1.continuous⟩

theorem eq_one_of_smul_eq {γ : surfaceGroup} {z : Plane} (h : γ • z = z) : γ = 1 :=
  Subtype.ext (eq_one_of_apply_eq γ.2 h)

theorem par_ne_turn (j : ℤ) (h : j ≠ 0) : Letter.par ≠ Letter.turn j h := fun e => nomatch e

/-- The group of the surface is free. -/
instance : IsFreeGroup surfaceGroup := by
  have h1 : (1 : ℤ) ≠ 0 := one_ne_zero
  have h2 : (2 : ℤ) ≠ 0 := two_ne_zero
  have : Nontrivial {i : Letter // i ≠ Letter.turn 1 h1} :=
    ⟨⟨⟨.par, par_ne_turn 1 h1⟩, ⟨.turn 2 h2, fun e => by
      have e' := Letter.turn.inj e
      omega⟩, fun e => par_ne_turn 2 h2 (congrArg Subtype.val e)⟩⟩
  exact isFreeGroup_evenGroup (L := letters) (o := .turn 1 h1) rfl outerPoint_not_mem

/-- The element of the surface group that belongs to the `n`-th circle. -/
noncomputable def circleGen (n : ℕ) : surfaceGroup := ⟨circleElt n, circleElt_mem n⟩

/-- The sign of a multiple by a negative number and a quotient by a positive one. -/
theorem sign_height {k a v h : ℝ} (hk : k < 0) (hv : 0 < v) (e : h = k * (a / v)) :
    (0 < h ↔ a < 0) ∧ (h < 0 ↔ 0 < a) ∧ (h = 0 ↔ a = 0) := by
  have h1 : (0 < h ↔ a < 0) ∧ (h < 0 ↔ 0 < a) := by
    rw [e]
    constructor
    · constructor
      · intro h0
        by_contra h2
        have h3 := mul_nonneg (neg_nonneg.2 hk.le) (div_nonneg (not_lt.1 h2) hv.le)
        linarith
      · intro h0
        exact mul_pos_of_neg_of_neg hk (div_neg_of_neg_of_pos h0 hv)
    · constructor
      · intro h0
        by_contra h2
        have h3 := mul_nonneg_of_nonpos' hk.le
          (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h2) hv.le)
        linarith
      · intro h0
        exact mul_neg_of_neg_of_pos hk (div_pos h0 hv)
  refine ⟨h1.1, h1.2, ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · rcases lt_trichotomy a 0 with h2 | h2 | h2
    · exact absurd h0 (h1.1.2 h2).ne'
    · exact h2
    · exact absurd h0 (h1.2.2 h2).ne
  · rw [e, h0, zero_div, mul_zero]

/-- **The `n`-th circle as a line.** The chart makes the axis straight and the generator a unit
translation, and all other translates of the axis are disjoint from it. The points inside the circle lie
above the line. -/
theorem exists_line {n : ℕ} (hn : 1 ≤ n) : ∃ χ : Plane ≃ₜ ℝ × ℝ,
    (∀ z, χ (circleGen n • z) = ((χ z).1 + 1, (χ z).2)) ∧
    (∀ g : surfaceGroup, g ∉ Subgroup.zpowers (circleGen n) → ∀ z, (χ z).2 = 0 → (χ (g • z)).2 ≠ 0) ∧
    ∀ z, (0 < (χ z).2 ↔ side (rgt n 0) (lft n 0) z < 0) ∧
      ((χ z).2 < 0 ↔ 0 < side (rgt n 0) (lft n 0) z) ∧ ((χ z).2 = 0 ↔ z ∈ arc n 0) := by
  obtain ⟨χ, k, hk, h1, h2⟩ := exists_axis_chart hn
  have h3 : ∀ z, (0 < (χ z).2 ↔ side (rgt n 0) (lft n 0) z < 0) ∧
      ((χ z).2 < 0 ↔ 0 < side (rgt n 0) (lft n 0) z) ∧ ((χ z).2 = 0 ↔ z ∈ arc n 0) := by
    intro z
    obtain ⟨a, b, c⟩ := sign_height hk z.2 (h2 z)
    exact ⟨a, b, c.trans mem_axis_iff.symm⟩
  refine ⟨χ, h1, fun g hg z hz h => ?_, h3⟩
  have hg' : g.1 ∉ Subgroup.zpowers (circleElt n) := by
    rintro ⟨t, ht⟩
    exact hg ⟨t, Subtype.ext ht⟩
  exact axis_disjoint hn g.2 hg' ((h3 z).2.2.1 hz) ((h3 (g • z)).2.2.1 h)

/-- Circles of different levels have no common translate. -/
theorem level_smul_not_mem {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : n ≠ m) (g : surfaceGroup)
    {z : Plane} (hz : z ∈ arc n 0) : g • z ∉ arc m 0 := by
  intro hz'
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact levels_smul_ne hn h1 (evenGroup_le (L := letters) g.2) hz hz' rfl
  · refine levels_smul_ne hm h1 (evenGroup_le (L := letters) (g⁻¹).2) hz' hz ?_
    change g⁻¹ • g • z = z
    exact inv_smul_smul g z

end GroupApproximation.LochNess.PingPong
