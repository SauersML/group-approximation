import Mathlib

/-!
# The half turns of the upper half-plane and the group `F`

`turn n` is the rotation by `π` around the point `n + 1/2 + i/2`, the top of the half circle over
`[n, n + 1]`. It exchanges the inside and the outside of this half circle. The group `F` consists of the
products of an even number of these half turns.

* `exists_act_eq`: the half turns carry the domain `Dom` above all half circles over the whole plane.
* `act_mem_dom`: a reduced word that carries a point of `Dom` into `Dom` is empty or a single half turn
  around the half circle on which the point lies (ping-pong).
* `eq_one_of_smul_eq`: `F` acts freely.
-/

open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace GroupApproximation.LochNess.HalfPlane

/-! ### The half turns -/

/-- The half turn around `n + 1/2 + i/2`. -/
def turn (n : ℤ) : SL(2, ℤ) :=
  ⟨!![2 * n + 1, -(2 * n ^ 2 + 2 * n + 1); 2, -(2 * n + 1)], by
    rw [Matrix.det_fin_two_of]
    ring⟩

/-- The square of the distance from `z` to the centre `n + 1/2` of the `n`-th half circle. The half
circle is `nsq n z = 1/4`. -/
def nsq (n : ℤ) (z : ℍ) : ℝ := (z.re - (n + 1 / 2)) ^ 2 + z.im ^ 2

theorem nsq_pos (n : ℤ) (z : ℍ) : 0 < nsq n z :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos z.im_pos 2)

theorem continuous_nsq (n : ℤ) : Continuous (nsq n) := by
  unfold nsq
  fun_prop

theorem sub_center_ne_zero (n : ℤ) (z : ℍ) : (z : ℂ) - ((n + 1 / 2 : ℝ) : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (z.ne_ofReal _)

/-- In the coordinate centred at `n + 1/2` the half turn is `u ↦ -1 / (4 u)`. -/
theorem turn_mul (n : ℤ) (z : ℍ) :
    (((turn n • z : ℍ) : ℂ) - ((n + 1 / 2 : ℝ) : ℂ)) * ((z : ℂ) - ((n + 1 / 2 : ℝ) : ℂ)) =
      ((-(1 / 4) : ℝ) : ℂ) := by
  have h := UpperHalfPlane.coe_specialLinearGroup_apply (turn n) z
  have h00 : turn n 0 0 = 2 * n + 1 := rfl
  have h01 : turn n 0 1 = -(2 * n ^ 2 + 2 * n + 1) := rfl
  have h10 : turn n 1 0 = 2 := rfl
  have h11 : turn n 1 1 = -(2 * n + 1) := rfl
  rw [h00, h01, h10, h11] at h
  simp only [eq_intCast] at h
  push_cast at h
  have hd := sub_center_ne_zero n z
  push_cast at hd
  have e1 : (2 : ℂ) * z + -(2 * n + 1) = 2 * ((z : ℂ) - (n + 1 / 2)) := by ring
  rw [e1, eq_div_iff (mul_ne_zero two_ne_zero hd)] at h
  push_cast
  linear_combination h / 2

theorem turn_re_im (n : ℤ) (z : ℍ) :
    ((turn n • z).re - (n + 1 / 2)) * (z.re - (n + 1 / 2)) - (turn n • z).im * z.im = -(1 / 4) ∧
      ((turn n • z).re - (n + 1 / 2)) * z.im + (turn n • z).im * (z.re - (n + 1 / 2)) = 0 := by
  have h := turn_mul n z
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h1 h2
  exact ⟨h1, h2⟩

theorem nsq_turn_mul (n : ℤ) (z : ℍ) : nsq n (turn n • z) * nsq n z = 1 / 16 := by
  obtain ⟨h1, h2⟩ := turn_re_im n z
  unfold nsq
  linear_combination
    (((turn n • z).re - (n + 1 / 2)) * (z.re - (n + 1 / 2)) - (turn n • z).im * z.im - 1 / 4) * h1 +
      (((turn n • z).re - (n + 1 / 2)) * z.im + (turn n • z).im * (z.re - (n + 1 / 2))) * h2

theorem turn_im_mul (n : ℤ) (z : ℍ) : (turn n • z).im * (4 * nsq n z) = z.im := by
  obtain ⟨h1, h2⟩ := turn_re_im n z
  unfold nsq
  linear_combination 4 * (z.re - (n + 1 / 2)) * h2 - 4 * z.im * h1

theorem turn_re_mul (n : ℤ) (z : ℍ) :
    ((turn n • z).re - (n + 1 / 2)) * (4 * nsq n z) = -(z.re - (n + 1 / 2)) := by
  obtain ⟨h1, h2⟩ := turn_re_im n z
  unfold nsq
  linear_combination 4 * (z.re - (n + 1 / 2)) * h1 + 4 * z.im * h2

/-- On its half circle the half turn is the reflection in the vertical line. -/
theorem turn_of_nsq_eq {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) :
    (turn n • z).re = 2 * n + 1 - z.re ∧ (turn n • z).im = z.im := by
  have h1 := turn_re_mul n z
  have h2 := turn_im_mul n z
  rw [h] at h1 h2
  constructor
  · linarith
  · linarith

theorem turn_turn (n : ℤ) (z : ℍ) : turn n • turn n • z = z := by
  have h1 := turn_mul n z
  have h2 := turn_mul n (turn n • z)
  rw [mul_comm] at h1
  exact UpperHalfPlane.ext (sub_left_inj.mp
    (mul_right_cancel₀ (sub_center_ne_zero n (turn n • z)) (h2.trans h1.symm)))

theorem turn_inv_smul (n : ℤ) (z : ℍ) : (turn n)⁻¹ • z = turn n • z := by
  rw [inv_smul_eq_iff, turn_turn]

/-- The closed half discs are pairwise disjoint. -/
theorem lt_nsq_of_le {m n : ℤ} (hmn : n ≠ m) {z : ℍ} (h : nsq m z ≤ 1 / 4) : 1 / 4 < nsq n z := by
  have hy : 0 < z.im ^ 2 := pow_pos z.im_pos 2
  unfold nsq at h ⊢
  have h1 : z.re - (m + 1 / 2) < 1 / 2 := by nlinarith
  have h2 : -(1 / 2) < z.re - (m + 1 / 2) := by nlinarith
  rcases lt_or_gt_of_ne hmn with h3 | h3
  · have h4 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h3
    have h5 : 1 / 2 < z.re - (n + 1 / 2) := by linarith
    nlinarith
  · have h4 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h3
    have h5 : z.re - (n + 1 / 2) < -(1 / 2) := by linarith
    nlinarith

/-- The part of the upper half-plane above all half circles. -/
def Dom : Set ℍ := {z | ∀ n : ℤ, 1 / 4 ≤ nsq n z}

theorem isClosed_dom : IsClosed Dom := by
  have : Dom = ⋂ n : ℤ, {z | 1 / 4 ≤ nsq n z} := by
    ext z
    simp only [Dom, Set.mem_setOf_eq, Set.mem_iInter]
  rw [this]
  exact isClosed_iInter fun n => isClosed_le continuous_const (continuous_nsq n)

/-- In the strip over `[n, n + 1]` only the `n`-th half circle counts. -/
theorem mem_dom_of_strip {n : ℤ} {z : ℍ} (h1 : (n : ℝ) ≤ z.re) (h2 : z.re ≤ n + 1)
    (h : 1 / 4 ≤ nsq n z) : z ∈ Dom := by
  intro m
  rcases lt_trichotomy m n with h3 | h3 | h3
  · have h4 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h3
    have h5 : 1 / 2 ≤ z.re - (m + 1 / 2) := by linarith
    unfold nsq
    nlinarith [sq_nonneg z.im]
  · rw [h3]
    exact h
  · have h4 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h3
    have h5 : z.re - (m + 1 / 2) ≤ -(1 / 2) := by linarith
    unfold nsq
    nlinarith [sq_nonneg z.im]

theorem strip_of_nsq_le {n : ℤ} {z : ℍ} (h : nsq n z ≤ 1 / 4) : (n : ℝ) ≤ z.re ∧ z.re ≤ n + 1 := by
  have hy : 0 < z.im ^ 2 := pow_pos z.im_pos 2
  unfold nsq at h
  constructor <;> nlinarith

theorem nsq_turn_of_eq {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) : nsq n (turn n • z) = 1 / 4 := by
  have h1 := nsq_turn_mul n z
  rw [h] at h1
  linarith

theorem turn_mem_dom {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) : turn n • z ∈ Dom := by
  have h1 := nsq_turn_of_eq h
  obtain ⟨h2, h3⟩ := strip_of_nsq_le h1.le
  exact mem_dom_of_strip h2 h3 h1.ge

/-! ### Words -/

/-- The product of the half turns in the list `l`, applied to `z`. -/
def act : List ℤ → ℍ → ℍ
  | [], z => z
  | n :: l, z => turn n • act l z

theorem act_append (l l' : List ℤ) (z : ℍ) : act (l ++ l') z = act l (act l' z) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    change turn n • act (l ++ l') z = turn n • act l (act l' z)
    rw [ih]

theorem act_reverse_act (l : List ℤ) (z : ℍ) : act l.reverse (act l z) = z := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [List.reverse_cons, act_append]
    change act l.reverse (turn n • turn n • act l z) = z
    rw [turn_turn, ih]

theorem act_act_reverse (l : List ℤ) (z : ℍ) : act l (act l.reverse z) = z := by
  have h := act_reverse_act l.reverse z
  rwa [List.reverse_reverse] at h

/-- The product of the elements of `l` in `SL(2, ℤ)`, with alternating exponents `1` and `-1`. -/
def alt : Bool → List ℤ → SL(2, ℤ)
  | _, [] => 1
  | true, n :: l => turn n * alt false l
  | false, n :: l => (turn n)⁻¹ * alt true l

theorem alt_smul (l : List ℤ) (b : Bool) (z : ℍ) : alt b l • z = act l z := by
  induction l generalizing b with
  | nil => cases b <;> exact one_smul _ z
  | cons n l ih =>
    cases b
    · change ((turn n)⁻¹ * alt true l) • z = turn n • act l z
      rw [mul_smul, ih, turn_inv_smul]
    · change (turn n * alt false l) • z = turn n • act l z
      rw [mul_smul, ih]

/-- No two neighbours are equal. -/
def Red : List ℤ → Prop
  | [] => True
  | [_] => True
  | m :: n :: l => m ≠ n ∧ Red (n :: l)

theorem Red.tail {n : ℤ} {l : List ℤ} (h : Red (n :: l)) : Red l := by
  cases l with
  | nil => trivial
  | cons m l => exact h.2

/-- Every word can be reduced, and this does not change the parity of its length. -/
theorem exists_red (l : List ℤ) :
    ∃ l', Red l' ∧ l'.length % 2 = l.length % 2 ∧ ∀ b, alt b l = alt b l' := by
  induction l with
  | nil => exact ⟨[], trivial, rfl, fun _ => rfl⟩
  | cons n l ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih
    have h4 : ∀ b, alt b (n :: l) = alt b (n :: l') := by
      intro b
      cases b
      · change (turn n)⁻¹ * alt true l = (turn n)⁻¹ * alt true l'
        rw [h3]
      · change turn n * alt false l = turn n * alt false l'
        rw [h3]
    cases l' with
    | nil =>
      refine ⟨[n], trivial, ?_, h4⟩
      simp only [List.length_cons, List.length_nil] at h2 ⊢
      omega
    | cons m l' =>
      by_cases hnm : n = m
      · subst hnm
        refine ⟨l', h1.tail, ?_, fun b => (h4 b).trans ?_⟩
        · simp only [List.length_cons] at h2 ⊢
          omega
        · cases b
          · exact inv_mul_cancel_left _ _
          · exact mul_inv_cancel_left _ _
      · refine ⟨n :: m :: l', ⟨hnm, h1⟩, ?_, h4⟩
        simp only [List.length_cons] at h2 ⊢
        omega

theorem exists_red_act (l : List ℤ) :
    ∃ l', Red l' ∧ l'.length % 2 = l.length % 2 ∧ ∀ z, act l z = act l' z := by
  obtain ⟨l', h1, h2, h3⟩ := exists_red l
  exact ⟨l', h1, h2, fun z => by rw [← alt_smul l true, h3, alt_smul]⟩

/-- Ping-pong: a reduced word carries `Dom` into the half disc of its first letter. -/
theorem nsq_act_le (l : List ℤ) (n : ℤ) (hl : Red (n :: l)) {d : ℍ} (hd : d ∈ Dom) :
    nsq n (act (n :: l) d) ≤ 1 / 4 ∧ (l ≠ [] → nsq n (act (n :: l) d) < 1 / 4) := by
  induction l generalizing n with
  | nil =>
    refine ⟨?_, fun h => absurd rfl h⟩
    change nsq n (turn n • d) ≤ 1 / 4
    have h1 := nsq_turn_mul n d
    have h2 := hd n
    have h3 := nsq_pos n (turn n • d)
    by_contra h4
    nlinarith
  | cons m l ih =>
    have h1 := lt_nsq_of_le hl.1 (ih m hl.2).1
    have h2 := nsq_turn_mul n (act (m :: l) d)
    have h3 := nsq_pos n (turn n • act (m :: l) d)
    have h4 : nsq n (act (n :: m :: l) d) < 1 / 4 := by
      change nsq n (turn n • act (m :: l) d) < 1 / 4
      by_contra h5
      nlinarith
    exact ⟨h4.le, fun _ => h4⟩

/-- A reduced word that carries a point of `Dom` into `Dom` is empty, or a half turn around the half
circle on which the point lies. -/
theorem act_mem_dom {l : List ℤ} (hl : Red l) {d : ℍ} (hd : d ∈ Dom) (h : act l d ∈ Dom) :
    l = [] ∨ ∃ n, l = [n] ∧ nsq n d = 1 / 4 := by
  cases l with
  | nil => exact Or.inl rfl
  | cons n l =>
    right
    obtain ⟨h1, h2⟩ := nsq_act_le l n hl hd
    by_cases h3 : l = []
    · subst h3
      refine ⟨n, rfl, ?_⟩
      have h4 : nsq n (turn n • d) = 1 / 4 := le_antisymm h1 (h n)
      have h5 := nsq_turn_mul n d
      rw [h4] at h5
      linarith
    · exact absurd (h n) (not_le.mpr (h2 h3))

/-- Every point is the image of a point of `Dom` under a word in the half turns. -/
theorem exists_act_eq (z : ℍ) : ∃ l : List ℤ, ∃ d ∈ Dom, act l d = z := by
  obtain ⟨p, ⟨l, rfl⟩, hl⟩ := Filter.Tendsto.exists_within_forall_le
    (s := Set.range fun l : List ℤ => (alt true l : SL(2, ℤ)) 1) ⟨_, [], rfl⟩
    (ModularGroup.tendsto_normSq_coprime_pair z)
  have him : ∀ l' : List ℤ, (act l' z).im ≤ (act l z).im := by
    intro l'
    have h1 := hl _ ⟨l', rfl⟩
    rw [← alt_smul l' true, ← alt_smul l true, ModularGroup.im_smul_eq_div_normSq,
      ModularGroup.im_smul_eq_div_normSq]
    refine div_le_div_of_nonneg_left z.im_pos.le
      (UpperHalfPlane.normSq_denom_pos _ z.im_ne_zero) ?_
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
    exact h1
  refine ⟨l.reverse, act l z, fun n => ?_, act_reverse_act l z⟩
  by_contra h
  rw [not_le] at h
  have h1 : (turn n • act l z).im ≤ (act l z).im := him (n :: l)
  have h2 := turn_im_mul n (act l z)
  have h3 := (turn n • act l z).im_pos
  nlinarith

/-! ### The group `F` -/

/-- The group of all products of an even number of half turns: the subgroup of `SL(2, ℤ)` generated by
the elements `turn m * (turn n)⁻¹`. -/
def F : Subgroup SL(2, ℤ) := Subgroup.closure {g | ∃ m n : ℤ, g = turn m * (turn n)⁻¹}

theorem alt_mem_F : ∀ l : List ℤ, l.length % 2 = 0 → alt true l ∈ F
  | [], _ => F.one_mem
  | [_], h => absurd h (by simp)
  | m :: n :: l, h => by
    have h1 : alt true (m :: n :: l) = turn m * (turn n)⁻¹ * alt true l :=
      (mul_assoc _ _ _).symm
    rw [h1]
    refine F.mul_mem (Subgroup.subset_closure ⟨m, n, rfl⟩) (alt_mem_F l ?_)
    simp only [List.length_cons] at h
    omega

theorem exists_alt_of_mem_F {g : SL(2, ℤ)} (hg : g ∈ F) :
    ∃ l : List ℤ, l.length % 2 = 0 ∧ g = alt true l := by
  unfold F at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl, rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨m, n, rfl⟩ := hx
    obtain ⟨l, h1, rfl⟩ := ih
    refine ⟨m :: n :: l, ?_, mul_assoc _ _ _⟩
    simp only [List.length_cons]
    omega
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨m, n, rfl⟩ := hx
    obtain ⟨l, h1, rfl⟩ := ih
    refine ⟨n :: m :: l, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [mul_inv_rev, inv_inv]
      exact mul_assoc _ _ _

/-- The points in the same orbit of `F` are those that differ by an even word. -/
theorem exists_smul_eq_iff_act {z z' : ℍ} :
    (∃ g : F, g • z = z') ↔ ∃ l : List ℤ, l.length % 2 = 0 ∧ act l z = z' := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨l, h1, h2⟩ := exists_alt_of_mem_F g.2
    refine ⟨l, h1, ?_⟩
    rw [← alt_smul l true, ← h2]
    exact hg
  · rintro ⟨l, h1, h2⟩
    exact ⟨⟨alt true l, alt_mem_F l h1⟩, (alt_smul l true z).trans h2⟩

theorem lt_nsq_I (n : ℤ) : 1 / 4 < nsq n UpperHalfPlane.I := by
  unfold nsq
  rw [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  nlinarith [sq_nonneg ((0 : ℝ) - (n + 1 / 2))]

/-- An even word with a fixed point is the identity: `F` acts freely. -/
theorem eq_one_of_smul_eq {g : SL(2, ℤ)} (hg : g ∈ F) {z : ℍ} (h : g • z = z) : g = 1 := by
  obtain ⟨l₀, hl₀, rfl⟩ := exists_alt_of_mem_F hg
  obtain ⟨l, hl, hlp, hlg⟩ := exists_red l₀
  rw [hlg] at h ⊢
  rw [alt_smul] at h
  obtain ⟨m, d, hd, rfl⟩ := exists_act_eq z
  -- the conjugate word fixes a point of `Dom`, so it is empty after reduction
  obtain ⟨w, hw, hwp, hwa⟩ := exists_red_act (m.reverse ++ (l ++ m))
  have h1 : act w d = d := by
    rw [← hwa, act_append, act_append, h, act_reverse_act]
  have h2 : w = [] := by
    rcases act_mem_dom hw hd (by rw [h1]; exact hd) with h3 | ⟨n, h3, -⟩
    · exact h3
    · exfalso
      rw [h3] at hwp
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hwp
      omega
  subst h2
  -- so the word acts trivially everywhere, in particular at `i`
  have h3 : act l UpperHalfPlane.I = UpperHalfPlane.I := by
    have h4 := hwa (act m.reverse UpperHalfPlane.I)
    rw [act_append, act_append, act_act_reverse] at h4
    have h5 := congrArg (act m) h4
    rw [act_act_reverse] at h5
    exact h5.trans (act_act_reverse m _)
  have hI : UpperHalfPlane.I ∈ Dom := fun n => (lt_nsq_I n).le
  rcases act_mem_dom hl hI (by rw [h3]; exact hI) with h4 | ⟨n, -, h4⟩
  · subst h4
    rfl
  · exact absurd h4 (lt_nsq_I n).ne'

/-! ### The action is a covering space action -/

instance continuousConstSMul_SL : ContinuousConstSMul SL(2, ℤ) ℍ :=
  ⟨fun g => continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)⟩

instance continuousConstSMul_F : ContinuousConstSMul F ℍ :=
  ⟨fun g => continuous_const_smul (g : SL(2, ℤ))⟩

instance properlyDiscontinuousSMul_SL : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    have h1 := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hL
    let j : SL(2, ℤ) → 𝒮ℒ := fun g => ⟨Matrix.SpecialLinearGroup.mapGL ℝ g, g, rfl⟩
    have hj : Function.Injective j := fun a b h =>
      Matrix.SpecialLinearGroup.mapGL_injective (congrArg Subtype.val h)
    exact h1.preimage (f := j) hj.injOn

instance isCancelSMul_F : IsCancelSMul F ℍ where
  right_cancel' g g' z h := by
    have h1 : ((g'⁻¹ * g : F) : SL(2, ℤ)) • z = z := by
      change (g'⁻¹ * g) • z = z
      rw [mul_smul, h, inv_smul_smul]
    have h2 : g'⁻¹ * g = 1 := Subtype.ext (eq_one_of_smul_eq (g'⁻¹ * g : F).2 h1)
    exact (inv_mul_eq_one.mp h2).symm

theorem continuous_act (l : List ℤ) : Continuous (act l) := by
  induction l with
  | nil => exact continuous_id
  | cons n l ih => exact ih.const_smul (turn n)

end GroupApproximation.LochNess.HalfPlane

end
