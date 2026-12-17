import GroupApproximation.RandomWord.Basic

/-!
# The end point of a random word

Independent letters are drawn one after the other.  How likely is it that some beginning of the
sequence has exactly a given duration and a given displacement, and how likely is it that the
displacement is large?

* `hit_even_ge`: if defects are rare and the letters have a mirror, then the point with duration
  `2 * T` and displacement `0` is visited with probability at least `1 / (40 * T + 12)`.
  `prob_mul_hit_le` moves the end point by one letter.
* `mean_exp_le`, `tail_le`, `tail_abs_le`: exponential bounds for the displacement.
* `two_sub_le_mean_one`: every duration is the end of a letter with probability at least
  `2 - ∑ a, prob a * dur a`.
* `mean_abs_displacement_le`: the mean of the absolute displacement grows at most linearly.
* `sum_hit_mul_hit_le`: cutting a word in two.

The true size of the first probability is `T ^ (-1/2)`, by the local limit theorem.  A bound of
order `1 / T` is enough for the applications, and it has a short proof: cut the word in the middle.
By the mirror, both halves have the same law up to the sign of the displacement, and by the
Cauchy-Schwarz inequality they meet with probability at least `1 / T`, because the displacement of
one half takes only about `T` values.  That a given duration is often the end of a letter follows
from the renewal equation (`renewals_eq`).  All of this is standard, and proved here in full.

The mirror (`IsMirror`) is a hypothesis: whoever uses the lower bound has to give an involution of
the letters that changes the sign of the displacement.
-/

set_option autoImplicit false

open Finset

namespace RandomWord.Alphabet

variable {D : Type*} [Fintype D] (P : Alphabet D)

/-- Leaving out the condition on the duration makes a sum of nonnegative terms larger. -/
theorem sum_dur_le_le (T : ℕ) {g : Letter D → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑ a with P.dur a ≤ T, g a ≤ ∑ a, g a :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ ↦ hg a

/-! ## Exponential bounds -/

/-- **Exponential moments of the displacement.** -/
theorem mean_exp_le {u l : ℝ}
    (h : ∑ a, P.prob a * Real.exp (u * P.disp a - l * P.dur a) ≤ 1) (T : ℕ) :
    (P.mean T fun w ↦ Real.exp (u * P.displacement w)) ≤ Real.exp (l * T) := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · refine (P.mean_zero _).le.trans ?_
      simp
    · rw [P.mean_of_pos hT]
      have h1 : ∀ a ∈ univ.filter fun a ↦ P.dur a ≤ T,
          P.prob a * (P.mean (T - P.dur a) fun w ↦ Real.exp (u * P.displacement (a :: w))) ≤
            P.prob a * Real.exp (u * P.disp a - l * P.dur a) * Real.exp (l * T) := by
        intro a ha
        have h2 : P.dur a ≤ T := (mem_filter.1 ha).2
        have h3 := P.one_le_dur a
        have h4 := ih (T - P.dur a) (by omega)
        have h5 : (P.mean (T - P.dur a) fun w ↦ Real.exp (u * P.displacement (a :: w))) =
            Real.exp (u * P.disp a) *
              P.mean (T - P.dur a) fun w ↦ Real.exp (u * P.displacement w) := by
          rw [← P.mean_const_mul]
          refine P.mean_congr fun w _ ↦ ?_
          rw [P.displacement_cons, Int.cast_add, mul_add, Real.exp_add]
        rw [h5, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (P.prob_nonneg a)
        refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_add, ← Real.exp_add, Nat.cast_sub h2]
        congr 1
        ring
      have h2 : ∑ a with P.dur a ≤ T,
          P.prob a * Real.exp (u * P.disp a - l * P.dur a) * Real.exp (l * T) ≤
            ∑ a, P.prob a * Real.exp (u * P.disp a - l * P.dur a) * Real.exp (l * T) :=
        P.sum_dur_le_le T fun a ↦ mul_nonneg (mul_nonneg (P.prob_nonneg a)
          (Real.exp_pos _).le) (Real.exp_pos _).le
      refine (sum_le_sum h1).trans (h2.trans ?_)
      rw [← sum_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le h

/-- The hypothesis of `mean_exp_le`, for rare defects. -/
theorem sum_exp_le_one {u l : ℝ} (hl : 0 ≤ l)
    (h : 2 * P.prob .plus * Real.cosh u * Real.exp (-l) + P.defectSum |u| ≤ 1) :
    ∑ a, P.prob a * Real.exp (u * P.disp a - l * P.dur a) ≤ 1 := by
  refine le_trans ?_ h
  rw [Letter.sum_eq, P.prob_minus, P.disp_plus, P.disp_minus, P.dur_plus, P.dur_minus]
  refine add_le_add (le_of_eq ?_) (sum_le_sum fun d _ ↦ ?_)
  · have h1 : Real.exp (u * ((1 : ℤ) : ℝ) - l * ((1 : ℕ) : ℝ)) = Real.exp u * Real.exp (-l) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Real.exp (u * ((-1 : ℤ) : ℝ) - l * ((1 : ℕ) : ℝ)) =
        Real.exp (-u) * Real.exp (-l) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2, Real.cosh_eq]
    ring
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (P.prob_nonneg _)
    have h1 : (|(P.disp (.defect d) : ℝ)|) ≤ P.size (.defect d) := by
      exact_mod_cast P.abs_disp_le_size (.defect d)
    have h2 : u * P.disp (.defect d) ≤ |u| * |(P.disp (.defect d) : ℝ)| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h3 : |u| * |(P.disp (.defect d) : ℝ)| ≤ |u| * P.size (.defect d) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg u)
    have h4 : 0 ≤ l * P.dur (.defect d) := mul_nonneg hl (Nat.cast_nonneg _)
    linarith

/-- **Large displacements are unlikely**, in one direction. -/
theorem tail_le {u l : ℝ} (hu : 0 ≤ u)
    (h : ∑ a, P.prob a * Real.exp (u * P.disp a - l * P.dur a) ≤ 1) (T : ℕ) (x : ℝ) :
    (P.mean T fun w ↦ if x ≤ P.displacement w then 1 else 0) ≤ Real.exp (l * T - u * x) := by
  have h1 : (P.mean T fun w ↦ if x ≤ P.displacement w then 1 else 0) ≤
      P.mean T fun w ↦ Real.exp (-(u * x)) * Real.exp (u * P.displacement w) := by
    refine P.mean_le_mean fun w _ ↦ ?_
    split_ifs with hx
    · rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h2 := mul_le_mul_of_nonneg_left hx hu
      linarith
    · exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  refine h1.trans ?_
  rw [P.mean_const_mul]
  refine (mul_le_mul_of_nonneg_left (P.mean_exp_le h T) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Large displacements are unlikely**, in both directions, for rare defects. -/
theorem tail_abs_le {u l : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l)
    (h : 2 * P.prob .plus * Real.cosh u * Real.exp (-l) + P.defectSum |u| ≤ 1) (T : ℕ) (x : ℝ) :
    (P.mean T fun w ↦ if x ≤ |(P.displacement w : ℝ)| then 1 else 0) ≤
      2 * Real.exp (l * T - u * x) := by
  have h2 := P.mean_exp_le (P.sum_exp_le_one hl h) T
  have h3 := P.mean_exp_le (P.sum_exp_le_one (u := -u) hl (by rwa [Real.cosh_neg, abs_neg])) T
  have h4 : (P.mean T fun w ↦ if x ≤ |(P.displacement w : ℝ)| then 1 else 0) ≤
      P.mean T fun w ↦ Real.exp (-(u * x)) *
        (Real.exp (u * P.displacement w) + Real.exp (-u * P.displacement w)) := by
    refine P.mean_le_mean fun w _ ↦ ?_
    split_ifs with hx
    · have h5 := mul_le_mul_of_nonneg_left hx hu
      have h6 := Real.exp_abs_le (u * P.displacement w)
      rw [abs_mul, abs_of_nonneg hu, ← neg_mul] at h6
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      linarith
    · exact (mul_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))).le
  refine h4.trans ?_
  rw [P.mean_const_mul, P.mean_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (Real.exp_pos _).le).trans (le_of_eq ?_)
  have h7 : Real.exp (l * T - u * x) = Real.exp (-(u * x)) * Real.exp (l * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h7]
  ring

/-! ## The probability that a given duration is the end of a letter -/

theorem mean_one_le_one (T : ℕ) : (P.mean T fun _ ↦ 1) ≤ 1 := by
  have h := P.mean_exp_le (u := 0) (l := 0) (by simp [P.sum_prob]) T
  simpa using h

theorem mean_const_le {c : ℝ} (hc : 0 ≤ c) (T : ℕ) : (P.mean T fun _ ↦ c) ≤ c := by
  have h := P.mean_const_mul T c fun _ ↦ 1
  simp only [mul_one] at h
  rw [h]
  exact mul_le_of_le_one_right hc (P.mean_one_le_one T)

/-- The mean number of the durations below `n` that are the end of a letter; `0` counts. -/
noncomputable def renewals (n : ℕ) : ℝ :=
  ∑ s ∈ range n, P.mean s fun _ ↦ 1

theorem renewals_zero : P.renewals 0 = 0 := by
  rw [renewals, sum_range_zero]

theorem renewals_succ (n : ℕ) : P.renewals (n + 1) = P.renewals n + P.mean n fun _ ↦ 1 := by
  rw [renewals, renewals, sum_range_succ]

theorem renewals_le (m k : ℕ) : P.renewals m ≤ P.renewals (m - k) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    rcases Nat.eq_zero_or_pos (m - k) with h | h
    · rw [h, show m - (k + 1) = 0 by omega, Nat.cast_add_one]
      linarith
    · have h1 : m - k = m - (k + 1) + 1 := by omega
      have h2 := P.mean_one_le_one (m - (k + 1))
      rw [h1, P.renewals_succ, Nat.cast_add_one]
      linarith

/-- The renewal equation: look at the first letter. -/
theorem renewals_eq (n : ℕ) :
    P.renewals (n + 1) = 1 + ∑ a, P.prob a * P.renewals (n + 1 - P.dur a) := by
  induction n with
  | zero =>
    have h : ∑ a, P.prob a * P.renewals (0 + 1 - P.dur a) = 0 := sum_eq_zero fun a _ ↦ by
      have h1 := P.one_le_dur a
      rw [show 0 + 1 - P.dur a = 0 by omega, P.renewals_zero, mul_zero]
    rw [h, P.renewals_succ, P.renewals_zero, P.mean_zero, add_comm]
  | succ n ih =>
    rw [P.renewals_succ (n + 1), P.mean_of_pos (by omega : 0 < n + 1), sum_filter, ih,
      add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · rw [show n + 1 + 1 - P.dur a = n + 1 - P.dur a + 1 by omega, P.renewals_succ, mul_add]
    · rw [show n + 1 + 1 - P.dur a = 0 by omega, show n + 1 - P.dur a = 0 by omega, add_zero]

/-- **Every duration is often the end of a letter**, if the mean duration of a letter is well below
`2`. -/
theorem two_sub_le_mean_one (T : ℕ) :
    2 - ∑ a, P.prob a * P.dur a ≤ P.mean T fun _ ↦ 1 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = P.mean T fun _ ↦ 1 := ⟨_, rfl⟩
  rw [← hr]
  have h1 := P.renewals_eq T
  have h2 : ∀ a, P.renewals (T + 1) ≤
      P.renewals (T + 1 - P.dur a) + (r + (P.dur a - 1)) := fun a ↦ by
    have h3 := P.one_le_dur a
    have h4 := P.renewals_le T (P.dur a - 1)
    rw [show T - (P.dur a - 1) = T + 1 - P.dur a by omega, Nat.cast_sub h3, Nat.cast_one] at h4
    have h5 := P.renewals_succ T
    rw [← hr] at h5
    linarith
  have h3 : ∑ a, P.prob a * P.renewals (T + 1) ≤
      ∑ a, P.prob a * (P.renewals (T + 1 - P.dur a) + (r + (P.dur a - 1))) :=
    sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h2 a) (P.prob_nonneg a)
  have h4 : ∑ a, P.prob a * (P.renewals (T + 1 - P.dur a) + (r + (P.dur a - 1))) =
      ∑ a, P.prob a * P.renewals (T + 1 - P.dur a) +
        ((r - 1) + ∑ a, P.prob a * P.dur a) := by
    calc ∑ a, P.prob a * (P.renewals (T + 1 - P.dur a) + (r + (P.dur a - 1)))
        = ∑ a, (P.prob a * P.renewals (T + 1 - P.dur a) +
            (P.prob a * (r - 1) + P.prob a * P.dur a)) := sum_congr rfl fun a _ ↦ by ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← sum_mul, P.sum_prob, one_mul]
  rw [← sum_mul, P.sum_prob, one_mul, h4] at h3
  linarith

/-- **The mean of the absolute displacement grows at most linearly.** -/
theorem mean_abs_displacement_le (T : ℕ) :
    (P.mean T fun w ↦ |(P.displacement w : ℝ)|) ≤ (∑ a, P.prob a * |(P.disp a : ℝ)|) * T := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ a, P.prob a * |(P.disp a : ℝ)| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact sum_nonneg fun a _ ↦ mul_nonneg (P.prob_nonneg a) (abs_nonneg _)
  rw [← hM]
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · refine (P.mean_zero _).le.trans ?_
      simp
    · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      rw [P.mean_of_pos hT]
      have h1 : ∀ a ∈ univ.filter fun a ↦ P.dur a ≤ T,
          P.prob a * (P.mean (T - P.dur a) fun w ↦ |(P.displacement (a :: w) : ℝ)|) ≤
            P.prob a * |(P.disp a : ℝ)| + P.prob a * (M * (T - 1)) := by
        intro a ha
        have h2 : P.dur a ≤ T := (mem_filter.1 ha).2
        have h3 := P.one_le_dur a
        have h4 := ih (T - P.dur a) (by omega)
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (P.prob_nonneg a)
        have h5 : (P.mean (T - P.dur a) fun w ↦ |(P.displacement (a :: w) : ℝ)|) ≤
            P.mean (T - P.dur a) fun w ↦ |(P.disp a : ℝ)| + |(P.displacement w : ℝ)| := by
          refine P.mean_le_mean fun w _ ↦ ?_
          rw [P.displacement_cons, Int.cast_add]
          exact abs_add_le _ _
        refine h5.trans ?_
        rw [P.mean_add]
        refine add_le_add (P.mean_const_le (abs_nonneg _) _) (h4.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ hM0
        have h6 : (1 : ℝ) ≤ P.dur a := by exact_mod_cast h3
        rw [Nat.cast_sub h2]
        linarith
      have h2 : ∑ a with P.dur a ≤ T,
          (P.prob a * |(P.disp a : ℝ)| + P.prob a * (M * ((T : ℝ) - 1))) ≤
            ∑ a, (P.prob a * |(P.disp a : ℝ)| + P.prob a * (M * ((T : ℝ) - 1))) :=
        P.sum_dur_le_le T fun a ↦ add_nonneg
          (mul_nonneg (P.prob_nonneg a) (abs_nonneg _))
          (mul_nonneg (P.prob_nonneg a) (mul_nonneg hM0 (by linarith)))
      refine (sum_le_sum h1).trans (h2.trans (le_of_eq ?_))
      rw [sum_add_distrib, ← sum_mul, P.sum_prob, ← hM]
      ring

/-! ## Cutting a word -/

theorem sum_hit_mul (T : ℕ) (F : Finset ℤ) (c : ℤ → ℝ) :
    ∑ y ∈ F, P.hit T y * c y =
      P.mean T fun w ↦ if P.displacement w ∈ F then c (P.displacement w) else 0 := by
  simp only [hit, wordsTo, mean, sum_filter, sum_mul, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun w _ ↦ sum_ite_eq F (P.displacement w) fun y ↦ P.weight w * c y

theorem sum_hit (T : ℕ) (F : Finset ℤ) :
    ∑ y ∈ F, P.hit T y = P.mean T fun w ↦ if P.displacement w ∈ F then 1 else 0 := by
  have h := P.sum_hit_mul T F fun _ ↦ 1
  simpa only [mul_one] using h

/-- **Cutting a word in two.**  One way to have duration `T₁ + T₂` and displacement `Y` is to visit
a point with duration `T₁` on the way. -/
theorem sum_hit_mul_hit_le (T₁ T₂ : ℕ) (Y : ℤ) (F : Finset ℤ) :
    ∑ y ∈ F, P.hit T₁ y * P.hit T₂ (Y - y) ≤ P.hit (T₁ + T₂) Y := by
  have h1 : (P.mean T₁ fun u ↦ if P.displacement u ∈ F then P.hit T₂ (Y - P.displacement u) else 0)
      ≤ P.mean T₁ fun u ↦ P.hit T₂ (Y - P.displacement u) := by
    refine P.mean_le_mean fun u _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact P.hit_nonneg _ _
  have h2 : (P.mean T₁ fun u ↦ P.hit T₂ (Y - P.displacement u)) =
      ∑ u ∈ P.words T₁, ∑ v ∈ P.words T₂,
        if P.displacement (u ++ v) = Y then P.weight (u ++ v) else 0 := by
    change ∑ u ∈ P.words T₁, P.weight u * P.hit T₂ (Y - P.displacement u) = _
    refine sum_congr rfl fun u _ ↦ ?_
    rw [hit, wordsTo, sum_filter, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [P.displacement_append, P.weight_append, mul_ite, mul_zero]
    exact if_congr eq_sub_iff_add_eq' rfl rfl
  have h3 := P.sum_append_le T₁ T₂ (f := fun w ↦ if P.displacement w = Y then P.weight w else 0)
    fun w ↦ by
      change 0 ≤ if P.displacement w = Y then P.weight w else 0
      split_ifs
      · exact P.weight_nonneg w
      · exact le_rfl
  refine (P.sum_hit_mul T₁ F fun y ↦ P.hit T₂ (Y - y)).le.trans ?_
  refine h1.trans (h2.le.trans (h3.trans (le_of_eq ?_)))
  rw [hit, wordsTo, sum_filter]

/-- One more letter at the beginning. -/
theorem prob_mul_hit_le (a : Letter D) (T : ℕ) (Y : ℤ) :
    P.prob a * P.hit T Y ≤ P.hit (P.dur a + T) (P.disp a + Y) := by
  have h1 : P.prob a ≤ P.hit (P.dur a) (P.disp a) := by
    have h2 : [a] ∈ P.wordsTo (P.dur a) (P.disp a) := by simp
    have h3 : P.weight [a] ≤ P.hit (P.dur a) (P.disp a) :=
      single_le_sum (f := P.weight) (fun w _ ↦ P.weight_nonneg w) h2
    rwa [P.weight_cons, P.weight_nil, mul_one] at h3
  have h4 := P.sum_hit_mul_hit_le (P.dur a) T (P.disp a + Y) {P.disp a}
  rw [sum_singleton, add_sub_cancel_left] at h4
  exact (mul_le_mul_of_nonneg_right h1 (P.hit_nonneg T Y)).trans h4

/-! ## The mirror -/

section Mirror

variable {P} {σ : Letter D → Letter D}

theorem IsMirror.duration_map (h : P.IsMirror σ) (w : Word D) :
    P.duration (w.map σ) = P.duration w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, P.duration_cons, P.duration_cons, h.dur_eq, ih]

theorem IsMirror.displacement_map (h : P.IsMirror σ) (w : Word D) :
    P.displacement (w.map σ) = -P.displacement w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, P.displacement_cons, P.displacement_cons, h.disp_eq, ih, neg_add]

theorem IsMirror.weight_map (h : P.IsMirror σ) (w : Word D) :
    P.weight (w.map σ) = P.weight w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, P.weight_cons, P.weight_cons, h.prob_eq, ih]

/-- If the letters have a mirror, then `Y` and `-Y` are equally likely. -/
theorem IsMirror.hit_neg (h : P.IsMirror σ) (T : ℕ) (Y : ℤ) : P.hit T (-Y) = P.hit T Y := by
  have hσ : ∀ w : Word D, (w.map σ).map σ = w := fun w ↦ by
    rw [List.map_map, h.involutive.comp_self, List.map_id]
  unfold hit
  refine sum_nbij' (List.map σ) (List.map σ) ?_ ?_ (fun w _ ↦ hσ w) (fun w _ ↦ hσ w) ?_
  · intro w hw
    rw [P.mem_wordsTo] at hw
    exact P.mem_wordsTo.2 ⟨(h.duration_map w).trans hw.1, by
      rw [h.displacement_map, hw.2, neg_neg]⟩
  · intro w hw
    rw [P.mem_wordsTo] at hw
    exact P.mem_wordsTo.2 ⟨(h.duration_map w).trans hw.1, by rw [h.displacement_map, hw.2]⟩
  · intro w _
    exact (h.weight_map w).symm

end Mirror

/-! ## The lower bound for the end point -/

/-- **The end point.**  Letters with a mirror and with mean duration at most `5 / 4` visit the point
with duration `2 * T` and displacement `0` with probability at least of order `1 / T`. -/
theorem hit_zero_ge {σ : Letter D → Letter D} (h : P.IsMirror σ) {M : ℝ}
    (hM : ∑ a, P.prob a * |(P.disp a : ℝ)| ≤ M) (hE : ∑ a, P.prob a * P.dur a ≤ 5 / 4) (T : ℕ) :
    1 / (4 * (8 * M * T + 3)) ≤ P.hit (2 * T) 0 := by
  have hM0 : 0 ≤ M :=
    (sum_nonneg fun a _ ↦ mul_nonneg (P.prob_nonneg a) (abs_nonneg _)).trans hM
  have hMT : 0 ≤ M * T := mul_nonneg hM0 (Nat.cast_nonneg T)
  -- half the word has displacement at most `R`, with probability at least `1 / 2`
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈4 * (M * T)⌉₊ := ⟨_, rfl⟩
  have hR1 : 4 * (M * T) ≤ (R : ℝ) := by
    rw [hR]
    exact Nat.le_ceil _
  have hR2 : (R : ℝ) < 4 * (M * T) + 1 := by
    rw [hR]
    exact Nat.ceil_lt_add_one (by linarith)
  have hR0 : (0 : ℝ) < R + 1 := by linarith
  obtain ⟨F, hF⟩ : ∃ F : Finset ℤ, F = Icc (-(R : ℤ)) R := ⟨_, rfl⟩
  have hcard : (#F : ℝ) = 2 * R + 1 := by
    rw [hF, Int.card_Icc, show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
    norm_num
  have hmass : 1 / 2 ≤ ∑ y ∈ F, P.hit T y := by
    have h1 := P.two_sub_le_mean_one T
    have h2 := P.mean_abs_displacement_le T
    have h3 := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) T)
    have h4 : (P.mean T fun _ ↦ 1) ≤ ∑ y ∈ F, P.hit T y +
        1 / ((R : ℝ) + 1) * P.mean T fun w ↦ |(P.displacement w : ℝ)| := by
      rw [P.sum_hit, ← P.mean_const_mul, ← P.mean_add]
      refine P.mean_le_mean fun w _ ↦ ?_
      split_ifs with hw
      · have h5 : 0 ≤ 1 / ((R : ℝ) + 1) * |(P.displacement w : ℝ)| := by positivity
        linarith
      · rw [hF, mem_Icc, ← abs_le, not_le] at hw
        have h5 : (R : ℤ) + 1 ≤ |P.displacement w| := hw
        have h6 : (R : ℝ) + 1 ≤ |(P.displacement w : ℝ)| := by exact_mod_cast h5
        rw [zero_add, one_div_mul_eq_div, le_div_iff₀ hR0, one_mul]
        exact h6
    have h5 : 1 / ((R : ℝ) + 1) * (P.mean T fun w ↦ |(P.displacement w : ℝ)|) ≤ 1 / 4 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hR0]
      linarith
    linarith
  -- two halves with opposite displacements
  have hcut : ∑ y ∈ F, P.hit T y ^ 2 ≤ P.hit (2 * T) 0 := by
    have h1 := P.sum_hit_mul_hit_le T T 0 F
    rw [← two_mul T] at h1
    refine le_trans (le_of_eq (sum_congr rfl fun y _ ↦ ?_)) h1
    rw [zero_sub, h.hit_neg, sq]
  have hcs : (∑ y ∈ F, P.hit T y) ^ 2 ≤ #F * ∑ y ∈ F, P.hit T y ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hcard] at hcs
  have h1 : (1 / 2 : ℝ) ^ 2 ≤ (∑ y ∈ F, P.hit T y) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hmass 2
  have h2 : (2 * (R : ℝ) + 1) * ∑ y ∈ F, P.hit T y ^ 2 ≤ (2 * R + 1) * P.hit (2 * T) 0 :=
    mul_le_mul_of_nonneg_left hcut (by linarith)
  have h3 : (2 * (R : ℝ) + 1) * P.hit (2 * T) 0 ≤ (8 * (M * T) + 3) * P.hit (2 * T) 0 :=
    mul_le_mul_of_nonneg_right (by linarith) (P.hit_nonneg _ _)
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The mean of a quantity that is `1` for the signs and at most the size for a defect. -/
theorem sum_prob_mul_le {g : Letter D → ℝ} (hp : g .plus = 1) (hm : g .minus = 1)
    (hg : ∀ a, g a ≤ P.size a) : ∑ a, P.prob a * g a ≤ 1 + P.defectSum 1 := by
  rw [Letter.sum_eq, hp, hm, P.prob_minus]
  have h1 := P.two_mul_prob_plus_add
  have h2 : 0 ≤ ∑ d, P.prob (.defect d) := sum_nonneg fun d _ ↦ P.prob_nonneg _
  have h3 : ∑ d, P.prob (.defect d) * g (.defect d) ≤ P.defectSum 1 :=
    sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (by
      have h4 := Real.add_one_le_exp (1 * (P.size (.defect d) : ℝ))
      have h5 := hg (.defect d)
      linarith) (P.prob_nonneg _)
  linarith

/-- **The end point, for rare defects.** -/
theorem hit_even_ge {σ : Letter D → Letter D} (h : P.IsMirror σ) (hd : P.defectSum 1 ≤ 1 / 4)
    (T : ℕ) : 1 / (40 * (T : ℝ) + 12) ≤ P.hit (2 * T) 0 := by
  have hs : ∀ a, |(P.disp a : ℝ)| ≤ P.size a := fun a ↦ by
    exact_mod_cast P.abs_disp_le_size a
  have ht : ∀ a, (P.dur a : ℝ) ≤ P.size a := fun a ↦ by
    exact_mod_cast P.dur_le_size a
  have h1 : ∑ a, P.prob a * |(P.disp a : ℝ)| ≤ 5 / 4 :=
    (P.sum_prob_mul_le (g := fun a ↦ |(P.disp a : ℝ)|) (by simp) (by simp) hs).trans
      (by linarith)
  have h2 : ∑ a, P.prob a * (P.dur a : ℝ) ≤ 5 / 4 :=
    (P.sum_prob_mul_le (g := fun a ↦ (P.dur a : ℝ)) (by simp) (by simp) ht).trans
      (by linarith)
  refine le_trans (le_of_eq ?_) (P.hit_zero_ge h h1 h2 T)
  congr 1
  ring

/-- The end point at an odd time, one step up. -/
theorem prob_mul_hit_even_le_one (T : ℕ) :
    P.prob .plus * P.hit (2 * T) 0 ≤ P.hit (2 * T + 1) 1 := by
  have h := P.prob_mul_hit_le .plus (2 * T) 0
  rwa [P.dur_plus, P.disp_plus, add_zero, Nat.add_comm] at h

/-- The end point at an odd time, one step down. -/
theorem prob_mul_hit_even_le_neg_one (T : ℕ) :
    P.prob .plus * P.hit (2 * T) 0 ≤ P.hit (2 * T + 1) (-1) := by
  have h := P.prob_mul_hit_le .minus (2 * T) 0
  rwa [P.dur_minus, P.disp_minus, P.prob_minus, add_zero, Nat.add_comm] at h

end RandomWord.Alphabet
