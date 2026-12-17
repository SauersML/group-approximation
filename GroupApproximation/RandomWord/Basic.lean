import Mathlib

/-!
# Random words with a given duration

A *letter* is one of the two signs `+` and `-`, or a *defect* from a finite set `D`.  Every letter
has a duration, a displacement, a size and a probability; this is an `Alphabet`.  The signs have
duration `1`, displacements `1` and `-1`, and equal probabilities.  A *word* is a list of letters.
Durations, displacements and sizes of the letters are added, probabilities are multiplied.

The words with duration exactly `T` form a finite set `words T`, because every letter has duration
at least `1`.  Independent letters are drawn one after the other; then `mean T f` is the mean of
`f` over the event that `T` is the end of a letter.  It is *not* divided by the probability of this
event, which is `mean T 1`.

* `mem_words`: the word `w` belongs to `words T` if and only if its duration is `T`.
* `sum_words`, `mean_of_pos`: recursion on the first letter.
* `sum_append_le`: words of durations `T₁` and `T₂` can be joined, without repetition.
* `wordsTo T Y`: the words with duration `T` and displacement `Y`; `hit T Y` is their probability.
* `Quiet l w`: the first `l` and the last `l` letters of `w` are signs.
* `quietWords l T Y`: the words in `wordsTo T Y` with quiet ends of length `l`.
* `defectSum κ`: the sum over the defects of `prob * exp (κ * size)`.

Everything here is elementary, and nothing is taken from the literature.
-/

set_option autoImplicit false

open Finset

namespace RandomWord

/-! ## Letters -/

/-- A letter is one of the two signs, or a defect. -/
inductive Letter (D : Type*)
  | plus
  | minus
  | defect (d : D)
  deriving DecidableEq

namespace Letter

variable {D : Type*}

/-- The letters are the defects and two more. -/
def equivOption : Option (Option D) ≃ Letter D where
  toFun
    | none => plus
    | some none => minus
    | some (some d) => defect d
  invFun
    | plus => none
    | minus => some none
    | defect d => some (some d)
  left_inv := by rintro (_ | _ | d) <;> rfl
  right_inv := by rintro (_ | _ | d) <;> rfl

instance [Fintype D] : Fintype (Letter D) :=
  Fintype.ofEquiv _ equivOption

/-- A sum over all letters: the two signs, and then the defects. -/
theorem sum_eq [Fintype D] {M : Type*} [AddCommMonoid M] (f : Letter D → M) :
    ∑ a, f a = f plus + f minus + ∑ d, f (defect d) := by
  rw [← Equiv.sum_comp equivOption f, Fintype.sum_option, Fintype.sum_option, ← add_assoc]
  rfl

/-- Is this letter one of the two signs? -/
def isSign : Letter D → Bool
  | plus => true
  | minus => true
  | defect _ => false

@[simp] theorem isSign_plus : (plus : Letter D).isSign = true := rfl

@[simp] theorem isSign_minus : (minus : Letter D).isSign = true := rfl

@[simp] theorem isSign_defect (d : D) : (defect d).isSign = false := rfl

end Letter

/-- A word is a list of letters. -/
abbrev Word (D : Type*) := List (Letter D)

/-- A word with quiet ends: its first `l` and its last `l` letters are signs. -/
def Quiet {D : Type*} (l : ℕ) (w : Word D) : Prop :=
  (∀ a ∈ w.take l, a.isSign = true) ∧ ∀ a ∈ w.reverse.take l, a.isSign = true

instance {D : Type*} (l : ℕ) (w : Word D) : Decidable (Quiet l w) :=
  inferInstanceAs (Decidable ((∀ a ∈ w.take l, a.isSign = true) ∧
    ∀ a ∈ w.reverse.take l, a.isSign = true))

/-- Durations, displacements, sizes and probabilities of the letters. -/
structure Alphabet (D : Type*) [Fintype D] where
  /-- the duration of a letter -/
  dur : Letter D → ℕ
  /-- the displacement of a letter -/
  disp : Letter D → ℤ
  /-- the size of a letter -/
  size : Letter D → ℕ
  /-- the probability of a letter -/
  prob : Letter D → ℝ
  dur_plus : dur .plus = 1
  dur_minus : dur .minus = 1
  disp_plus : disp .plus = 1
  disp_minus : disp .minus = -1
  size_plus : size .plus = 1
  size_minus : size .minus = 1
  prob_minus : prob .minus = prob .plus
  one_le_dur : ∀ a, 1 ≤ dur a
  dur_le_size : ∀ a, dur a ≤ size a
  abs_disp_le_size : ∀ a, |disp a| ≤ size a
  /-- the end point of a letter can also be reached by signs, as far as parity is concerned -/
  parity : ∀ a, Even ((dur a : ℤ) + disp a)
  prob_nonneg : ∀ a, 0 ≤ prob a
  sum_prob : ∑ a, prob a = 1

namespace Alphabet

attribute [simp] dur_plus dur_minus disp_plus disp_minus size_plus size_minus prob_minus

variable {D : Type*} [Fintype D] (P : Alphabet D)

/-- The two signs and the defects together have probability `1`. -/
theorem two_mul_prob_plus_add : 2 * P.prob .plus + ∑ d, P.prob (.defect d) = 1 := by
  rw [← P.sum_prob, Letter.sum_eq, P.prob_minus, two_mul]

/-- The sum over the defects of `prob * exp (κ * size)`.  That defects are rare is always expressed
by an upper bound for this number. -/
noncomputable def defectSum (κ : ℝ) : ℝ :=
  ∑ d, P.prob (.defect d) * Real.exp (κ * P.size (.defect d))

theorem defectSum_nonneg (κ : ℝ) : 0 ≤ P.defectSum κ :=
  sum_nonneg fun _ _ ↦ mul_nonneg (P.prob_nonneg _) (Real.exp_pos _).le

theorem defectSum_mono {κ κ' : ℝ} (h : κ ≤ κ') : P.defectSum κ ≤ P.defectSum κ' :=
  sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))) (P.prob_nonneg _)

/-- A mirror: an involution of the letters that changes the sign of every displacement and keeps
durations and probabilities. -/
structure IsMirror (σ : Letter D → Letter D) : Prop where
  involutive : Function.Involutive σ
  dur_eq : ∀ a, P.dur (σ a) = P.dur a
  disp_eq : ∀ a, P.disp (σ a) = -P.disp a
  prob_eq : ∀ a, P.prob (σ a) = P.prob a

/-! ## Words -/

/-- The duration of a word. -/
def duration (w : Word D) : ℕ :=
  (w.map P.dur).sum

/-- The displacement of a word. -/
def displacement (w : Word D) : ℤ :=
  (w.map P.disp).sum

/-- The sum of the sizes of the letters of a word. -/
def totalSize (w : Word D) : ℕ :=
  (w.map P.size).sum

/-- The product of the probabilities of the letters of a word. -/
def weight (w : Word D) : ℝ :=
  (w.map P.prob).prod

@[simp] theorem duration_nil : P.duration [] = 0 := rfl

@[simp] theorem displacement_nil : P.displacement [] = 0 := rfl

@[simp] theorem totalSize_nil : P.totalSize [] = 0 := rfl

@[simp] theorem weight_nil : P.weight [] = 1 := rfl

@[simp] theorem duration_cons (a : Letter D) (w : Word D) :
    P.duration (a :: w) = P.dur a + P.duration w := by
  simp [duration]

@[simp] theorem displacement_cons (a : Letter D) (w : Word D) :
    P.displacement (a :: w) = P.disp a + P.displacement w := by
  simp [displacement]

@[simp] theorem totalSize_cons (a : Letter D) (w : Word D) :
    P.totalSize (a :: w) = P.size a + P.totalSize w := by
  simp [totalSize]

@[simp] theorem weight_cons (a : Letter D) (w : Word D) :
    P.weight (a :: w) = P.prob a * P.weight w := by
  simp [weight]

@[simp] theorem duration_append (v w : Word D) :
    P.duration (v ++ w) = P.duration v + P.duration w := by
  simp [duration]

@[simp] theorem displacement_append (v w : Word D) :
    P.displacement (v ++ w) = P.displacement v + P.displacement w := by
  simp [displacement]

@[simp] theorem totalSize_append (v w : Word D) :
    P.totalSize (v ++ w) = P.totalSize v + P.totalSize w := by
  simp [totalSize]

@[simp] theorem weight_append (v w : Word D) :
    P.weight (v ++ w) = P.weight v * P.weight w := by
  simp [weight]

/-- Changing the order of the letters does not change the duration. -/
theorem duration_perm {v w : Word D} (h : v.Perm w) : P.duration v = P.duration w :=
  (h.map P.dur).sum_eq

/-- Changing the order of the letters does not change the displacement. -/
theorem displacement_perm {v w : Word D} (h : v.Perm w) : P.displacement v = P.displacement w :=
  (h.map P.disp).sum_eq

/-- Changing the order of the letters does not change the total size. -/
theorem totalSize_perm {v w : Word D} (h : v.Perm w) : P.totalSize v = P.totalSize w :=
  (h.map P.size).sum_eq

/-- Changing the order of the letters does not change the weight. -/
theorem weight_perm {v w : Word D} (h : v.Perm w) : P.weight v = P.weight w :=
  (h.map P.prob).prod_eq

theorem weight_nonneg (w : Word D) : 0 ≤ P.weight w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [P.weight_cons]
    exact mul_nonneg (P.prob_nonneg a) ih

/-- A word has at most as many letters as its duration says. -/
theorem length_le_duration (w : Word D) : w.length ≤ P.duration w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := P.one_le_dur a
    rw [P.duration_cons, List.length_cons]
    omega

theorem duration_le_totalSize (w : Word D) : P.duration w ≤ P.totalSize w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := P.dur_le_size a
    rw [P.duration_cons, P.totalSize_cons]
    omega

theorem abs_displacement_le_totalSize (w : Word D) : |P.displacement w| ≤ P.totalSize w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [P.displacement_cons, P.totalSize_cons, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (P.abs_disp_le_size a) ih)

theorem even_duration_add_displacement (w : Word D) :
    Even ((P.duration w : ℤ) + P.displacement w) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := (P.parity a).add ih
    rw [add_add_add_comm] at h
    rwa [P.duration_cons, P.displacement_cons, Nat.cast_add]

/-! ## Words with a given duration -/

theorem finite_words (T : ℕ) : {w : Word D | P.duration w = T}.Finite :=
  (List.finite_length_le (Letter D) T).subset fun w hw ↦ by
    have h1 : P.duration w = T := hw
    have h2 := P.length_le_duration w
    change w.length ≤ T
    omega

/-- The words with duration `T`. -/
noncomputable def words (T : ℕ) : Finset (Word D) :=
  (P.finite_words T).toFinset

@[simp] theorem mem_words {T : ℕ} {w : Word D} : w ∈ P.words T ↔ P.duration w = T := by
  rw [words, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

/-- The only word with duration `0` is the empty one. -/
theorem words_zero : P.words 0 = {[]} := by
  ext w
  rw [P.mem_words, mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, P.duration_nil]⟩
  have h1 := P.length_le_duration w
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- **Recursion on the first letter**, for sums over all words with a given duration. -/
theorem sum_words {T : ℕ} (hT : 0 < T) (f : Word D → ℝ) :
    ∑ w ∈ P.words T, f w =
      ∑ a with P.dur a ≤ T, ∑ w ∈ P.words (T - P.dur a), f (a :: w) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun x _ ↦ x.1 :: x.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, w⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_words] at h
    simp only [mem_words, duration_cons]
    omega
  · rintro ⟨a, w⟩ _ ⟨b, v⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro w hw
    rw [P.mem_words] at hw
    cases w with
    | nil =>
      rw [P.duration_nil] at hw
      omega
    | cons a w =>
      rw [P.duration_cons] at hw
      refine ⟨⟨a, w⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_words]
      omega
  · intro _ _
    rfl

/-- If two words have the same duration and are beginnings of the same word, they are equal. -/
theorem append_injective {u u' v v' : Word D} (h : P.duration u = P.duration u')
    (huv : u ++ v = u' ++ v') : u = u' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => exact ⟨rfl, huv⟩
    | cons a u' =>
      have h1 := P.one_le_dur a
      rw [P.duration_nil, P.duration_cons] at h
      omega
  | cons a u ih =>
    cases u' with
    | nil =>
      have h1 := P.one_le_dur a
      rw [P.duration_nil, P.duration_cons] at h
      omega
    | cons b u' =>
      rw [List.cons_append, List.cons_append, List.cons.injEq] at huv
      obtain ⟨rfl, huv⟩ := huv
      rw [P.duration_cons, P.duration_cons] at h
      obtain ⟨h1, h2⟩ := ih (by omega) huv
      exact ⟨by rw [h1], h2⟩

/-- **Joining words.**  Each word with duration `T₁ + T₂` is in at most one way a word with duration
`T₁` followed by one with duration `T₂`. -/
theorem sum_append_le (T₁ T₂ : ℕ) {f : Word D → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ u ∈ P.words T₁, ∑ v ∈ P.words T₂, f (u ++ v) ≤ ∑ w ∈ P.words (T₁ + T₂), f w := by
  classical
  have hinj : Set.InjOn (fun x : Word D × Word D ↦ x.1 ++ x.2)
      (P.words T₁ ×ˢ P.words T₂ : Finset (Word D × Word D)) := by
    rintro ⟨u, v⟩ h ⟨u', v'⟩ h' huv
    rw [mem_coe, mem_product, P.mem_words, P.mem_words] at h h'
    obtain ⟨h1, h2⟩ := P.append_injective (h.1.trans h'.1.symm) huv
    exact Prod.ext h1 h2
  have h1 : ∑ u ∈ P.words T₁, ∑ v ∈ P.words T₂, f (u ++ v) =
      ∑ w ∈ (P.words T₁ ×ˢ P.words T₂).image (fun x : Word D × Word D ↦ x.1 ++ x.2), f w := by
    rw [sum_image hinj, sum_product]
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ ↦ hf w
  intro w hw
  obtain ⟨⟨u, v⟩, h, rfl⟩ := mem_image.1 hw
  have h2 : P.duration u = T₁ ∧ P.duration v = T₂ := by simpa using h
  change u ++ v ∈ P.words (T₁ + T₂)
  rw [P.mem_words, P.duration_append, h2.1, h2.2]

/-! ## Means -/

/-- The mean of `f` over the event that independent letters, drawn one after the other, have a word
with duration exactly `T` as a beginning.  It is not divided by the probability `mean T 1` of this
event. -/
noncomputable def mean (T : ℕ) (f : Word D → ℝ) : ℝ :=
  ∑ w ∈ P.words T, P.weight w * f w

theorem mean_zero (f : Word D → ℝ) : P.mean 0 f = f [] := by
  rw [mean, P.words_zero, sum_singleton, P.weight_nil, one_mul]

/-- **Recursion on the first letter**, for means. -/
theorem mean_of_pos {T : ℕ} (hT : 0 < T) (f : Word D → ℝ) :
    P.mean T f = ∑ a with P.dur a ≤ T, P.prob a * P.mean (T - P.dur a) fun w ↦ f (a :: w) := by
  rw [mean, P.sum_words hT]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mean, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [P.weight_cons, mul_assoc]

theorem mean_nonneg {T : ℕ} {f : Word D → ℝ} (hf : ∀ w ∈ P.words T, 0 ≤ f w) : 0 ≤ P.mean T f :=
  sum_nonneg fun w hw ↦ mul_nonneg (P.weight_nonneg w) (hf w hw)

theorem mean_le_mean {T : ℕ} {f g : Word D → ℝ} (h : ∀ w ∈ P.words T, f w ≤ g w) :
    P.mean T f ≤ P.mean T g :=
  sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (h w hw) (P.weight_nonneg w)

theorem mean_congr {T : ℕ} {f g : Word D → ℝ} (h : ∀ w ∈ P.words T, f w = g w) :
    P.mean T f = P.mean T g :=
  sum_congr rfl fun w hw ↦ by rw [h w hw]

theorem mean_add (T : ℕ) (f g : Word D → ℝ) :
    P.mean T (fun w ↦ f w + g w) = P.mean T f + P.mean T g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_const_mul (T : ℕ) (c : ℝ) (f : Word D → ℝ) :
    P.mean T (fun w ↦ c * f w) = c * P.mean T f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun w _ ↦ by ring

/-! ## Words with given duration and displacement -/

/-- The words with duration `T` and displacement `Y`. -/
noncomputable def wordsTo (T : ℕ) (Y : ℤ) : Finset (Word D) :=
  (P.words T).filter fun w ↦ P.displacement w = Y

@[simp] theorem mem_wordsTo {T : ℕ} {Y : ℤ} {w : Word D} :
    w ∈ P.wordsTo T Y ↔ P.duration w = T ∧ P.displacement w = Y := by
  rw [wordsTo, mem_filter, P.mem_words]

/-- The probability that independent letters, drawn one after the other, visit the point with
duration `T` and displacement `Y`. -/
noncomputable def hit (T : ℕ) (Y : ℤ) : ℝ :=
  ∑ w ∈ P.wordsTo T Y, P.weight w

theorem hit_nonneg (T : ℕ) (Y : ℤ) : 0 ≤ P.hit T Y :=
  sum_nonneg fun w _ ↦ P.weight_nonneg w

theorem hit_eq_mean (T : ℕ) (Y : ℤ) :
    P.hit T Y = P.mean T fun w ↦ if P.displacement w = Y then 1 else 0 := by
  simp only [hit, wordsTo, mean, sum_filter, mul_ite, mul_one, mul_zero]

/-- The words with duration `T`, displacement `Y` and quiet ends of length `l`. -/
noncomputable def quietWords (l T : ℕ) (Y : ℤ) : Finset (Word D) :=
  (P.wordsTo T Y).filter fun w ↦ Quiet l w

@[simp] theorem mem_quietWords {l T : ℕ} {Y : ℤ} {w : Word D} :
    w ∈ P.quietWords l T Y ↔ (P.duration w = T ∧ P.displacement w = Y) ∧ Quiet l w := by
  rw [quietWords, mem_filter, P.mem_wordsTo]

end Alphabet

end RandomWord
