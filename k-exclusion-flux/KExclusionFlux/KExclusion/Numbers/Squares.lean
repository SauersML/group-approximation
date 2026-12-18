/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Rings of neighbour rules, and unit squares of profiles

Heights are whole numbers, one for each place of `ℤ`.  A *rule* tells how high a place is after a
ring there; it looks at the place and its two neighbours, is nondecreasing, commutes with constants,
raises the height by 0 or 1, and doesn't move a place whose right neighbour is not higher (`Rule`).
K-exclusion is an example (`Rule.exclusion`).

*Unit squares.*  Take a profile and two neighbouring places, and raise none, the left one, the right
one, or both.  These four profiles are the corners of a unit square.  After any rings the four
heights at a place differ by at most 1, and influences do not cross: if the right step alone lifts a
place higher than the left step alone, then the left step has no influence at all further to the
right, and the other way round.  This is `Square`, and a ring keeps it (`Square.ringAt`).

*The sign.*  For places `i < j` and a nondecreasing `ψ` the weight of a step from `p` to `p'` is
`(p' j - p j) * ψ (p j - p i)`. The way around a square by the left step first has at most the
weight of the other way (`Square.curl`), and at most the weight of the step across (`Square.diag`).

That influences of neighbours do not cross is the total positivity of products of matrices with
entries next to the diagonal only; here it is said and proved for whole numbers.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion.Numbers

/-! ### Rules and rings -/

/-- A rule for whole heights: `g a b c` is the height after a ring at a place with the height `b`,
whose neighbours have the heights `a` on the left and `c` on the right. -/
structure Rule where
  /-- the height after a ring -/
  g : ℤ → ℤ → ℤ → ℤ
  mono : ∀ {a a' b b' c c' : ℤ}, a ≤ a' → b ≤ b' → c ≤ c' → g a b c ≤ g a' b' c'
  add : ∀ a b c t : ℤ, g (a + t) (b + t) (c + t) = g a b c + t
  le : ∀ a b c : ℤ, b ≤ g a b c
  le_add : ∀ a b c : ℤ, g a b c ≤ b + 1
  stop : ∀ {a b c : ℤ}, c ≤ b → g a b c = b

/-- The rule of K-exclusion for the heights: a place goes up by 1 if it stays at most as high as its
right neighbour and at most `K` higher than its left one.  There are two conventions for profiles
that are not admissible.  Outside the ordered profiles `a` and `c` are replaced by `min a b` and
`max b c`.  And a place that is more than `K` higher than its left neighbour stays, by the outer
maximum, while the rule for real heights would lower it.  On the shift of an admissible profile no
place is more than `K` higher than its left neighbour. -/
def exclusionStep (K : ℕ) (a b c : ℤ) : ℤ :=
  max b (min (b + 1) (min (max b c) (min a b + K)))

namespace Rule

/-- K-exclusion as a rule. -/
def exclusion (K : ℕ) : Rule where
  g := exclusionStep K
  mono := by
    intro a a' b b' c c' ha hb hc
    unfold exclusionStep
    omega
  add := by
    intro a b c t
    unfold exclusionStep
    omega
  le := by
    intro a b c
    unfold exclusionStep
    omega
  le_add := by
    intro a b c
    unfold exclusionStep
    omega
  stop := by
    intro a b c h
    unfold exclusionStep
    omega

variable (G : Rule)

/-- A ring at the place `k`. -/
def ringAt (k : ℤ) (h : ℤ → ℤ) : ℤ → ℤ := fun l ↦
  if l = k then G.g (h (k - 1)) (h k) (h (k + 1)) else h l

/-- Rings at the places of a list, the first one first. -/
def rings : List ℤ → (ℤ → ℤ) → ℤ → ℤ
  | [], h => h
  | k :: l, h => rings l (G.ringAt k h)

theorem ring_self (k : ℤ) (h : ℤ → ℤ) : G.ringAt k h k = G.g (h (k - 1)) (h k) (h (k + 1)) :=
  if_pos rfl

theorem ring_ne {k l : ℤ} (hl : l ≠ k) (h : ℤ → ℤ) : G.ringAt k h l = h l :=
  if_neg hl

theorem ring_mono {p p' : ℤ → ℤ} (h : ∀ l, p l ≤ p' l) (k l : ℤ) :
    G.ringAt k p l ≤ G.ringAt k p' l := by
  by_cases hl : l = k
  · rw [hl, G.ring_self, G.ring_self]
    exact G.mono (h _) (h _) (h _)
  · rw [G.ring_ne hl, G.ring_ne hl]
    exact h l

theorem ring_le_add_one {p p' : ℤ → ℤ} (h : ∀ l, p' l ≤ p l + 1) (k l : ℤ) :
    G.ringAt k p' l ≤ G.ringAt k p l + 1 := by
  by_cases hl : l = k
  · rw [hl, G.ring_self, G.ring_self, ← G.add]
    exact G.mono (h _) (h _) (h _)
  · rw [G.ring_ne hl, G.ring_ne hl]
    exact h l

end Rule

/-! ### Unit squares -/

/-- Four profiles that a unit square can become: `p₀` with no step, `p₁` with the left one, `p₂`
with the right one, `p₃` with both. -/
structure Square (p₀ p₁ p₂ p₃ : ℤ → ℤ) : Prop where
  le₁ : ∀ l, p₀ l ≤ p₁ l
  le₂ : ∀ l, p₀ l ≤ p₂ l
  le₁₃ : ∀ l, p₁ l ≤ p₃ l
  le₂₃ : ∀ l, p₂ l ≤ p₃ l
  top : ∀ l, p₃ l ≤ p₀ l + 1
  /-- Right of a place where the right step counts more, the left step does nothing. -/
  right : ∀ l l', l < l' → p₁ l < p₂ l → p₁ l' = p₀ l' ∧ p₂ l' = p₃ l'
  /-- Left of a place where the left step counts more, the right step does nothing. -/
  left : ∀ l l', l < l' → p₂ l' < p₁ l' → p₂ l = p₀ l ∧ p₁ l = p₃ l

namespace Square

variable {p₀ p₁ p₂ p₃ : ℤ → ℤ}

theorem right' (S : Square p₀ p₁ p₂ p₃) {l l' : ℤ} (hl : l ≤ l') (h : p₁ l < p₂ l) :
    p₁ l' = p₀ l' ∧ p₂ l' = p₃ l' := by
  rcases hl.lt_or_eq with hlt | heq
  · exact S.right l l' hlt h
  · rw [← heq]
    have h₁ := S.le₁ l
    have h₂ := S.le₂₃ l
    have h₃ := S.top l
    omega

theorem left' (S : Square p₀ p₁ p₂ p₃) {l l' : ℤ} (hl : l ≤ l') (h : p₂ l' < p₁ l') :
    p₂ l = p₀ l ∧ p₁ l = p₃ l := by
  rcases hl.lt_or_eq with hlt | heq
  · exact S.left l l' hlt h
  · rw [heq]
    have h₁ := S.le₂ l'
    have h₂ := S.le₁₃ l'
    have h₃ := S.top l'
    omega

/-- **Influences do not cross.**  A ring takes unit squares to unit squares. -/
theorem ringAt (S : Square p₀ p₁ p₂ p₃) (G : Rule) (k : ℤ) :
    Square (G.ringAt k p₀) (G.ringAt k p₁) (G.ringAt k p₂) (G.ringAt k p₃) where
  le₁ := G.ring_mono S.le₁ k
  le₂ := G.ring_mono S.le₂ k
  le₁₃ := G.ring_mono S.le₁₃ k
  le₂₃ := G.ring_mono S.le₂₃ k
  top := G.ring_le_add_one S.top k
  right := by
    intro l l' hl hlt
    by_cases h₁ : l = k
    · -- one of the three places that the ring sees has the same order
      rw [h₁, G.ring_self, G.ring_self] at hlt
      have hne : l' ≠ k := by omega
      rw [G.ring_ne hne, G.ring_ne hne, G.ring_ne hne, G.ring_ne hne]
      by_contra hcon
      have key : ∀ q, q ≤ l' → p₂ q ≤ p₁ q := fun q hq ↦
        not_lt.1 fun h ↦ hcon (S.right' hq h)
      exact absurd hlt (not_lt.2
        (G.mono (key _ (by omega)) (key _ (by omega)) (key _ (by omega))))
    · rw [G.ring_ne h₁, G.ring_ne h₁] at hlt
      by_cases h₂ : l' = k
      · -- the left step changes nothing that the ring sees
        obtain ⟨a₁, a₂⟩ := S.right' (show l ≤ k - 1 by omega) hlt
        obtain ⟨b₁, b₂⟩ := S.right' (show l ≤ k by omega) hlt
        obtain ⟨c₁, c₂⟩ := S.right' (show l ≤ k + 1 by omega) hlt
        rw [h₂]
        constructor
        · rw [G.ring_self, G.ring_self, a₁, b₁, c₁]
        · rw [G.ring_self, G.ring_self, a₂, b₂, c₂]
      · rw [G.ring_ne h₂, G.ring_ne h₂, G.ring_ne h₂, G.ring_ne h₂]
        exact S.right l l' hl hlt
  left := by
    intro l l' hl hlt
    by_cases h₁ : l' = k
    · rw [h₁, G.ring_self, G.ring_self] at hlt
      have hne : l ≠ k := by omega
      rw [G.ring_ne hne, G.ring_ne hne, G.ring_ne hne, G.ring_ne hne]
      by_contra hcon
      have key : ∀ q, l ≤ q → p₁ q ≤ p₂ q := fun q hq ↦
        not_lt.1 fun h ↦ hcon (S.left' hq h)
      exact absurd hlt (not_lt.2
        (G.mono (key _ (by omega)) (key _ (by omega)) (key _ (by omega))))
    · rw [G.ring_ne h₁, G.ring_ne h₁] at hlt
      by_cases h₂ : l = k
      · obtain ⟨a₁, a₂⟩ := S.left' (show k - 1 ≤ l' by omega) hlt
        obtain ⟨b₁, b₂⟩ := S.left' (show k ≤ l' by omega) hlt
        obtain ⟨c₁, c₂⟩ := S.left' (show k + 1 ≤ l' by omega) hlt
        rw [h₂]
        constructor
        · rw [G.ring_self, G.ring_self, a₁, b₁, c₁]
        · rw [G.ring_self, G.ring_self, a₂, b₂, c₂]
      · rw [G.ring_ne h₂, G.ring_ne h₂, G.ring_ne h₂, G.ring_ne h₂]
        exact S.left l l' hl hlt

theorem rings (G : Rule) (L : List ℤ) :
    ∀ {p₀ p₁ p₂ p₃ : ℤ → ℤ}, Square p₀ p₁ p₂ p₃ →
      Square (G.rings L p₀) (G.rings L p₁) (G.rings L p₂) (G.rings L p₃) := by
  induction L with
  | nil => exact fun S ↦ S
  | cons k L ih => exact fun S ↦ ih (S.ringAt G k)

end Square

/-! ### The squares at the start -/

/-- The profile `p` with the heights `u` and `v` at the places `r` and `r + 1`. -/
def two (p : ℤ → ℤ) (r u v : ℤ) : ℤ → ℤ := fun q ↦
  if q = r then u else if q = r + 1 then v else p q

theorem two_left (p : ℤ → ℤ) (r u v : ℤ) : two p r u v r = u :=
  if_pos rfl

theorem two_right (p : ℤ → ℤ) (r u v : ℤ) : two p r u v (r + 1) = v := by
  unfold two
  rw [if_neg (by omega), if_pos rfl]

theorem two_ne {p : ℤ → ℤ} {r u v q : ℤ} (h₁ : q ≠ r) (h₂ : q ≠ r + 1) :
    two p r u v q = p q := by
  unfold two
  rw [if_neg h₁, if_neg h₂]

theorem square_two (p : ℤ → ℤ) (r u v : ℤ) :
    Square (two p r u v) (two p r (u + 1) v) (two p r u (v + 1)) (two p r (u + 1) (v + 1)) where
  le₁ l := by unfold two; split_ifs <;> omega
  le₂ l := by unfold two; split_ifs <;> omega
  le₁₃ l := by unfold two; split_ifs <;> omega
  le₂₃ l := by unfold two; split_ifs <;> omega
  top l := by unfold two; split_ifs <;> omega
  right l l' hl h := by
    have h₁ : l = r + 1 := by
      by_contra hne
      unfold two at h
      split_ifs at h <;> omega
    have h₂ : l' ≠ r := by omega
    have h₃ : l' ≠ r + 1 := by omega
    constructor <;> rw [two_ne h₂ h₃, two_ne h₂ h₃]
  left l l' hl h := by
    have h₁ : l' = r := by
      by_contra hne
      unfold two at h
      split_ifs at h <;> omega
    have h₂ : l ≠ r := by omega
    have h₃ : l ≠ r + 1 := by omega
    constructor <;> rw [two_ne h₂ h₃, two_ne h₂ h₃]

/-! ### The weight of a step -/

/-- The weight of a step from the profile `p` to the profile `p'`. -/
def weight (ψ : ℤ → ℝ) (i j : ℤ) (p p' : ℤ → ℤ) : ℝ :=
  ((p' j - p j : ℤ) : ℝ) * ψ (p j - p i)

variable {ψ : ℤ → ℝ} {i j : ℤ}

theorem weight_of_eq {p p' : ℤ → ℤ} (h : p' j = p j) : weight ψ i j p p' = 0 := by
  rw [weight, h, sub_self, Int.cast_zero, zero_mul]

theorem weight_of_succ {p p' : ℤ → ℤ} (h : p' j = p j + 1) :
    weight ψ i j p p' = ψ (p j - p i) := by
  rw [weight, h, add_sub_cancel_left, Int.cast_one, one_mul]

namespace Square

variable {p₀ p₁ p₂ p₃ : ℤ → ℤ}

/-- **The sign of a unit square.** -/
theorem curl (S : Square p₀ p₁ p₂ p₃) (hψ : Monotone ψ) (hij : i < j) :
    weight ψ i j p₀ p₁ + weight ψ i j p₁ p₃ ≤ weight ψ i j p₀ p₂ + weight ψ i j p₂ p₃ := by
  have a₁ := S.le₁ j
  have a₂ := S.le₂ j
  have a₃ := S.le₁₃ j
  have a₄ := S.le₂₃ j
  have a₅ := S.top j
  have b₁ := S.le₁ i
  rcases (show p₃ j = p₀ j ∨ p₃ j = p₀ j + 1 by omega) with h₃ | h₃
  · rw [weight_of_eq (show p₁ j = p₀ j by omega), weight_of_eq (show p₃ j = p₁ j by omega),
      weight_of_eq (show p₂ j = p₀ j by omega), weight_of_eq (show p₃ j = p₂ j by omega)]
  · rcases (show p₁ j = p₀ j ∨ p₁ j = p₀ j + 1 by omega) with h₁ | h₁ <;>
      rcases (show p₂ j = p₀ j ∨ p₂ j = p₀ j + 1 by omega) with h₂ | h₂
    · -- only both steps together lift `j`; then `i` does not prefer the right step
      rw [weight_of_eq h₁, weight_of_eq h₂, weight_of_succ (show p₃ j = p₁ j + 1 by omega),
        weight_of_succ (show p₃ j = p₂ j + 1 by omega), zero_add, zero_add]
      refine hψ ?_
      have h : ¬ p₁ i < p₂ i := fun h ↦ by
        have := (S.right i j hij h).2
        omega
      omega
    · rw [weight_of_eq h₁, weight_of_succ h₂, weight_of_succ (show p₃ j = p₁ j + 1 by omega),
        weight_of_eq (show p₃ j = p₂ j by omega), zero_add, add_zero]
      exact hψ (by omega)
    · -- only the left step lifts `j`; then the right step does not move `i`
      rw [weight_of_succ h₁, weight_of_eq h₂, weight_of_eq (show p₃ j = p₁ j by omega),
        weight_of_succ (show p₃ j = p₂ j + 1 by omega), zero_add, add_zero]
      have := (S.left i j hij (by omega)).1
      exact hψ (by omega)
    · rw [weight_of_succ h₁, weight_of_succ h₂, weight_of_eq (show p₃ j = p₁ j by omega),
        weight_of_eq (show p₃ j = p₂ j by omega)]

/-- The step across has at least the weight of the two steps one after the other. -/
theorem diag (S : Square p₀ p₁ p₂ p₃) (hψ : Monotone ψ) :
    weight ψ i j p₀ p₁ + weight ψ i j p₁ p₃ ≤ weight ψ i j p₀ p₃ := by
  have a₁ := S.le₁ j
  have a₃ := S.le₁₃ j
  have a₅ := S.top j
  have b₁ := S.le₁ i
  rcases (show p₁ j = p₀ j ∨ p₁ j = p₀ j + 1 by omega) with h₁ | h₁
  · rcases (show p₃ j = p₀ j ∨ p₃ j = p₀ j + 1 by omega) with h₃ | h₃
    · rw [weight_of_eq h₁, weight_of_eq h₃, weight_of_eq (show p₃ j = p₁ j by omega), add_zero]
    · rw [weight_of_eq h₁, weight_of_succ h₃, weight_of_succ (show p₃ j = p₁ j + 1 by omega),
        zero_add]
      exact hψ (by omega)
  · rw [weight_of_succ h₁, weight_of_eq (show p₃ j = p₁ j by omega),
      weight_of_succ (show p₃ j = p₀ j + 1 by omega), add_zero]

end Square

end KExclusionFlux.KExclusion.Numbers
