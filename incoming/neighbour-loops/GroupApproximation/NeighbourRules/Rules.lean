import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-!
# Rules that see two neighbours, and unit squares of profiles

Heights are whole numbers, one for each place of `ℤ`.  A *rule* tells how high a place is after a
ring there.  It looks at the place and at its two neighbours, keeps the order of profiles and
commutes with constants (`Rule`).  A place may go up or down, by any amount.

`Rule.Within R` is what is needed of a ring in the lemma on loops: a place moves by at most `R`, it
does not fall if its left neighbour is not lower, and it does not rise if its right neighbour is not
higher.  A rule that is given for ordered heights `a ≤ b ≤ c` only and keeps them ordered can be
continued to such a rule (`Rule.ofOrdered`).

*Unit squares.*  Take a profile and two neighbouring places, and raise none, the left one, the right
one, or both.  These four profiles are the corners of a unit square.  After any rings the four
heights at a place differ by at most 1, and influences do not cross: if the right step alone lifts a
place higher than the left step alone, then the left step has no influence at all further to the
right, and the other way round.  This is `Square`, and a ring keeps it (`Square.ringAt`).

*The sign.*  For places `i < j` and a nondecreasing `ψ` the weight of a step from `p` to `p'` is
`(p' j - p j) * ψ (p j - p i)`.  The way around a square by the left step first has at most the
weight of the other way (`Square.curl`), and that way has at most the weight of the step across
(`Square.diag`).

That influences of neighbours do not cross is the total positivity of products of matrices with
entries next to the diagonal only; here it is said and proved for whole numbers.
-/

set_option autoImplicit false

namespace GroupApproximation.NeighbourRules

/-! ### Rules and rings -/

/-- A rule for whole heights that sees two neighbours: `g a b c` is the height after a ring at a
place with the height `b`, whose neighbours have the heights `a` on the left and `c` on the right.
It keeps the order and commutes with constants. -/
structure Rule where
  /-- the height after a ring -/
  g : ℤ → ℤ → ℤ → ℤ
  mono : ∀ {a a' b b' c c' : ℤ}, a ≤ a' → b ≤ b' → c ≤ c' → g a b c ≤ g a' b' c'
  add : ∀ a b c t : ℤ, g (a + t) (b + t) (c + t) = g a b c + t

namespace Rule

/-- A ring moves a place by at most `R`.  It does not lower a place whose left neighbour is not
lower, and it does not raise a place whose right neighbour is not higher. -/
structure Within (G : Rule) (R : ℤ) : Prop where
  near : ∀ a b c : ℤ, |G.g a b c - b| ≤ R
  up : ∀ {a b : ℤ} (c : ℤ), b ≤ a → b ≤ G.g a b c
  down : ∀ (a : ℤ) {b c : ℤ}, c ≤ b → G.g a b c ≤ b

/-- A rule that is given for ordered heights only, continued to all heights. -/
def ofOrdered (g : ℤ → ℤ → ℤ → ℤ)
    (mono : ∀ {a a' b b' c c' : ℤ}, a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c' → a ≤ a' → b ≤ b' → c ≤ c' →
      g a b c ≤ g a' b' c')
    (add : ∀ a b c t : ℤ, g (a + t) (b + t) (c + t) = g a b c + t) : Rule where
  g a b c := g (min a b) b (max b c)
  mono ha hb hc := mono (min_le_right _ _) (le_max_left _ _) (min_le_right _ _) (le_max_left _ _)
    (min_le_min ha hb) hb (max_le_max hb hc)
  add a b c t := by rw [min_add_add_right, max_add_add_right, add]

/-- If the rule keeps ordered heights ordered and moves them by at most `R`, then its continuation
has the properties that the lemma on loops needs. -/
theorem within_ofOrdered {g : ℤ → ℤ → ℤ → ℤ}
    {mono : ∀ {a a' b b' c c' : ℤ}, a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c' → a ≤ a' → b ≤ b' → c ≤ c' →
      g a b c ≤ g a' b' c'}
    {add : ∀ a b c t : ℤ, g (a + t) (b + t) (c + t) = g a b c + t} {R : ℤ}
    (left : ∀ {a b c : ℤ}, a ≤ b → b ≤ c → a ≤ g a b c)
    (right : ∀ {a b c : ℤ}, a ≤ b → b ≤ c → g a b c ≤ c)
    (near : ∀ {a b c : ℤ}, a ≤ b → b ≤ c → |g a b c - b| ≤ R) :
    (ofOrdered g mono add).Within R where
  near _ _ _ := near (min_le_right _ _) (le_max_left _ _)
  up {a b} c h := by
    have h₁ := left (min_le_right a b) (le_max_left b c)
    change b ≤ g (min a b) b (max b c)
    rwa [min_eq_right h] at h₁ ⊢
  down a {b c} h := by
    have h₁ := right (min_le_right a b) (le_max_left b c)
    change g (min a b) b (max b c) ≤ b
    rwa [max_eq_left h] at h₁ ⊢

theorem Within.le_add {G : Rule} {R : ℤ} (hG : G.Within R) (a b c : ℤ) : G.g a b c ≤ b + R := by
  have h := (abs_le.1 (hG.near a b c)).2
  omega

theorem Within.sub_le {G : Rule} {R : ℤ} (hG : G.Within R) (a b c : ℤ) : b ≤ G.g a b c + R := by
  have h := (abs_le.1 (hG.near a b c)).1
  omega

/-- On ordered heights the place stays between its neighbours. -/
theorem Within.left_le {G : Rule} {R : ℤ} (hG : G.Within R) {a b : ℤ} (c : ℤ) (h : a ≤ b) :
    a ≤ G.g a b c :=
  (hG.up c le_rfl).trans (G.mono le_rfl h le_rfl)

theorem Within.le_right {G : Rule} {R : ℤ} (hG : G.Within R) (a : ℤ) {b c : ℤ} (h : b ≤ c) :
    G.g a b c ≤ c :=
  (G.mono le_rfl h le_rfl).trans (hG.down a le_rfl)

variable (G : Rule)

/-- A ring at the place `k`. -/
def ringAt (k : ℤ) (h : ℤ → ℤ) : ℤ → ℤ := fun q ↦
  if q = k then G.g (h (k - 1)) (h k) (h (k + 1)) else h q

theorem ring_self (k : ℤ) (h : ℤ → ℤ) : G.ringAt k h k = G.g (h (k - 1)) (h k) (h (k + 1)) :=
  if_pos rfl

theorem ring_ne {k q : ℤ} (hq : q ≠ k) (h : ℤ → ℤ) : G.ringAt k h q = h q :=
  if_neg hq

theorem ring_mono {p p' : ℤ → ℤ} (h : ∀ q, p q ≤ p' q) (k q : ℤ) :
    G.ringAt k p q ≤ G.ringAt k p' q := by
  by_cases hq : q = k
  · rw [hq, G.ring_self, G.ring_self]
    exact G.mono (h _) (h _) (h _)
  · rw [G.ring_ne hq, G.ring_ne hq]
    exact h q

theorem ring_le_add_one {p p' : ℤ → ℤ} (h : ∀ q, p' q ≤ p q + 1) (k q : ℤ) :
    G.ringAt k p' q ≤ G.ringAt k p q + 1 := by
  by_cases hq : q = k
  · rw [hq, G.ring_self, G.ring_self, ← G.add]
    exact G.mono (h _) (h _) (h _)
  · rw [G.ring_ne hq, G.ring_ne hq]
    exact h q

end Rule

/-- Rings of a list, the first one first.  Every ring has its own rule and its place. -/
def rings : List (Rule × ℤ) → (ℤ → ℤ) → ℤ → ℤ
  | [], h => h
  | e :: L, h => rings L (e.1.ringAt e.2 h)

/-- After a list of rings a height depends only on the places up to the distance `L.length`. -/
theorem rings_congr (L : List (Rule × ℤ)) :
    ∀ {p p' : ℤ → ℤ} {i : ℤ}, (∀ q, i - L.length ≤ q → q ≤ i + L.length → p q = p' q) →
      rings L p i = rings L p' i := by
  induction L with
  | nil =>
    intro p p' i h
    exact h i (by simp) (by simp)
  | cons e L ih =>
    intro p p' i h
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    refine ih fun q h₁ h₂ ↦ ?_
    by_cases hq : q = e.2
    · rw [hq] at h₁ h₂ ⊢
      rw [Rule.ring_self, Rule.ring_self, h (e.2 - 1) (by omega) (by omega),
        h e.2 (by omega) (by omega), h (e.2 + 1) (by omega) (by omega)]
    · rw [Rule.ring_ne _ hq, Rule.ring_ne _ hq]
      exact h q (by omega) (by omega)

/-! ### Unit squares -/

/-- Four profiles that a unit square can become: `p₀` with no step, `p₁` with the left one, `p₂`
with the right one, `p₃` with both. -/
structure Square (p₀ p₁ p₂ p₃ : ℤ → ℤ) : Prop where
  le₁ : ∀ q, p₀ q ≤ p₁ q
  le₂ : ∀ q, p₀ q ≤ p₂ q
  le₁₃ : ∀ q, p₁ q ≤ p₃ q
  le₂₃ : ∀ q, p₂ q ≤ p₃ q
  top : ∀ q, p₃ q ≤ p₀ q + 1
  /-- Right of a place where the right step counts more, the left step does nothing. -/
  right : ∀ q q', q < q' → p₁ q < p₂ q → p₁ q' = p₀ q' ∧ p₂ q' = p₃ q'
  /-- Left of a place where the left step counts more, the right step does nothing. -/
  left : ∀ q q', q < q' → p₂ q' < p₁ q' → p₂ q = p₀ q ∧ p₁ q = p₃ q

namespace Square

variable {p₀ p₁ p₂ p₃ : ℤ → ℤ}

theorem right' (S : Square p₀ p₁ p₂ p₃) {q q' : ℤ} (hq : q ≤ q') (h : p₁ q < p₂ q) :
    p₁ q' = p₀ q' ∧ p₂ q' = p₃ q' := by
  rcases hq.lt_or_eq with hlt | heq
  · exact S.right q q' hlt h
  · rw [← heq]
    have h₁ := S.le₁ q
    have h₂ := S.le₂₃ q
    have h₃ := S.top q
    omega

theorem left' (S : Square p₀ p₁ p₂ p₃) {q q' : ℤ} (hq : q ≤ q') (h : p₂ q' < p₁ q') :
    p₂ q = p₀ q ∧ p₁ q = p₃ q := by
  rcases hq.lt_or_eq with hlt | heq
  · exact S.left q q' hlt h
  · rw [heq]
    have h₁ := S.le₂ q'
    have h₂ := S.le₁₃ q'
    have h₃ := S.top q'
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
    intro q q' hq hlt
    by_cases h₁ : q = k
    · -- one of the three places that the ring sees has the same order
      rw [h₁, G.ring_self, G.ring_self] at hlt
      have hne : q' ≠ k := by omega
      rw [G.ring_ne hne, G.ring_ne hne, G.ring_ne hne, G.ring_ne hne]
      by_contra hcon
      have key : ∀ x, x ≤ q' → p₂ x ≤ p₁ x := fun x hx ↦
        not_lt.1 fun h ↦ hcon (S.right' hx h)
      exact absurd hlt (not_lt.2
        (G.mono (key _ (by omega)) (key _ (by omega)) (key _ (by omega))))
    · rw [G.ring_ne h₁, G.ring_ne h₁] at hlt
      by_cases h₂ : q' = k
      · -- the left step changes nothing that the ring sees
        obtain ⟨a₁, a₂⟩ := S.right' (show q ≤ k - 1 by omega) hlt
        obtain ⟨b₁, b₂⟩ := S.right' (show q ≤ k by omega) hlt
        obtain ⟨c₁, c₂⟩ := S.right' (show q ≤ k + 1 by omega) hlt
        rw [h₂]
        constructor
        · rw [G.ring_self, G.ring_self, a₁, b₁, c₁]
        · rw [G.ring_self, G.ring_self, a₂, b₂, c₂]
      · rw [G.ring_ne h₂, G.ring_ne h₂, G.ring_ne h₂, G.ring_ne h₂]
        exact S.right q q' hq hlt
  left := by
    intro q q' hq hlt
    by_cases h₁ : q' = k
    · rw [h₁, G.ring_self, G.ring_self] at hlt
      have hne : q ≠ k := by omega
      rw [G.ring_ne hne, G.ring_ne hne, G.ring_ne hne, G.ring_ne hne]
      by_contra hcon
      have key : ∀ x, q ≤ x → p₁ x ≤ p₂ x := fun x hx ↦
        not_lt.1 fun h ↦ hcon (S.left' hx h)
      exact absurd hlt (not_lt.2
        (G.mono (key _ (by omega)) (key _ (by omega)) (key _ (by omega))))
    · rw [G.ring_ne h₁, G.ring_ne h₁] at hlt
      by_cases h₂ : q = k
      · obtain ⟨a₁, a₂⟩ := S.left' (show k - 1 ≤ q' by omega) hlt
        obtain ⟨b₁, b₂⟩ := S.left' (show k ≤ q' by omega) hlt
        obtain ⟨c₁, c₂⟩ := S.left' (show k + 1 ≤ q' by omega) hlt
        rw [h₂]
        constructor
        · rw [G.ring_self, G.ring_self, a₁, b₁, c₁]
        · rw [G.ring_self, G.ring_self, a₂, b₂, c₂]
      · rw [G.ring_ne h₂, G.ring_ne h₂, G.ring_ne h₂, G.ring_ne h₂]
        exact S.left q q' hq hlt

theorem rings (L : List (Rule × ℤ)) :
    ∀ {p₀ p₁ p₂ p₃ : ℤ → ℤ}, Square p₀ p₁ p₂ p₃ →
      Square (NeighbourRules.rings L p₀) (NeighbourRules.rings L p₁) (NeighbourRules.rings L p₂)
        (NeighbourRules.rings L p₃) := by
  induction L with
  | nil => exact fun S ↦ S
  | cons e L ih => exact fun S ↦ ih (S.ringAt e.1 e.2)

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

theorem eq_two {p p' : ℤ → ℤ} {r u v : ℤ} (h₀ : ∀ q, q ≠ r → q ≠ r + 1 → p' q = p q)
    (h₁ : p' r = u) (h₂ : p' (r + 1) = v) : p' = two p r u v := by
  funext q
  by_cases hq : q = r
  · rw [hq, h₁, two_left]
  · by_cases hq' : q = r + 1
    · rw [hq', h₂, two_right]
    · rw [h₀ q hq hq', two_ne hq hq']

theorem square_two (p : ℤ → ℤ) (r u v : ℤ) :
    Square (two p r u v) (two p r (u + 1) v) (two p r u (v + 1)) (two p r (u + 1) (v + 1)) where
  le₁ q := by unfold two; split_ifs <;> omega
  le₂ q := by unfold two; split_ifs <;> omega
  le₁₃ q := by unfold two; split_ifs <;> omega
  le₂₃ q := by unfold two; split_ifs <;> omega
  top q := by unfold two; split_ifs <;> omega
  right q q' hq h := by
    have h₁ : q = r + 1 := by
      by_contra hne
      unfold two at h
      split_ifs at h <;> omega
    have h₂ : q' ≠ r := by omega
    have h₃ : q' ≠ r + 1 := by omega
    constructor <;> rw [two_ne h₂ h₃, two_ne h₂ h₃]
  left q q' hq h := by
    have h₁ : q' = r := by
      by_contra hne
      unfold two at h
      split_ifs at h <;> omega
    have h₂ : q ≠ r := by omega
    have h₃ : q ≠ r + 1 := by omega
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

/-- The step across has at least the weight of the right step followed by the left one. -/
theorem diag (S : Square p₀ p₁ p₂ p₃) (hψ : Monotone ψ) :
    weight ψ i j p₀ p₂ + weight ψ i j p₂ p₃ ≤ weight ψ i j p₀ p₃ := by
  have a₂ := S.le₂ j
  have a₄ := S.le₂₃ j
  have a₅ := S.top j
  have b₂ := S.le₂ i
  rcases (show p₂ j = p₀ j ∨ p₂ j = p₀ j + 1 by omega) with h₂ | h₂
  · rcases (show p₃ j = p₀ j ∨ p₃ j = p₀ j + 1 by omega) with h₃ | h₃
    · rw [weight_of_eq h₂, weight_of_eq h₃, weight_of_eq (show p₃ j = p₂ j by omega), add_zero]
    · rw [weight_of_eq h₂, weight_of_succ h₃, weight_of_succ (show p₃ j = p₂ j + 1 by omega),
        zero_add]
      exact hψ (by omega)
  · rw [weight_of_succ h₂, weight_of_eq (show p₃ j = p₂ j by omega),
      weight_of_succ (show p₃ j = p₀ j + 1 by omega), add_zero]

end Square

end GroupApproximation.NeighbourRules
