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
heights at a place still differ by at most 1, and what the left step raises lies left of what the
right step raises, whichever of the two comes first.  This is `Square`, and a ring keeps it
(`Square.ringAt`).

*The sign.*  Let `i < j`.  A step that raises the place `j` has a weight that depends on the
distance `d` from `i` to `j` before the step: `α d` if `i` stays, and `β d` if `i` rises, too
(`weight`).  Let `β d ≤ α d ≤ β (d + 1)` (`Interlaced`).  Then the way around a unit square with the
left step first has at most the weight of the step across (`Square.left_le`), and the step across
has at most the weight of the way with the right step first (`Square.le_right`).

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

theorem Within.nonneg {G : Rule} {R : ℤ} (hG : G.Within R) : 0 ≤ R :=
  (abs_nonneg _).trans (hG.near 0 0 0)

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

/-- If a ring makes a place higher for `p'` than for `p`, then `p'` is higher at this place or next
to it. -/
theorem exists_lt_of_ring_lt {p p' : ℤ → ℤ} {k : ℤ} (h : G.ringAt k p k < G.ringAt k p' k) :
    ∃ x, k - 1 ≤ x ∧ x ≤ k + 1 ∧ p x < p' x := by
  by_contra hcon
  have key : ∀ x, k - 1 ≤ x → x ≤ k + 1 → p' x ≤ p x := fun x h₁ h₂ ↦
    not_lt.1 fun h₃ ↦ hcon ⟨x, h₁, h₂, h₃⟩
  rw [G.ring_self, G.ring_self] at h
  exact absurd h (not_lt.2 (G.mono (key _ (by omega) (by omega)) (key _ (by omega) (by omega))
    (key _ (by omega) (by omega))))

/-- **Influences do not cross.**  Let every place that is raised from `p` to `p'` lie left of every
place that is raised from `s` to `s'`.  This stays so after a ring that is not felt by both
steps. -/
theorem ring_apart {p p' s s' : ℤ → ℤ} (h : ∀ q q', p q < p' q → s q' < s' q' → q < q') {k : ℤ}
    (hk : ¬ (G.ringAt k p k < G.ringAt k p' k ∧ G.ringAt k s k < G.ringAt k s' k)) :
    ∀ q q', G.ringAt k p q < G.ringAt k p' q → G.ringAt k s q' < G.ringAt k s' q' → q < q' := by
  intro q q' h₁ h₂
  by_cases hq : q = k
  · rw [hq] at h₁
    have hq' : q' ≠ k := fun e ↦ hk ⟨h₁, by rwa [e] at h₂⟩
    rw [G.ring_ne hq', G.ring_ne hq'] at h₂
    obtain ⟨x, hx, -, hlt⟩ := G.exists_lt_of_ring_lt h₁
    have := h x q' hlt h₂
    omega
  · rw [G.ring_ne hq, G.ring_ne hq] at h₁
    by_cases hq' : q' = k
    · rw [hq'] at h₂
      obtain ⟨x, -, hx, hlt⟩ := G.exists_lt_of_ring_lt h₂
      have := h q x h₁ hlt
      omega
    · rw [G.ring_ne hq', G.ring_ne hq'] at h₂
      exact h q q' h₁ h₂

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
  /-- The left step first: it raises only places left of those that the right step raises. -/
  apart₁ : ∀ q q', p₀ q < p₁ q → p₁ q' < p₃ q' → q < q'
  /-- The same with the right step first. -/
  apart₂ : ∀ q q', p₂ q < p₃ q → p₀ q' < p₂ q' → q < q'

namespace Square

variable {p₀ p₁ p₂ p₃ : ℤ → ℤ}

/-- A ring takes unit squares to unit squares. -/
theorem ringAt (S : Square p₀ p₁ p₂ p₃) (G : Rule) (k : ℤ) :
    Square (G.ringAt k p₀) (G.ringAt k p₁) (G.ringAt k p₂) (G.ringAt k p₃) where
  le₁ := G.ring_mono S.le₁ k
  le₂ := G.ring_mono S.le₂ k
  le₁₃ := G.ring_mono S.le₁₃ k
  le₂₃ := G.ring_mono S.le₂₃ k
  top := G.ring_le_add_one S.top k
  apart₁ := G.ring_apart S.apart₁ fun h ↦ by
    have := G.ring_le_add_one S.top k k
    omega
  apart₂ := G.ring_apart S.apart₂ fun h ↦ by
    have := G.ring_le_add_one S.top k k
    omega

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
  apart₁ q q' h h' := by
    have h₁ : q = r := by
      by_contra hne
      unfold two at h
      split_ifs at h <;> omega
    have h₂ : q' = r + 1 := by
      by_contra hne
      unfold two at h'
      split_ifs at h' <;> omega
    omega
  apart₂ q q' h h' := by
    have h₁ : q = r := by
      by_contra hne
      unfold two at h
      split_ifs at h <;> omega
    have h₂ : q' = r + 1 := by
      by_contra hne
      unfold two at h'
      split_ifs at h' <;> omega
    omega

/-! ### The weight of a step -/

/-- The weight of a step from the profile `p` to the profile `p'`, for steps that raise a place by 0
or 1.  If `j` rises, it depends on the distance from `i` to `j` before the step: by `α` if `i`
stays, by `β` if `i` rises, too. -/
def weight (α β : ℤ → ℝ) (i j : ℤ) (p p' : ℤ → ℤ) : ℝ :=
  if p' j = p j then 0 else if p' i = p i then α (p j - p i) else β (p j - p i)

/-- The condition on the weights.  Both functions are then nondecreasing.  An example is `α = β`,
nondecreasing.  Another one is the integral of a nondecreasing function from `d` to `d + 1` for
`α d`, and its value at `d` for `β d`. -/
structure Interlaced (α β : ℤ → ℝ) : Prop where
  both_le : ∀ d, β d ≤ α d
  le_both : ∀ d, α d ≤ β (d + 1)

theorem interlaced_self {ψ : ℤ → ℝ} (hψ : Monotone ψ) : Interlaced ψ ψ where
  both_le _ := le_rfl
  le_both d := hψ (show d ≤ d + 1 by omega)

variable {α β : ℤ → ℝ} {i j : ℤ}

theorem weight_of_eq {p p' : ℤ → ℤ} (h : p' j = p j) : weight α β i j p p' = 0 :=
  if_pos h

theorem weight_alone {p p' : ℤ → ℤ} (hj : p' j = p j + 1) (hi : p' i = p i) :
    weight α β i j p p' = α (p j - p i) := by
  unfold weight
  rw [if_neg (show p' j ≠ p j by omega), if_pos hi]

theorem weight_both {p p' : ℤ → ℤ} (hj : p' j = p j + 1) (hi : p' i = p i + 1) :
    weight α β i j p p' = β (p j - p i) := by
  unfold weight
  rw [if_neg (show p' j ≠ p j by omega), if_neg (show p' i ≠ p i by omega)]

/-- The weight depends only on the heights at `i` and `j`. -/
theorem weight_congr {p p' s s' : ℤ → ℤ} (h₁ : p i = s i) (h₂ : p j = s j) (h₃ : p' i = s' i)
    (h₄ : p' j = s' j) : weight α β i j p p' = weight α β i j s s' := by
  unfold weight
  rw [h₁, h₂, h₃, h₄]

namespace Square

variable {p₀ p₁ p₂ p₃ : ℤ → ℤ}

/-- **The left step first is cheapest.** -/
theorem left_le (S : Square p₀ p₁ p₂ p₃) (hw : Interlaced α β) (hij : i < j) :
    weight α β i j p₀ p₁ + weight α β i j p₁ p₃ ≤ weight α β i j p₀ p₃ := by
  have a₁ := S.le₁ j
  have a₂ := S.le₁₃ j
  have a₃ := S.top j
  have b₁ := S.le₁ i
  have b₂ := S.le₁₃ i
  have b₃ := S.top i
  rcases (show p₃ j = p₀ j ∨ p₃ j = p₀ j + 1 by omega) with h₃ | h₃
  · rw [weight_of_eq (show p₁ j = p₀ j by omega), weight_of_eq (show p₃ j = p₁ j by omega),
      weight_of_eq h₃, add_zero]
  rcases (show p₁ j = p₀ j ∨ p₁ j = p₀ j + 1 by omega) with h₁ | h₁
  · have h₂ : p₃ j = p₁ j + 1 := by omega
    rw [weight_of_eq h₁, zero_add]
    rcases (show p₃ i = p₀ i ∨ p₃ i = p₀ i + 1 by omega) with c₃ | c₃
    · rw [weight_alone h₂ (show p₃ i = p₁ i by omega), weight_alone h₃ c₃]
      exact le_of_eq (congrArg α (by omega))
    rcases (show p₁ i = p₀ i ∨ p₁ i = p₀ i + 1 by omega) with c₁ | c₁
    · rw [weight_both h₂ (show p₃ i = p₁ i + 1 by omega), weight_both h₃ c₃]
      exact le_of_eq (congrArg β (by omega))
    · -- `i` rises first, and then `j` alone from a smaller distance
      rw [weight_alone h₂ (show p₃ i = p₁ i by omega), weight_both h₃ c₃]
      exact (hw.le_both _).trans_eq (congrArg β (by omega))
  · rw [weight_of_eq (show p₃ j = p₁ j by omega), add_zero]
    have h : ¬ p₁ i < p₃ i := fun h ↦ by
      have := S.apart₁ j i (by omega) h
      omega
    rcases (show p₃ i = p₀ i ∨ p₃ i = p₀ i + 1 by omega) with c₃ | c₃
    · rw [weight_alone h₁ (show p₁ i = p₀ i by omega), weight_alone h₃ c₃]
    · rw [weight_both h₁ (show p₁ i = p₀ i + 1 by omega), weight_both h₃ c₃]

/-- **The right step first is dearest.** -/
theorem le_right (S : Square p₀ p₁ p₂ p₃) (hw : Interlaced α β) (hij : i < j) :
    weight α β i j p₀ p₃ ≤ weight α β i j p₀ p₂ + weight α β i j p₂ p₃ := by
  have a₁ := S.le₂ j
  have a₂ := S.le₂₃ j
  have a₃ := S.top j
  have b₁ := S.le₂ i
  have b₂ := S.le₂₃ i
  have b₃ := S.top i
  rcases (show p₃ j = p₀ j ∨ p₃ j = p₀ j + 1 by omega) with h₃ | h₃
  · rw [weight_of_eq (show p₂ j = p₀ j by omega), weight_of_eq (show p₃ j = p₂ j by omega),
      weight_of_eq h₃, add_zero]
  rcases (show p₂ j = p₀ j ∨ p₂ j = p₀ j + 1 by omega) with h₂ | h₂
  · have h₁ : p₃ j = p₂ j + 1 := by omega
    have h : ¬ p₀ i < p₂ i := fun h ↦ by
      have := S.apart₂ j i (by omega) h
      omega
    rw [weight_of_eq h₂, zero_add]
    rcases (show p₃ i = p₀ i ∨ p₃ i = p₀ i + 1 by omega) with c₃ | c₃
    · rw [weight_alone h₁ (show p₃ i = p₂ i by omega), weight_alone h₃ c₃]
      exact le_of_eq (congrArg α (by omega))
    · rw [weight_both h₁ (show p₃ i = p₂ i + 1 by omega), weight_both h₃ c₃]
      exact le_of_eq (congrArg β (by omega))
  · rw [weight_of_eq (show p₃ j = p₂ j by omega), add_zero]
    rcases (show p₃ i = p₀ i ∨ p₃ i = p₀ i + 1 by omega) with c₃ | c₃
    · rw [weight_alone h₂ (show p₂ i = p₀ i by omega), weight_alone h₃ c₃]
    rcases (show p₂ i = p₀ i ∨ p₂ i = p₀ i + 1 by omega) with c₂ | c₂
    · rw [weight_alone h₂ c₂, weight_both h₃ c₃]
      exact hw.both_le _
    · rw [weight_both h₂ c₂, weight_both h₃ c₃]

end Square

end GroupApproximation.NeighbourRules
