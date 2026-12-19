import GroupApproximation.KExclusion.Numbers.Rows

/-!
# Rings that lower a height, and lists of rings of both kinds

In `KExclusion/Numbers` a ring raises the height at its place, or does nothing.  For K-exclusion
this is a jump to the left.  A jump to the right lowers a height.  Exchange left and right, and up
and down, both at once (`turn`); then a rule `G` that raises becomes a rule that lowers (`low`,
`down`).  For K-exclusion this is the same system with the jumps in the other direction.

So everything about a single ring that treats up and down alike passes to rings down.  It is
collected in `Keeps`: the order of profiles, the addition of constants, the order of the steps and
the unit squares are kept.  A list of rings of both kinds has these properties, too (`keeps_hits`).
What fails for rings down is that a place never goes down; that was used for the integral along the
shift, and there an additional term appears (`KExclusion/Both/Loops`).

A ring is a pair of a place and a truth value, `true` for a ring down, `false` for a ring up.  How
far a change is felt depends only on the places (`hits_congr`, `hits_congr_left`).
-/

set_option autoImplicit false

namespace GroupApproximation.KExclusion.Both

open Numbers

/-! ### The rule that lowers -/

section Low

variable (G : Rule) {a b c a' b' c' : ℤ}

/-- The height after a ring down at a place with the height `b`, whose neighbours have the heights
`a` on the left and `c` on the right. -/
def low (a b c : ℤ) : ℤ :=
  -G.g (-c) (-b) (-a)

theorem low_mono (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : low G a b c ≤ low G a' b' c' :=
  neg_le_neg (G.mono (neg_le_neg hc) (neg_le_neg hb) (neg_le_neg ha))

theorem low_add (a b c t : ℤ) : low G (a + t) (b + t) (c + t) = low G a b c + t := by
  have h := G.add (-c) (-b) (-a) (-t)
  unfold low
  rw [neg_add, neg_add, neg_add, h, neg_add, neg_neg]

theorem low_le (a b c : ℤ) : low G a b c ≤ b := by
  have h := G.le (-c) (-b) (-a)
  unfold low
  omega

theorem le_low (a b c : ℤ) : b ≤ low G a b c + 1 := by
  have h := G.le_add (-c) (-b) (-a)
  unfold low
  omega

/-- A place whose left neighbour is not lower stays. -/
theorem low_stop (h : b ≤ a) : low G a b c = b := by
  unfold low
  rw [G.stop (neg_le_neg h), neg_neg]

/-- A ring down at the place `k`. -/
def down (k : ℤ) (h : ℤ → ℤ) : ℤ → ℤ := fun l ↦
  if l = k then low G (h (k - 1)) (h k) (h (k + 1)) else h l

theorem down_self (k : ℤ) (h : ℤ → ℤ) : down G k h k = low G (h (k - 1)) (h k) (h (k + 1)) :=
  if_pos rfl

theorem down_ne {k l : ℤ} (hl : l ≠ k) (h : ℤ → ℤ) : down G k h l = h l :=
  if_neg hl

end Low

/-! ### Left and right, up and down -/

/-- Left and right are exchanged, and up and down. -/
def turn (h : ℤ → ℤ) : ℤ → ℤ := fun q ↦ -h (-q)

theorem turn_apply (h : ℤ → ℤ) (q : ℤ) : turn h q = -h (-q) :=
  rfl

/-- A ring down is a ring up for the turned profile. -/
theorem down_eq (G : Rule) (k : ℤ) (h : ℤ → ℤ) :
    down G k h = turn (G.ringAt (-k) (turn h)) := by
  funext q
  rw [turn_apply]
  by_cases hq : q = k
  · have h₁ : turn h (-k - 1) = -h (k + 1) := by
      rw [turn_apply, show -(-k - 1) = k + 1 by ring]
    have h₂ : turn h (-k) = -h k := by rw [turn_apply, neg_neg]
    have h₃ : turn h (-k + 1) = -h (k - 1) := by
      rw [turn_apply, show -(-k + 1) = k - 1 by ring]
    rw [hq, down_self, G.ring_self, h₁, h₂, h₃, low]
  · have h₁ : turn h (-q) = -h q := by rw [turn_apply, neg_neg]
    rw [down_ne G hq, G.ring_ne (show -q ≠ -k by omega), h₁, neg_neg]

theorem square_turn {p₀ p₁ p₂ p₃ : ℤ → ℤ} (S : Square p₀ p₁ p₂ p₃) :
    Square (turn p₃) (turn p₁) (turn p₂) (turn p₀) where
  le₁ l := neg_le_neg (S.le₁₃ (-l))
  le₂ l := neg_le_neg (S.le₂₃ (-l))
  le₁₃ l := neg_le_neg (S.le₁ (-l))
  le₂₃ l := neg_le_neg (S.le₂ (-l))
  top l := by
    have h := S.top (-l)
    rw [turn_apply, turn_apply]
    omega
  right l l' hl h := by
    rw [turn_apply, turn_apply] at h
    obtain ⟨h₁, h₂⟩ := S.left (-l') (-l) (by omega) (by omega)
    exact ⟨congrArg Neg.neg h₂, congrArg Neg.neg h₁⟩
  left l l' hl h := by
    rw [turn_apply, turn_apply] at h
    obtain ⟨h₁, h₂⟩ := S.right (-l') (-l) (by omega) (by omega)
    exact ⟨congrArg Neg.neg h₂, congrArg Neg.neg h₁⟩

/-! ### What rings of both kinds keep -/

/-- What every ring keeps, up or down. -/
structure Keeps (Q : (ℤ → ℤ) → ℤ → ℤ) : Prop where
  mono : ∀ {p p' : ℤ → ℤ}, (∀ l, p l ≤ p' l) → ∀ l, Q p l ≤ Q p' l
  add : ∀ (p : ℤ → ℤ) (t l : ℤ), Q (fun q ↦ p q + t) l = Q p l + t
  /-- if `h - e` is nondecreasing in the place, it stays so -/
  step : ∀ {h e : ℤ → ℤ}, (Monotone fun q ↦ h q - e q) → Monotone fun q ↦ Q h q - Q e q
  square : ∀ {p₀ p₁ p₂ p₃ : ℤ → ℤ}, Square p₀ p₁ p₂ p₃ → Square (Q p₀) (Q p₁) (Q p₂) (Q p₃)

theorem keeps_id : Keeps fun p ↦ p where
  mono h := h
  add _ _ _ := rfl
  step h := h
  square S := S

section Keeps

variable {Q P : (ℤ → ℤ) → ℤ → ℤ}

theorem Keeps.comp (hQ : Keeps Q) (hP : Keeps P) : Keeps fun p ↦ Q (P p) where
  mono h := hQ.mono (hP.mono h)
  add p t l := (congrArg (fun f ↦ Q f l) (funext (hP.add p t))).trans (hQ.add (P p) t l)
  step h := hQ.step (hP.step h)
  square S := hQ.square (hP.square S)

theorem Keeps.turned (hQ : Keeps Q) : Keeps fun p ↦ turn (Q (turn p)) where
  mono h l := neg_le_neg (hQ.mono (fun q ↦ neg_le_neg (h (-q))) (-l))
  add p t l := by
    have e : turn (fun q ↦ p q + t) = fun q ↦ turn p q + -t := funext fun q ↦ neg_add (p (-q)) t
    have h₁ : -Q (turn fun q ↦ p q + t) (-l) = -Q (turn p) (-l) + t := by
      rw [e, hQ.add (turn p) (-t) (-l), neg_add, neg_neg]
    exact h₁
  step {h e} hd := by
    have h₁ : Monotone fun q ↦ turn h q - turn e q := fun q q' hq ↦ by
      have h₂ : h (-q') - e (-q') ≤ h (-q) - e (-q) := hd (neg_le_neg hq)
      have h₃ : -h (-q) - -e (-q) ≤ -h (-q') - -e (-q') := by omega
      exact h₃
    intro q q' hq
    have h₂ : Q (turn h) (-q') - Q (turn e) (-q') ≤ Q (turn h) (-q) - Q (turn e) (-q) :=
      hQ.step h₁ (neg_le_neg hq)
    have h₃ : -Q (turn h) (-q) - -Q (turn e) (-q) ≤ -Q (turn h) (-q') - -Q (turn e) (-q') := by
      omega
    exact h₃
  square S := square_turn (hQ.square (square_turn S))

variable (G : Rule)

theorem keeps_ringAt (k : ℤ) : Keeps (G.ringAt k) where
  mono h := G.ring_mono h k
  add p t l := congrFun (G.ringAt_add_const k p t) l
  step hd := G.ringAt_sub_mono hd k
  square S := S.ringAt G k

theorem keeps_down (k : ℤ) : Keeps (down G k) := by
  rw [show down G k = fun p ↦ turn (G.ringAt (-k) (turn p)) from funext (down_eq G k)]
  exact (keeps_ringAt G (-k)).turned

end Keeps

/-! ### Lists of rings of both kinds -/

section Hits

variable (G : Rule)

/-- One ring at a place, down for `true` and up for `false`. -/
def hit : ℤ × Bool → (ℤ → ℤ) → ℤ → ℤ
  | (k, true) => down G k
  | (k, false) => G.ringAt k

/-- The rings of a list, the first one first. -/
def hits : List (ℤ × Bool) → (ℤ → ℤ) → ℤ → ℤ
  | [], h => h
  | c :: L, h => hits L (hit G c h)

theorem keeps_hit (c : ℤ × Bool) : Keeps (hit G c) := by
  rcases c with ⟨k, _ | _⟩
  · exact keeps_ringAt G k
  · exact keeps_down G k

theorem keeps_hits (L : List (ℤ × Bool)) : Keeps (hits G L) := by
  induction L with
  | nil => exact keeps_id
  | cons c L ih => exact ih.comp (keeps_hit G c)

theorem hit_ne {c : ℤ × Bool} {q : ℤ} (hq : q ≠ c.1) (h : ℤ → ℤ) : hit G c h q = h q := by
  rcases c with ⟨k, _ | _⟩
  · exact G.ring_ne hq h
  · exact down_ne G hq h

/-- What a ring sees: its place and the two neighbours. -/
theorem hit_congr_at {k : ℤ} (b : Bool) {h h' : ℤ → ℤ} (h₁ : h (k - 1) = h' (k - 1))
    (h₂ : h k = h' k) (h₃ : h (k + 1) = h' (k + 1)) : hit G (k, b) h k = hit G (k, b) h' k := by
  cases b
  · have e : ∀ p, hit G (k, false) p k = G.g (p (k - 1)) (p k) (p (k + 1)) := G.ring_self k
    rw [e, e, h₁, h₂, h₃]
  · have e : ∀ p, hit G (k, true) p k = low G (p (k - 1)) (p k) (p (k + 1)) := down_self G k
    rw [e, e, h₁, h₂, h₃]

/-! ### How far a change is felt -/

theorem hit_congr {p p' : ℤ → ℤ} {f : ℤ} (h : ∀ q, f < q → p q = p' q) (c : ℤ × Bool) :
    ∀ q, front c.1 f < q → hit G c p q = hit G c p' q := by
  intro q hq
  obtain ⟨k, b⟩ := c
  have h₁ : front k f < q := hq
  have h₂ := le_front k f
  by_cases hk : q = k
  · have h₃ : k ≠ f + 1 := by
      intro h₄
      rw [front, if_pos h₄] at h₁
      omega
    rw [hk]
    exact hit_congr_at G b (h _ (by omega)) (h _ (by omega)) (h _ (by omega))
  · rw [hit_ne G (c := (k, b)) hk, hit_ne G (c := (k, b)) hk]
    exact h q (by omega)

/-- **A change is felt only behind the front**, which moves with the rings of both kinds. -/
theorem hits_congr (L : List (ℤ × Bool)) : ∀ {p p' : ℤ → ℤ} {f : ℤ}, (∀ q, f < q → p q = p' q) →
    ∀ q, fronts (L.map Prod.fst) f < q → hits G L p q = hits G L p' q := by
  induction L with
  | nil => exact fun h ↦ h
  | cons c L ih => exact fun h ↦ ih (hit_congr G h c)

theorem hit_congr_left {p p' : ℤ → ℤ} {f : ℤ} (h : ∀ q, q < f → p q = p' q) (c : ℤ × Bool) :
    ∀ q, q < back c.1 f → hit G c p q = hit G c p' q := by
  intro q hq
  obtain ⟨k, b⟩ := c
  have h₁ : q < back k f := hq
  have h₂ := back_le k f
  by_cases hk : q = k
  · have h₃ : k ≠ f - 1 := by
      intro h₄
      rw [back, if_pos h₄] at h₁
      omega
    rw [hk]
    exact hit_congr_at G b (h _ (by omega)) (h _ (by omega)) (h _ (by omega))
  · rw [hit_ne G (c := (k, b)) hk, hit_ne G (c := (k, b)) hk]
    exact h q (by omega)

/-- **A change on the right is felt only behind the front that runs to the left.** -/
theorem hits_congr_left (L : List (ℤ × Bool)) :
    ∀ {p p' : ℤ → ℤ} {f : ℤ}, (∀ q, q < f → p q = p' q) →
      ∀ q, q < backs (L.map Prod.fst) f → hits G L p q = hits G L p' q := by
  induction L with
  | nil => exact fun h ↦ h
  | cons c L ih => exact fun h ↦ ih (hit_congr_left G h c)

end Hits

/-! ### Rows -/

theorem isRow_turn {K : ℕ} {h : ℤ → ℤ} (hh : IsRow K h) : IsRow K (turn h) := by
  refine ⟨fun q q' hq ↦ neg_le_neg (hh.up (neg_le_neg hq)), fun q ↦ ?_⟩
  have h₁ := hh.room (-(q + 1))
  rw [show -(q + 1) + 1 = -q by ring] at h₁
  rw [turn_apply, turn_apply]
  omega

/-- K-exclusion with jumps in both directions keeps rows. -/
theorem isRow_hit {K : ℕ} {h : ℤ → ℤ} (hh : IsRow K h) (c : ℤ × Bool) :
    IsRow K (hit (Rule.exclusion K) c h) := by
  rcases c with ⟨k, _ | _⟩
  · exact hh.ringAt k
  · have h₁ : IsRow K (down (Rule.exclusion K) k h) := by
      rw [down_eq]
      exact isRow_turn ((isRow_turn hh).ringAt (-k))
    exact h₁

end GroupApproximation.KExclusion.Both
