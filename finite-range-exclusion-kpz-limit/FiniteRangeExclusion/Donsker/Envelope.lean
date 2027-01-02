/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Challenge

/-!
# The height function of TASEP under a sequence of rings

One ring turns a local minimum of the height into a local maximum. This map is monotone, it
commutes with minima of height functions of the same parity, and it preserves the order of the
increments (attractiveness). `crossing`: if the minimiser of the height from `f` at `x₂` is on the
left of `z` and that from `g` at `x₁` is on the right of `z`, then the increment from `x₁` to `x₂`
is at least as large from `f` as from `g`.
-/

@[expose] public section

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

/-- A height function: all steps are `±1`. -/
def IsHeight (h : ℤ → ℤ) : Prop := ∀ x, h (x + 1) = h x + 1 ∨ h (x + 1) = h x - 1

/-- The ring of the bond `(x, x + 1)`: a local minimum at `x + 1` is raised by `2`. -/
def up (x : ℤ) (h : ℤ → ℤ) : ℤ → ℤ :=
  Function.update h (x + 1) (max (h (x + 1)) (min (h x) (h (x + 2)) + 1))

/-- The rings `l`, one after the other. -/
def run (l : List ℤ) (h : ℤ → ℤ) : ℤ → ℤ := l.foldl (fun h x => up x h) h

theorem run_cons (x : ℤ) (l : List ℤ) (h : ℤ → ℤ) : run (x :: l) h = run l (up x h) := rfl

theorem up_at (x : ℤ) (h : ℤ → ℤ) :
    up x h (x + 1) = max (h (x + 1)) (min (h x) (h (x + 2)) + 1) := by
  simp [up]

theorem up_of_ne {x y : ℤ} (hy : y ≠ x + 1) (h : ℤ → ℤ) : up x h y = h y := by
  simp [up, hy]

theorem add_two (x : ℤ) : x + 1 + 1 = x + 2 := by ring

theorem isHeight_up {h : ℤ → ℤ} (hh : IsHeight h) (x : ℤ) : IsHeight (up x h) := by
  intro y
  have h1 := hh x
  have h2 := hh (x + 1)
  rw [add_two] at h2
  by_cases e1 : y = x
  · subst e1
    rw [up_at, up_of_ne (by omega : y ≠ y + 1)]
    omega
  by_cases e2 : y = x + 1
  · subst e2
    rw [add_two, up_of_ne (by omega : x + 2 ≠ x + 1), up_at]
    omega
  rw [up_of_ne (by omega : y + 1 ≠ x + 1), up_of_ne e2]
  exact hh y

theorem isHeight_run (l : List ℤ) : ∀ {h : ℤ → ℤ}, IsHeight h → IsHeight (run l h) := by
  induction l with
  | nil => exact fun hh => hh
  | cons x l ih => exact fun hh => ih (isHeight_up hh x)

theorem up_mono (x : ℤ) {f g : ℤ → ℤ} (h : ∀ y, f y ≤ g y) (y : ℤ) : up x f y ≤ up x g y := by
  by_cases e : y = x + 1
  · subst e
    rw [up_at, up_at]
    exact max_le_max (h _) (add_le_add (min_le_min (h _) (h _)) le_rfl)
  · rw [up_of_ne e, up_of_ne e]
    exact h y

theorem run_mono (l : List ℤ) :
    ∀ {f g : ℤ → ℤ}, (∀ y, f y ≤ g y) → ∀ y, run l f y ≤ run l g y := by
  induction l with
  | nil => exact fun h => h
  | cons x l ih => exact fun h => ih (up_mono x h)

/-- The same parity everywhere. -/
def SameParity (f g : ℤ → ℤ) : Prop := ∀ y, (f y - g y) % 2 = 0

theorem sameParity_up {f g : ℤ → ℤ} (hf : IsHeight f) (hg : IsHeight g) (h : SameParity f g)
    (x : ℤ) : SameParity (up x f) (up x g) := by
  intro y
  by_cases e : y = x + 1
  · subst e
    have a1 := isHeight_up hf x x
    have a2 := isHeight_up hg x x
    rw [up_of_ne (by omega : x ≠ x + 1)] at a1 a2
    have := h x
    omega
  · rw [up_of_ne e, up_of_ne e]
    exact h y

/-- **One ring commutes with minima.** -/
theorem up_min {f g : ℤ → ℤ} (hf : IsHeight f) (hg : IsHeight g) (h : SameParity f g) (x y : ℤ) :
    up x (fun z => min (f z) (g z)) y = min (up x f y) (up x g y) := by
  by_cases e : y = x + 1
  · subst e
    rw [up_at, up_at, up_at]
    have f1 := hf x
    have f2 := hf (x + 1)
    have g1 := hg x
    have g2 := hg (x + 1)
    rw [add_two] at f2 g2
    have p1 := h x
    have p2 := h (x + 1)
    have p3 := h (x + 2)
    omega
  · rw [up_of_ne e, up_of_ne e, up_of_ne e]

theorem isHeight_min {f g : ℤ → ℤ} (hf : IsHeight f) (hg : IsHeight g) (h : SameParity f g) :
    IsHeight fun z => min (f z) (g z) := by
  intro x
  have f1 := hf x
  have g1 := hg x
  have p1 := h x
  have p2 := h (x + 1)
  dsimp only
  omega

/-- **The envelope property.** -/
theorem run_min (l : List ℤ) : ∀ {f g : ℤ → ℤ}, IsHeight f → IsHeight g → SameParity f g →
    ∀ y, run l (fun z => min (f z) (g z)) y = min (run l f y) (run l g y) := by
  induction l with
  | nil => intro f g _ _ _ y; rfl
  | cons x l ih =>
    intro f g hf hg h y
    have e : up x (fun z => min (f z) (g z)) = fun z => min (up x f z) (up x g z) :=
      funext fun z => up_min hf hg h x z
    rw [run_cons, run_cons, run_cons, e]
    exact ih (isHeight_up hf x) (isHeight_up hg x) (sameParity_up hf hg h x) y

/-- The steps of `f` are at least those of `g`: `f` has fewer particles. -/
def StepsLe (g f : ℤ → ℤ) : Prop := ∀ y, g (y + 1) - g y ≤ f (y + 1) - f y

/-- **Attractiveness** for one ring. -/
theorem stepsLe_up {f g : ℤ → ℤ} (hf : IsHeight f) (hg : IsHeight g) (h : StepsLe g f) (x : ℤ) :
    StepsLe (up x g) (up x f) := by
  intro y
  have f1 := hf x
  have f2 := hf (x + 1)
  have g1 := hg x
  have g2 := hg (x + 1)
  have s1 := h x
  have s2 := h (x + 1)
  rw [add_two] at f2 g2 s2
  by_cases e1 : y = x
  · subst e1
    rw [up_at, up_at, up_of_ne (by omega : y ≠ y + 1), up_of_ne (by omega : y ≠ y + 1)]
    omega
  by_cases e2 : y = x + 1
  · subst e2
    rw [add_two, up_of_ne (by omega : x + 2 ≠ x + 1), up_of_ne (by omega : x + 2 ≠ x + 1),
      up_at, up_at]
    omega
  rw [up_of_ne (by omega : y + 1 ≠ x + 1), up_of_ne (by omega : y + 1 ≠ x + 1), up_of_ne e2,
    up_of_ne e2]
  exact h y

theorem stepsLe_run (l : List ℤ) : ∀ {f g : ℤ → ℤ}, IsHeight f → IsHeight g → StepsLe g f →
    StepsLe (run l g) (run l f) := by
  induction l with
  | nil => intro f g _ _ h; exact h
  | cons x l ih =>
    intro f g hf hg h
    exact ih (isHeight_up hf x) (isHeight_up hg x) (stepsLe_up hf hg h x)

theorem StepsLe.incr {f g : ℤ → ℤ} (h : StepsLe g f) {x y : ℤ} (hxy : x ≤ y) :
    g y - g x ≤ f y - f x := by
  obtain ⟨n, rfl⟩ := Int.le.dest hxy
  clear hxy
  induction n with
  | zero => simp
  | succ n ih =>
    have := h (x + n)
    have e : x + ((n + 1 : ℕ) : ℤ) = x + n + 1 := by push_cast; ring
    rw [e]
    omega

/-- `f` up to `z`, then rising as fast as possible. -/
def leftPart (f : ℤ → ℤ) (z y : ℤ) : ℤ := if y ≤ z then f y else f z + (y - z)

/-- `f` from `z`, and before `z` falling as fast as possible. -/
def rightPart (f : ℤ → ℤ) (z y : ℤ) : ℤ := if z ≤ y then f y else f z + (z - y)

theorem isHeight_leftPart {f : ℤ → ℤ} (hf : IsHeight f) (z : ℤ) : IsHeight (leftPart f z) := by
  intro x
  unfold leftPart
  rcases lt_trichotomy x z with h | h | h
  · rw [if_pos (by omega), if_pos (by omega)]
    exact hf x
  · subst h
    rw [if_neg (by omega), if_pos le_rfl]
    omega
  · rw [if_neg (by omega), if_neg (by omega)]
    omega

theorem isHeight_rightPart {f : ℤ → ℤ} (hf : IsHeight f) (z : ℤ) :
    IsHeight (rightPart f z) := by
  intro x
  unfold rightPart
  rcases lt_trichotomy (x + 1) z with h | h | h
  · rw [if_neg (by omega), if_neg (by omega)]
    omega
  · subst h
    rw [if_pos le_rfl, if_neg (by omega)]
    omega
  · rw [if_pos (by omega), if_pos (by omega)]
    exact hf x

theorem abs_sub_le_of_isHeight {f : ℤ → ℤ} (hf : IsHeight f) {x y : ℤ} (h : x ≤ y) :
    f y - f x ≤ y - x ∧ x - y ≤ f y - f x ∧ (f y - f x - (y - x)) % 2 = 0 := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have := hf (x + n)
    have e : x + ((n + 1 : ℕ) : ℤ) = x + n + 1 := by push_cast; ring
    rw [e]
    omega

theorem le_leftPart {f : ℤ → ℤ} (hf : IsHeight f) (z y : ℤ) : f y ≤ leftPart f z y := by
  unfold leftPart
  split
  · exact le_rfl
  · have := (abs_sub_le_of_isHeight hf (by omega : z ≤ y)).1
    omega

theorem le_rightPart {f : ℤ → ℤ} (hf : IsHeight f) (z y : ℤ) : f y ≤ rightPart f z y := by
  unfold rightPart
  split
  · exact le_rfl
  · have := (abs_sub_le_of_isHeight hf (by omega : y ≤ z)).2.1
    omega

theorem min_parts {f : ℤ → ℤ} (hf : IsHeight f) (z : ℤ) :
    (fun y => min (leftPart f z y) (rightPart f z y)) = f := by
  funext y
  have h1 := le_leftPart hf z y
  have h2 := le_rightPart hf z y
  rcases le_total y z with h | h
  · have e : leftPart f z y = f y := if_pos h
    omega
  · have e : rightPart f z y = f y := if_pos h
    omega

theorem sameParity_parts {f : ℤ → ℤ} (hf : IsHeight f) (z : ℤ) :
    SameParity (leftPart f z) (rightPart f z) := by
  intro y
  unfold leftPart rightPart
  rcases le_total y z with h | h
  · have := (abs_sub_le_of_isHeight hf h).2.2
    rw [if_pos h]
    split
    · have e : y = z := by omega
      subst e
      omega
    · omega
  · have := (abs_sub_le_of_isHeight hf h).2.2
    rw [if_pos h]
    split
    · have e : y = z := by omega
      subst e
      omega
    · omega

/-- The height from `f` is the smaller of the heights from its two parts. -/
theorem run_parts (l : List ℤ) {f : ℤ → ℤ} (hf : IsHeight f) (z y : ℤ) :
    run l f y = min (run l (leftPart f z) y) (run l (rightPart f z) y) := by
  rw [← run_min l (isHeight_leftPart hf z) (isHeight_rightPart hf z) (sameParity_parts hf z),
    min_parts hf z]

theorem stepsLe_parts {f g : ℤ → ℤ} (hf : IsHeight f) (hg : IsHeight g) (z : ℤ) :
    StepsLe (rightPart g z) (leftPart f z) := by
  intro y
  have l := isHeight_leftPart hf z y
  have r := isHeight_rightPart hg z y
  rcases lt_or_ge y z with h | h
  · have e : rightPart g z (y + 1) - rightPart g z y = -1 := by
      unfold rightPart
      rw [if_neg (not_le.2 h)]
      split
      · have e : y + 1 = z := by omega
        rw [e]
        omega
      · omega
    omega
  · have e : leftPart f z (y + 1) - leftPart f z y = 1 := by
      unfold leftPart
      rw [if_neg (by omega : ¬ y + 1 ≤ z)]
      split
      · have e : y = z := by omega
        subst e
        omega
      · omega
    omega

/-- **The crossing lemma.** -/
theorem crossing (l : List ℤ) {f g : ℤ → ℤ} (hf : IsHeight f) (hg : IsHeight g) (z : ℤ)
    {x₁ x₂ : ℤ} (hx : x₁ ≤ x₂) (h2 : run l f x₂ = run l (leftPart f z) x₂)
    (h1 : run l g x₁ = run l (rightPart g z) x₁) :
    run l g x₂ - run l g x₁ ≤ run l f x₂ - run l f x₁ := by
  have a : run l f x₁ ≤ run l (leftPart f z) x₁ := run_mono l (le_leftPart hf z) x₁
  have b : run l g x₂ ≤ run l (rightPart g z) x₂ := run_mono l (le_rightPart hg z) x₂
  have c := (stepsLe_run l (isHeight_leftPart hf z) (isHeight_rightPart hg z)
    (stepsLe_parts hf hg z)).incr hx
  omega

/-! ## The link with the configurations -/

/-- The jump from `x` to `x + 1`, with the flux. -/
def jumpAt (x : ℤ) (S : Config × ℤ) : Config × ℤ :=
  if S.1 x = true ∧ S.1 (x + 1) = false then
    (flipSites S.1 {x, x + 1}, S.2 + gain S.1 {x, x + 1})
  else S

/-- The height of a state, if the height at `0` is `a` without flux. -/
def heightAt (a : ℤ) (S : Config × ℤ) : ℤ → ℤ := heightOf S.1 (a + 2 * S.2)

theorem heightAt_zero (a : ℤ) (S : Config × ℤ) : heightAt a S 0 = a + 2 * S.2 := by
  simp [heightAt, heightOf]

theorem heightAt_succ (a : ℤ) (S : Config × ℤ) (y : ℤ) :
    heightAt a S (y + 1) = heightAt a S y + stepOf (S.1 y) := by
  unfold heightAt heightOf
  rcases le_or_gt 0 y with h | h
  · have e : Finset.Ico (0 : ℤ) (y + 1) = insert y (Finset.Ico 0 y) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [if_pos (by omega : 0 ≤ y + 1), if_pos h, e, Finset.sum_insert (by simp)]
    ring
  · have e : Finset.Ico y (0 : ℤ) = insert y (Finset.Ico (y + 1) 0) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [if_neg (not_le.2 h), e, Finset.sum_insert (by simp)]
    rcases eq_or_lt_of_le (show y + 1 ≤ 0 by omega) with h0 | h0
    · rw [if_pos (by omega : 0 ≤ y + 1), h0]
      simp
    · rw [if_neg (not_le.2 h0)]
      ring

theorem isHeight_heightAt (a : ℤ) (S : Config × ℤ) : IsHeight (heightAt a S) := by
  intro y
  rw [heightAt_succ]
  unfold stepOf
  split <;> omega

theorem eq_of_steps {f g : ℤ → ℤ} (h0 : f 0 = g 0) (h : ∀ y, f (y + 1) - f y = g (y + 1) - g y) :
    f = g := by
  funext y
  induction y using Int.induction_on with
  | zero => exact h0
  | succ n ih =>
    have := h n
    omega
  | pred n ih =>
    have := h (-(n : ℤ) - 1)
    rw [sub_add_cancel] at this
    omega

/-- **A jump is a ring of the height.** -/
theorem heightAt_jumpAt (a x : ℤ) (S : Config × ℤ) :
    heightAt a (jumpAt x S) = up x (heightAt a S) := by
  have s1 := heightAt_succ a S x
  have s2 := heightAt_succ a S (x + 1)
  rw [add_two] at s2
  by_cases h : S.1 x = true ∧ S.1 (x + 1) = false
  swap
  · have e : up x (heightAt a S) = heightAt a S := by
      refine Function.update_eq_self_iff.2 (max_eq_left ?_)
      rw [s2]
      revert h
      unfold stepOf at s1 s2 ⊢
      cases h1 : S.1 x <;> cases h2 : S.1 (x + 1) <;> simp [h1, h2] at s1 ⊢ <;> omega
    rw [jumpAt, if_neg h, e]
  obtain ⟨h1, h2⟩ := h
  have v1 : heightAt a S (x + 1) = heightAt a S x - 1 := by
    rw [s1, h1]
    rfl
  have v2 : heightAt a S (x + 2) = heightAt a S x := by
    rw [s2, h2, v1]
    simp [stepOf]
  have new : up x (heightAt a S) (x + 1) = heightAt a S x + 1 := by
    rw [up_at, v1, v2, min_self]
    omega
  have flip : ∀ y, (jumpAt x S).1 y = if y = x then false else if y = x + 1 then true else S.1 y := by
    intro y
    rw [jumpAt, if_pos ⟨h1, h2⟩]
    change flipSites S.1 {x, x + 1} y = _
    unfold flipSites
    by_cases e1 : y = x
    · subst e1
      simp [h1]
    by_cases e2 : y = x + 1
    · subst e2
      simp [h2]
    simp [e1, e2]
  refine eq_of_steps ?_ fun y => ?_
  · rw [heightAt_zero]
    have flux : (jumpAt x S).2 = S.2 + gain S.1 {x, x + 1} := by rw [jumpAt, if_pos ⟨h1, h2⟩]
    have g : gain S.1 {x, x + 1} = if x + 1 = 0 then 1 else 0 := by
      unfold gain
      rw [Finset.sum_filter, Finset.sum_pair (by omega : x ≠ x + 1), h1, h2]
      simp only [if_true, Bool.false_eq_true, if_false]
      split_ifs <;> omega
    rw [flux, g]
    split
    · rename_i e
      have n0 : up x (heightAt a S) 0 = heightAt a S x + 1 := by rw [← e, new]
      have v0 : heightAt a S 0 = heightAt a S x - 1 := by rw [← e, v1]
      rw [heightAt_zero] at v0
      omega
    · rename_i e
      rw [up_of_ne (Ne.symm e), heightAt_zero, add_zero]
  · rw [heightAt_succ, flip]
    by_cases e1 : y = x
    · subst e1
      rw [if_pos rfl, new, up_of_ne (by omega : y ≠ y + 1)]
      simp [stepOf]
    by_cases e2 : y = x + 1
    · subst e2
      rw [if_neg e1, if_pos rfl, add_two, up_of_ne (by omega : x + 2 ≠ x + 1), new, v2]
      simp [stepOf]
    rw [if_neg e1, if_neg e2, up_of_ne (by omega : y + 1 ≠ x + 1), up_of_ne e2, heightAt_succ]
    ring

end FiniteRangeExclusion.Donsker
