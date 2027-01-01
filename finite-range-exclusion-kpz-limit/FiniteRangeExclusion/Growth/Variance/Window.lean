/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring

/-!
# Rising minima on a window

A state is any function `ℕ → ℤ`, read as the heights at the sites `0, 1, 2, ...`.  `raise j` lifts the
height at the site `j + 1` by two if it is a local minimum.  Written with minima,

`new height = min (old height + 2) (min (left neighbour + 1) (right neighbour + 1))`,

this makes sense for all functions, and one sees at once that `raise j` commutes with the minimum of
two states and with adding a constant (`MinPlus`).  `raiseLeft` and `raiseRight n` do the same at the
site `0`, which has only a right neighbour, and at the site `n`, seen from the left.

`path A` is the start whose step from `k` to `k + 1` goes up if `k ∈ A` and down otherwise.

`MinPlus.four`: for such a map the height at a site, as a function of two steps to its left, has a
mixed second difference of one sign.  This is the reason for the concavity in `Concave.lean`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

/-- The map commutes with the minimum of two states and with adding a constant. -/
structure MinPlus (Φ : (ℕ → ℤ) → ℕ → ℤ) : Prop where
  inf : ∀ (h g : ℕ → ℤ) (x : ℕ), Φ (fun y ↦ min (h y) (g y)) x = min (Φ h x) (Φ g x)
  add : ∀ (h : ℕ → ℤ) (c : ℤ) (x : ℕ), Φ (fun y ↦ h y + c) x = Φ h x + c

namespace MinPlus

variable {Φ Ψ : (ℕ → ℤ) → ℕ → ℤ}

theorem refl : MinPlus fun h ↦ h :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem comp (hΦ : MinPlus Φ) (hΨ : MinPlus Ψ) : MinPlus fun h ↦ Φ (Ψ h) := by
  constructor
  · intro h g x
    have e : Ψ (fun y ↦ min (h y) (g y)) = fun y ↦ min (Ψ h y) (Ψ g y) := funext (hΨ.inf h g)
    simp only [e]
    exact hΦ.inf _ _ x
  · intro h c x
    have e : Ψ (fun y ↦ h y + c) = fun y ↦ Ψ h y + c := funext (hΨ.add h c)
    simp only [e]
    exact hΦ.add _ c x

theorem mono (hΦ : MinPlus Φ) {h g : ℕ → ℤ} (hg : ∀ x, h x ≤ g x) (x : ℕ) : Φ h x ≤ Φ g x := by
  have e : (fun y ↦ min (h y) (g y)) = h := funext fun y ↦ min_eq_left (hg y)
  have e1 := hΦ.inf h g x
  rw [e] at e1
  exact min_eq_left_iff.1 e1.symm

/-- Lower the heights at the sites up to `i`, or up to `j`, or both, by two each.  The height at `x`
afterwards satisfies the inequality of a concave function. -/
theorem four (hΦ : MinPlus Φ) (h : ℕ → ℤ) {i j : ℕ} (hij : i < j) (x : ℕ) :
    Φ (fun y ↦ h y - (if y ≤ i then 2 else 0) - if y ≤ j then 2 else 0) x + Φ h x ≤
      Φ (fun y ↦ h y - if y ≤ i then 2 else 0) x + Φ (fun y ↦ h y - if y ≤ j then 2 else 0) x := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, a = fun y ↦ h y + if y ≤ i then 0 else 4 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℤ, b = fun y ↦ h y + if i < y ∧ y ≤ j then 0 else 4 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ, c = fun y ↦ h y + if y ≤ j then 4 else 0 := ⟨_, rfl⟩
  have key : ∀ u v w : ℤ, Φ (fun y ↦ min (a y + u) (min (b y + v) (c y + w))) x =
      min (Φ a x + u) (min (Φ b x + v) (Φ c x + w)) := by
    intro u v w
    rw [hΦ.inf (fun y ↦ a y + u) (fun y ↦ min (b y + v) (c y + w)) x,
      hΦ.inf (fun y ↦ b y + v) (fun y ↦ c y + w) x, hΦ.add, hΦ.add, hΦ.add]
  have e0 : h = fun y ↦ min (a y + 0) (min (b y + 0) (c y + 0)) := by
    funext y
    simp only [ha, hb, hc]
    split_ifs <;> omega
  have e1 : (fun y ↦ h y - if y ≤ i then 2 else 0) =
      fun y ↦ min (a y + -2) (min (b y + 0) (c y + 0)) := by
    funext y
    simp only [ha, hb, hc]
    split_ifs <;> omega
  have e2 : (fun y ↦ h y - if y ≤ j then 2 else 0) =
      fun y ↦ min (a y + -2) (min (b y + -2) (c y + 0)) := by
    funext y
    simp only [ha, hb, hc]
    split_ifs <;> omega
  have e3 : (fun y ↦ h y - (if y ≤ i then 2 else 0) - if y ≤ j then 2 else 0) =
      fun y ↦ min (a y + -4) (min (b y + -2) (c y + 0)) := by
    funext y
    simp only [ha, hb, hc]
    split_ifs <;> omega
  have k0 : Φ h x = min (Φ a x + 0) (min (Φ b x + 0) (Φ c x + 0)) := by
    rw [← key, ← e0]
  rw [e1, e2, e3, key, key, key, k0]
  omega

end MinPlus

/-! ### The moves -/

/-- The height at the site `j + 1` rises by two if it is a local minimum. -/
def raise (j : ℕ) (h : ℕ → ℤ) : ℕ → ℤ :=
  Function.update h (j + 1) (min (h (j + 1) + 2) (min (h j + 1) (h (j + 2) + 1)))

/-- The height at the site `0` rises by two if the first step goes up. -/
def raiseLeft (h : ℕ → ℤ) : ℕ → ℤ :=
  Function.update h 0 (min (h 0 + 2) (h 1 + 1))

/-- The height at the site `n` rises by two if the step before it goes down. -/
def raiseRight (n : ℕ) (h : ℕ → ℤ) : ℕ → ℤ :=
  Function.update h n (min (h n + 2) (h (n - 1) + 1))

theorem raise_apply (j : ℕ) (h : ℕ → ℤ) (x : ℕ) : raise j h x =
    if x = j + 1 then min (h (j + 1) + 2) (min (h j + 1) (h (j + 2) + 1)) else h x := by
  rw [raise, Function.update_apply]

theorem raiseLeft_apply (h : ℕ → ℤ) (x : ℕ) :
    raiseLeft h x = if x = 0 then min (h 0 + 2) (h 1 + 1) else h x := by
  rw [raiseLeft, Function.update_apply]

theorem raiseRight_apply (n : ℕ) (h : ℕ → ℤ) (x : ℕ) :
    raiseRight n h x = if x = n then min (h n + 2) (h (n - 1) + 1) else h x := by
  rw [raiseRight, Function.update_apply]

theorem minPlus_raise (j : ℕ) : MinPlus (raise j) := by
  constructor
  · intro h g x
    simp only [raise_apply]
    split_ifs <;> omega
  · intro h c x
    simp only [raise_apply]
    split_ifs <;> omega

theorem minPlus_raiseLeft : MinPlus raiseLeft := by
  constructor
  · intro h g x
    simp only [raiseLeft_apply]
    split_ifs <;> omega
  · intro h c x
    simp only [raiseLeft_apply]
    split_ifs <;> omega

theorem minPlus_raiseRight (n : ℕ) : MinPlus (raiseRight n) := by
  constructor
  · intro h g x
    simp only [raiseRight_apply]
    split_ifs <;> omega
  · intro h c x
    simp only [raiseRight_apply]
    split_ifs <;> omega

/-! ### States whose steps are at most one -/

/-- Up to the site `n` neighbouring heights differ by at most one. -/
def Slow (n : ℕ) (h : ℕ → ℤ) : Prop :=
  ∀ x < n, h (x + 1) ≤ h x + 1 ∧ h x ≤ h (x + 1) + 1

theorem slow_raise {n j : ℕ} (hj : j + 1 < n) {h : ℕ → ℤ} (hh : Slow n h) : Slow n (raise j h) := by
  intro x hx
  have h1 := hh x hx
  have h2 : h (j + 1) ≤ h j + 1 ∧ h j ≤ h (j + 1) + 1 := hh j (by omega)
  have h3 : h (j + 2) ≤ h (j + 1) + 1 ∧ h (j + 1) ≤ h (j + 2) + 1 := hh (j + 1) hj
  simp only [raise_apply]
  rcases eq_or_ne x j with rfl | h4
  · split_ifs <;> omega
  · rcases eq_or_ne x (j + 1) with rfl | h5
    · have h6 : h (j + 1 + 1) = h (j + 2) := rfl
      split_ifs <;> omega
    · split_ifs <;> omega

theorem slow_raiseLeft {n : ℕ} {h : ℕ → ℤ} (hh : Slow n h) : Slow n (raiseLeft h) := by
  intro x hx
  have h1 := hh x hx
  rw [raiseLeft_apply h (x + 1), raiseLeft_apply h x, if_neg (Nat.succ_ne_zero x)]
  rcases eq_or_ne x 0 with rfl | h2
  · have h3 : h (0 + 1) = h 1 := rfl
    rw [if_pos rfl]
    omega
  · rw [if_neg h2]
    exact h1

theorem slow_raiseRight {n : ℕ} {h : ℕ → ℤ} (hh : Slow n h) : Slow n (raiseRight n h) := by
  intro x hx
  have h1 := hh x hx
  simp only [raiseRight_apply]
  rcases eq_or_ne n (x + 1) with rfl | h2
  · have h3 : h (x + 1 - 1) = h x := rfl
    split_ifs <;> omega
  · split_ifs <;> omega

theorem le_raise {n j : ℕ} (hj : j + 1 < n) {h : ℕ → ℤ} (hh : Slow n h) (x : ℕ) :
    h x ≤ raise j h x := by
  have h2 : h (j + 1) ≤ h j + 1 ∧ h j ≤ h (j + 1) + 1 := hh j (by omega)
  have h3 : h (j + 2) ≤ h (j + 1) + 1 ∧ h (j + 1) ≤ h (j + 2) + 1 := hh (j + 1) hj
  rw [raise_apply]
  split_ifs with h4
  · subst h4
    omega
  · exact le_rfl

theorem le_raiseLeft {n : ℕ} (hn : 0 < n) {h : ℕ → ℤ} (hh : Slow n h) (x : ℕ) :
    h x ≤ raiseLeft h x := by
  have h2 : h 1 ≤ h 0 + 1 ∧ h 0 ≤ h 1 + 1 := hh 0 hn
  rw [raiseLeft_apply]
  split_ifs with h4
  · subst h4
    omega
  · exact le_rfl

theorem le_raiseRight {n : ℕ} (hn : 0 < n) {h : ℕ → ℤ} (hh : Slow n h) (x : ℕ) :
    h x ≤ raiseRight n h x := by
  have h2 := hh (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn] at h2
  rw [raiseRight_apply]
  split_ifs with h4
  · subst h4
    omega
  · exact le_rfl

/-! ### Starts -/

/-- The start at height `0` at the site `0` whose step from `k` to `k + 1` goes up if `k ∈ A`. -/
def path (A : Finset ℕ) (x : ℕ) : ℤ :=
  ∑ k ∈ range x, if k ∈ A then 1 else -1

@[simp]
theorem path_zero (A : Finset ℕ) : path A 0 = 0 := by
  rw [path, range_zero, sum_empty]

theorem path_succ (A : Finset ℕ) (x : ℕ) : path A (x + 1) = path A x + if x ∈ A then 1 else -1 := by
  rw [path, sum_range_succ, path]

theorem slow_path (n : ℕ) (A : Finset ℕ) : Slow n (path A) := by
  intro x _
  rw [path_succ]
  split_ifs <;> omega

theorem path_congr {A B : Finset ℕ} {x : ℕ} (h : ∀ k < x, k ∈ A ↔ k ∈ B) : path A x = path B x := by
  refine sum_congr rfl fun k hk ↦ ?_
  have e := h k (mem_range.1 hk)
  by_cases hA : k ∈ A
  · rw [if_pos hA, if_pos (e.1 hA)]
  · rw [if_neg hA, if_neg fun hB ↦ hA (e.2 hB)]

/-- One more step up raises all heights to its right by two. -/
theorem path_insert {A : Finset ℕ} {k : ℕ} (hk : k ∉ A) (x : ℕ) :
    path (insert k A) x = path A x + if k < x then 2 else 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [path_succ, path_succ, ih]
    rcases eq_or_ne x k with rfl | h
    · rw [if_pos (mem_insert_self _ _), if_neg hk, if_neg (lt_irrefl _), if_pos (Nat.lt_add_one _)]
      ring
    · have e : (if x ∈ insert k A then (1 : ℤ) else -1) = if x ∈ A then 1 else -1 :=
        if_congr (mem_insert.trans (or_iff_right h)) rfl rfl
      rw [e]
      split_ifs <;> omega

theorem path_erase {A : Finset ℕ} {k : ℕ} (hk : k ∈ A) (x : ℕ) :
    path (A.erase k) x = path A x - if k < x then 2 else 0 := by
  have h := path_insert (notMem_erase k A) x
  rw [insert_erase hk] at h
  rw [h]
  ring

/-- A minimum at the site `j + 1` rises: the steps before and after it change places. -/
theorem raise_path (j : ℕ) (A : Finset ℕ) :
    raise j (path A) = path (if j ∉ A ∧ j + 1 ∈ A then insert j (A.erase (j + 1)) else A) := by
  have h1 : path A (j + 1) = path A j + if j ∈ A then 1 else -1 := path_succ A j
  have h2 : path A (j + 2) = path A (j + 1) + if j + 1 ∈ A then 1 else -1 := path_succ A (j + 1)
  funext x
  rw [raise_apply]
  split_ifs with h3 h4 h4
  · subst h3
    rw [path_insert (fun h ↦ h4.1 (mem_of_mem_erase h)), path_erase h4.2,
      if_neg (lt_irrefl _), if_pos (by omega)]
    rw [if_neg h4.1] at h1
    rw [if_pos h4.2] at h2
    omega
  · subst h3
    by_cases h5 : j ∈ A
    · rw [if_pos h5] at h1
      split_ifs at h2 <;> omega
    · have h6 : j + 1 ∉ A := fun h6 ↦ h4 ⟨h5, h6⟩
      rw [if_neg h5] at h1
      rw [if_neg h6] at h2
      omega
  · rw [path_insert (fun h ↦ h4.1 (mem_of_mem_erase h)), path_erase h4.2]
    split_ifs <;> omega
  · rfl

/-- If the first step goes up, the site `0` rises, and the first step goes down. -/
theorem raiseLeft_path_of_mem {A : Finset ℕ} (h : 0 ∈ A) :
    raiseLeft (path A) = fun x ↦ path (A.erase 0) x + 2 := by
  have h1 : path A 1 = path A 0 + if 0 ∈ A then 1 else -1 := path_succ A 0
  rw [path_zero, if_pos h] at h1
  funext x
  rw [raiseLeft_apply, path_erase h]
  rcases eq_or_ne x 0 with rfl | h2
  · rw [path_zero]
    split_ifs <;> omega
  · split_ifs <;> omega

theorem raiseLeft_path_of_notMem {A : Finset ℕ} (h : 0 ∉ A) : raiseLeft (path A) = path A := by
  have h1 : path A 1 = path A 0 + if 0 ∈ A then 1 else -1 := path_succ A 0
  rw [path_zero, if_neg h] at h1
  funext x
  rw [raiseLeft_apply]
  split_ifs with h2
  · subst h2
    rw [path_zero]
    omega
  · rfl

/-- If the last step goes down, the last site rises, and the last step goes up. -/
theorem raiseRight_path_of_notMem {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (h : n - 1 ∉ A) {x : ℕ}
    (hx : x ≤ n) : raiseRight n (path A) x = path (insert (n - 1) A) x := by
  have h1 := path_succ A (n - 1)
  rw [Nat.sub_add_cancel hn, if_neg h] at h1
  rw [raiseRight_apply, path_insert h]
  rcases eq_or_ne x n with rfl | h2
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem raiseRight_path_of_mem {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (h : n - 1 ∈ A) :
    raiseRight n (path A) = path A := by
  have h1 := path_succ A (n - 1)
  rw [Nat.sub_add_cancel hn, if_pos h] at h1
  funext x
  rw [raiseRight_apply]
  split_ifs with h2
  · subst h2
    omega
  · rfl

end FiniteRangeExclusion.Growth.Variance
