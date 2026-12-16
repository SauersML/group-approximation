/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Proof of the statement in `ShiftSimilar/Challenge.lean`

The shared block repeats the Challenge's definitions byte for byte: the registry compares the two
files constant by constant, and the Challenge may import nothing but Mathlib.

Let `c_m = 4 * 2 ^ m`. The example is the group `G` of all permutations `g` of `ℕ` with this property:
for every `k ≥ 0`, `g` fixes `c_m + k` for all large `m` (how large may depend on `g` and `k`).

* `G` is a group, and it is infinite because it contains the transpositions `(0 n)`.
* `G` is shift-similar. If `i` and `g (i + 1)` are large then `ψ_j(g)(i) = g (i + 1) - 1`. So if `g`
  fixes `c_m + (k + 1)` then `ψ_j(g)` fixes `c_m + k`.
* The germ shifting map of `G` is not onto. For `h ∈ G` the permutation `ψ_j(h)` fixes `c_m - 1` for
  all large `m`, because `h` fixes `c_m`. But the permutation `t` that exchanges `c_m - 2` and
  `c_m - 1` for every `m` lies in `G`: the gaps between the numbers `c_m` grow, so for fixed `k` the
  number `c_m + k` is not of the form `c_n - 2` or `c_n - 1` once `m` is large.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `ShiftSimilar/Challenge.lean` and `ShiftSimilar/Solution.lean`)

set_option autoImplicit false

namespace ShiftSimilar

/-- The bijection `s_j : ℕ → ℕ ∖ {j}` of Definition 3.1: it sends `i` to `i` for `i < j` and to
`i + 1` for `i ≥ j`. -/
def skipAt (j i : ℕ) : ℕ :=
  if i < j then i else i + 1

/-- The inverse of `skipAt j` on `ℕ ∖ {j}`. Its value at `j` itself is never used. -/
def unskipAt (j i : ℕ) : ℕ :=
  if i ≤ j then i else i - 1

theorem skipAt_ne (j i : ℕ) : skipAt j i ≠ j := by
  unfold skipAt
  split_ifs <;> omega

theorem unskipAt_skipAt (j i : ℕ) : unskipAt j (skipAt j i) = i := by
  unfold unskipAt skipAt
  split_ifs <;> omega

theorem skipAt_unskipAt {j i : ℕ} (h : i ≠ j) : skipAt j (unskipAt j i) = i := by
  unfold unskipAt skipAt
  split_ifs <;> omega

/-- The shifting map `ψ_j` of Definition 3.1: `ψ_j(g) = s_{g(j)}⁻¹ ∘ g ∘ s_j`. Delete `j` from the
domain and `g j` from the range, and number both sets by `ℕ` again. -/
def shiftingMap (j : ℕ) (g : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun i := unskipAt (g j) (g (skipAt j i))
  invFun i := unskipAt j (g.symm (skipAt (g j) i))
  left_inv i := by
    have h : g (skipAt j i) ≠ g j := fun e => skipAt_ne j i (g.injective e)
    change unskipAt j (g.symm (skipAt (g j) (unskipAt (g j) (g (skipAt j i))))) = i
    rw [skipAt_unskipAt h, Equiv.symm_apply_apply, unskipAt_skipAt]
  right_inv i := by
    have h : g.symm (skipAt (g j) i) ≠ j := fun e =>
      skipAt_ne (g j) i ((Equiv.symm_apply_eq g).mp e)
    change unskipAt (g j) (g (skipAt j (unskipAt j (g.symm (skipAt (g j) i))))) = i
    rw [skipAt_unskipAt h, Equiv.apply_symm_apply, unskipAt_skipAt]

/-- Definition 3.1: a group `G` of permutations of `ℕ` is shift-similar if `ψ_j(g) ∈ G` for all
`g ∈ G` and all `j`. -/
def IsShiftSimilar (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ g ∈ G, ∀ j : ℕ, shiftingMap j g ∈ G

/-- Two permutations of `ℕ` have the same germ at infinity: they agree from some point on, that is,
outside a finite set (Definition 3.14 and the sentence after it). -/
def SameGerm (g h : Equiv.Perm ℕ) : Prop :=
  ∃ m : ℕ, ∀ i : ℕ, m ≤ i → g i = h i

/-- Definition 3.17: an infinite shift-similar group `G` is strongly shift-similar if the germ
shifting map `ψ_∞`, which sends the germ of `h` to the germ of `ψ_j(h)`, is surjective: every element
of `G` has the germ of some `ψ_j(h)` with `h ∈ G`. The germ of `ψ_j(h)` does not depend on `j`
(Lemma 3.15), so the first shifting map is used. -/
def IsStronglyShiftSimilar (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  Infinite G ∧ IsShiftSimilar G ∧ ∀ g ∈ G, ∃ h ∈ G, SameGerm (shiftingMap 0 h) g

-- END SHARED BLOCK

/-! ### The shifting maps far from the origin -/

theorem shiftingMap_apply_of_lt {j i : ℕ} {g : Equiv.Perm ℕ} (hj : j ≤ i) (hg : g j < g (i + 1)) :
    shiftingMap j g i = g (i + 1) - 1 := by
  change unskipAt (g j) (g (skipAt j i)) = g (i + 1) - 1
  have hlt : ¬ i < j := by omega
  have hle : ¬ g (i + 1) ≤ g j := by omega
  have e : skipAt j i = i + 1 := by
    unfold skipAt
    rw [if_neg hlt]
  rw [e]
  unfold unskipAt
  rw [if_neg hle]

/-! ### The numbers `4 * 2 ^ m` -/

/-- `center m = 4 * 2 ^ m`. -/
def center : ℕ → ℕ
  | 0 => 4
  | m + 1 => 2 * center m

theorem center_succ (m : ℕ) : center (m + 1) = 2 * center m := rfl

theorem center_eq_four_mul (m : ℕ) : ∃ c : ℕ, center m = 4 * c ∧ 0 < c := by
  induction m with
  | zero => exact ⟨1, rfl, by omega⟩
  | succ m ih =>
    obtain ⟨c, hc, hpos⟩ := ih
    refine ⟨2 * c, ?_, by omega⟩
    rw [center_succ, hc]
    omega

theorem lt_center (m : ℕ) : m < center m := by
  induction m with
  | zero =>
    change 0 < 4
    omega
  | succ m ih =>
    rw [center_succ]
    omega

theorem center_le_center_add (m d : ℕ) : center m ≤ center (m + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have e : center (m + (d + 1)) = 2 * center (m + d) := rfl
    omega

/-- No number `center n` lies strictly between `center m` and `2 * center m`. -/
theorem center_ne_center_add {m k : ℕ} (hk : 0 < k) (hkm : k < center m) (n : ℕ) :
    center m + k ≠ center n := by
  intro h
  rcases Nat.lt_or_ge m n with hmn | hmn
  · obtain ⟨d, rfl⟩ : ∃ d, n = m + 1 + d := ⟨n - (m + 1), by omega⟩
    have h1 := center_le_center_add (m + 1) d
    have h2 := center_succ m
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    have h1 := center_le_center_add n d
    omega

/-! ### The group -/

/-- For every `k`, the permutation `g` fixes `center m + k` for all large `m`. -/
def FixesRightOfCenters (g : Equiv.Perm ℕ) : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → g (center m + k) = center m + k

theorem FixesRightOfCenters.one : FixesRightOfCenters 1 :=
  fun _ => ⟨0, fun _ _ => Equiv.Perm.one_apply _⟩

theorem FixesRightOfCenters.mul {g h : Equiv.Perm ℕ} (hg : FixesRightOfCenters g)
    (hh : FixesRightOfCenters h) : FixesRightOfCenters (g * h) := by
  intro k
  obtain ⟨M, hM⟩ := hg k
  obtain ⟨L, hL⟩ := hh k
  refine ⟨M + L, fun m hm => ?_⟩
  have h1 : M ≤ m := by omega
  have h2 : L ≤ m := by omega
  rw [Equiv.Perm.mul_apply, hL m h2, hM m h1]

theorem FixesRightOfCenters.inv {g : Equiv.Perm ℕ} (hg : FixesRightOfCenters g) :
    FixesRightOfCenters g⁻¹ := by
  intro k
  obtain ⟨M, hM⟩ := hg k
  exact ⟨M, fun m hm => Equiv.Perm.inv_eq_iff_eq.mpr (hM m hm).symm⟩

/-- The example: all permutations that, for every `k`, fix `center m + k` for all large `m`. -/
def exampleGroup : Subgroup (Equiv.Perm ℕ) where
  carrier := {g | FixesRightOfCenters g}
  mul_mem' {g h} hg hh := FixesRightOfCenters.mul (g := g) (h := h) hg hh
  one_mem' := FixesRightOfCenters.one
  inv_mem' {g} hg := FixesRightOfCenters.inv (g := g) hg

theorem mem_exampleGroup {g : Equiv.Perm ℕ} : g ∈ exampleGroup ↔ FixesRightOfCenters g :=
  Iff.rfl

/-! ### It is infinite and shift-similar -/

theorem swap_mem (n : ℕ) : Equiv.swap (0 : ℕ) (n + 1) ∈ exampleGroup := by
  rw [mem_exampleGroup]
  intro k
  refine ⟨n + 1, fun m hm => ?_⟩
  have h := lt_center m
  have h0 : center m + k ≠ 0 := by omega
  have h1 : center m + k ≠ n + 1 := by omega
  exact Equiv.swap_apply_of_ne_of_ne h0 h1

theorem infinite_exampleGroup : Infinite exampleGroup := by
  refine Infinite.of_injective
    (fun n : ℕ => (⟨Equiv.swap (0 : ℕ) (n + 1), swap_mem n⟩ : exampleGroup)) ?_
  intro a b hab
  have h : Equiv.swap (0 : ℕ) (a + 1) 0 = Equiv.swap (0 : ℕ) (b + 1) 0 :=
    congrArg (fun g : exampleGroup => (g : Equiv.Perm ℕ) 0) hab
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at h
  omega

theorem isShiftSimilar_exampleGroup : IsShiftSimilar exampleGroup := by
  intro g hg j
  rw [mem_exampleGroup] at hg ⊢
  intro k
  obtain ⟨M, hM⟩ := hg (k + 1)
  refine ⟨M + j + g j, fun m hm => ?_⟩
  have hc := lt_center m
  have hMm : M ≤ m := by omega
  have e : g (center m + k + 1) = center m + k + 1 := hM m hMm
  have h1 : j ≤ center m + k := by omega
  have h2 : g j < g (center m + k + 1) := by
    rw [e]
    omega
  rw [shiftingMap_apply_of_lt h1 h2, e, Nat.add_sub_cancel]

/-! ### An element whose germ is not a shifted germ -/

/-- `n` is one of the numbers `center m`. -/
def IsCenter (n : ℕ) : Prop :=
  ∃ m : ℕ, n = center m

theorem IsCenter.eq_four_mul {n : ℕ} (h : IsCenter n) : ∃ c : ℕ, n = 4 * c ∧ 0 < c := by
  obtain ⟨m, rfl⟩ := h
  exact center_eq_four_mul m

open Classical in
/-- Exchange `center m - 1` and `center m - 2` for every `m`. -/
noncomputable def exchange (x : ℕ) : ℕ :=
  if IsCenter (x + 1) then x - 1 else if IsCenter (x + 2) then x + 1 else x

theorem exchange_of_isCenter_succ {x : ℕ} (h : IsCenter (x + 1)) : exchange x = x - 1 := by
  unfold exchange
  rw [if_pos h]

theorem exchange_of_isCenter_add_two {x : ℕ} (h1 : ¬ IsCenter (x + 1)) (h2 : IsCenter (x + 2)) :
    exchange x = x + 1 := by
  unfold exchange
  rw [if_neg h1, if_pos h2]

theorem exchange_of_not {x : ℕ} (h1 : ¬ IsCenter (x + 1)) (h2 : ¬ IsCenter (x + 2)) :
    exchange x = x := by
  unfold exchange
  rw [if_neg h1, if_neg h2]

theorem exchange_exchange (x : ℕ) : exchange (exchange x) = x := by
  by_cases h1 : IsCenter (x + 1)
  · obtain ⟨c, hc, hpos⟩ := h1.eq_four_mul
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    have h2 : ¬ IsCenter (y + 1) := by
      intro h
      obtain ⟨d, hd, _⟩ := h.eq_four_mul
      omega
    have h3 : IsCenter (y + 2) := h1
    have e1 : exchange (y + 1) = y := exchange_of_isCenter_succ h1
    have e2 : exchange y = y + 1 := exchange_of_isCenter_add_two h2 h3
    rw [e1, e2]
  · by_cases h2 : IsCenter (x + 2)
    · have h3 : IsCenter (x + 1 + 1) := h2
      have e1 : exchange x = x + 1 := exchange_of_isCenter_add_two h1 h2
      have e2 : exchange (x + 1) = x := exchange_of_isCenter_succ h3
      rw [e1, e2]
    · have e : exchange x = x := exchange_of_not h1 h2
      rw [e, e]

/-- `exchange` as a permutation. -/
noncomputable def exchangePerm : Equiv.Perm ℕ where
  toFun := exchange
  invFun := exchange
  left_inv := exchange_exchange
  right_inv := exchange_exchange

theorem exchangePerm_apply (x : ℕ) : exchangePerm x = exchange x := rfl

theorem exchangePerm_mem : exchangePerm ∈ exampleGroup := by
  rw [mem_exampleGroup]
  intro k
  refine ⟨k + 2, fun m hm => ?_⟩
  have hc := lt_center m
  have h1 : ¬ IsCenter (center m + k + 1) := by
    rintro ⟨n, hn⟩
    exact center_ne_center_add (m := m) (k := k + 1) (by omega) (by omega) n hn
  have h2 : ¬ IsCenter (center m + k + 2) := by
    rintro ⟨n, hn⟩
    exact center_ne_center_add (m := m) (k := k + 2) (by omega) (by omega) n hn
  rw [exchangePerm_apply, exchange_of_not h1 h2]

theorem not_isStronglyShiftSimilar_exampleGroup : ¬ IsStronglyShiftSimilar exampleGroup := by
  rintro ⟨_, _, hsurj⟩
  obtain ⟨h, hh, M, hM⟩ := hsurj exchangePerm exchangePerm_mem
  rw [mem_exampleGroup] at hh
  obtain ⟨L, hL⟩ := hh 0
  obtain ⟨m, hLm, hMm, h0m⟩ : ∃ m, L ≤ m ∧ M ≤ m ∧ h 0 ≤ m :=
    ⟨L + M + h 0, by omega, by omega, by omega⟩
  have hc := lt_center m
  obtain ⟨c, hc4, hpos⟩ := center_eq_four_mul m
  obtain ⟨i, hi⟩ : ∃ i, center m = i + 1 := ⟨center m - 1, by omega⟩
  have e : h (i + 1) = i + 1 := by
    rw [← hi]
    exact hL m hLm
  have hlt : h 0 < h (i + 1) := by
    rw [e]
    omega
  have e1 : shiftingMap 0 h i = i := by
    rw [shiftingMap_apply_of_lt (Nat.zero_le i) hlt, e, Nat.add_sub_cancel]
  have hcenter : IsCenter (i + 1) := ⟨m, hi.symm⟩
  have e2 : exchangePerm i = i - 1 := by
    rw [exchangePerm_apply, exchange_of_isCenter_succ hcenter]
  have hMi : M ≤ i := by omega
  have key := hM i hMi
  rw [e1, e2] at key
  omega

/-- **Mallery and Zaremsky, Question 3.18.** There is an infinite shift-similar group that is not
strongly shift-similar. -/
theorem mallery_zaremsky_question_3_18 :
    ∃ G : Subgroup (Equiv.Perm ℕ),
      Infinite G ∧ IsShiftSimilar G ∧ ¬ IsStronglyShiftSimilar G := by
  exact ⟨exampleGroup, infinite_exampleGroup, isShiftSimilar_exampleGroup,
    not_isStronglyShiftSimilar_exampleGroup⟩

end ShiftSimilar
