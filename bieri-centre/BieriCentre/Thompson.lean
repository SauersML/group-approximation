/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Thompson's group F and marked partitions

Everything happens in the group `ℚ ≃o ℚ` of order automorphisms of the rational numbers. The map
`mu i` (`i ≥ 1`) carries the two intervals `[i-1, i]` and `[i, i+1]` onto the two halves of
`[i-1, i]`, is the identity below them and the shift by `-1` above them. Products of such maps are
forests of binary trees: `Forest m n e` says that `e` is a forest with `m` roots and `n` leaves.

* `Forest.head_or`: a root of a forest is either split at the very beginning, or it is a leaf.
* `Forest.ore`: two forests with the same roots have a common refinement.
* `Marked n h`: `h` is a marked partition of `[0, 1]` into `n` intervals.
* `thompson`: Thompson's group F, the marked partitions into one interval.
* `omegaSet`: the set of all break points, on which the group acts.
* `omega_inv`, `omega_left`, `omega_trans`, `omega_infinite`, `thompson_eq_one`, `omega_mirror`,
  `thompson_mirror`: the properties used elsewhere.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

/-! ### The maps `mu i` -/

/-- The function of `mu i`. -/
def muFun (i : ℕ) (x : ℚ) : ℚ :=
  if x ≤ (i : ℚ) - 1 then x else if x ≤ (i : ℚ) + 1 then (x + i - 1) / 2 else x - 1

/-- The inverse of `muFun i`. -/
def muInv (i : ℕ) (y : ℚ) : ℚ :=
  if y ≤ (i : ℚ) - 1 then y else if y ≤ (i : ℚ) then 2 * y - i + 1 else y + 1

lemma muFun_low {i : ℕ} {x : ℚ} (h : x ≤ (i : ℚ) - 1) : muFun i x = x := ite_eq_left h

lemma muFun_mid {i : ℕ} {x : ℚ} (h : (i : ℚ) - 1 ≤ x) (h' : x ≤ (i : ℚ) + 1) :
    muFun i x = (x + i - 1) / 2 := by
  by_cases h1 : x ≤ (i : ℚ) - 1
  · rw [muFun, ite_eq_left h1]
    linarith
  · rw [muFun, ite_eq_right h1, ite_eq_left h']

lemma muFun_high {i : ℕ} {x : ℚ} (h : (i : ℚ) + 1 ≤ x) : muFun i x = x - 1 := by
  have h1 : ¬ x ≤ (i : ℚ) - 1 := not_le.mpr (by linarith)
  by_cases h2 : x ≤ (i : ℚ) + 1
  · rw [muFun, ite_eq_right h1, ite_eq_left h2]
    linarith
  · rw [muFun, ite_eq_right h1, ite_eq_right h2]

lemma muInv_low {i : ℕ} {y : ℚ} (h : y ≤ (i : ℚ) - 1) : muInv i y = y := ite_eq_left h

lemma muInv_mid {i : ℕ} {y : ℚ} (h : (i : ℚ) - 1 ≤ y) (h' : y ≤ (i : ℚ)) :
    muInv i y = 2 * y - i + 1 := by
  by_cases h1 : y ≤ (i : ℚ) - 1
  · rw [muInv, ite_eq_left h1]
    linarith
  · rw [muInv, ite_eq_right h1, ite_eq_left h']

lemma muInv_high {i : ℕ} {y : ℚ} (h : (i : ℚ) ≤ y) : muInv i y = y + 1 := by
  have h1 : ¬ y ≤ (i : ℚ) - 1 := not_le.mpr (by linarith)
  by_cases h2 : y ≤ (i : ℚ)
  · rw [muInv, ite_eq_right h1, ite_eq_left h2]
    linarith
  · rw [muInv, ite_eq_right h1, ite_eq_right h2]

lemma muInv_muFun (i : ℕ) (x : ℚ) : muInv i (muFun i x) = x := by
  rcases le_total x ((i : ℚ) - 1) with h | h
  · rw [muFun_low h, muInv_low h]
  · rcases le_total x ((i : ℚ) + 1) with h' | h'
    · rw [muFun_mid h h', muInv_mid (by linarith) (by linarith)]
      ring
    · rw [muFun_high h', muInv_high (by linarith)]
      ring

lemma muFun_muInv (i : ℕ) (y : ℚ) : muFun i (muInv i y) = y := by
  rcases le_total y ((i : ℚ) - 1) with h | h
  · rw [muInv_low h, muFun_low h]
  · rcases le_total y (i : ℚ) with h' | h'
    · rw [muInv_mid h h', muFun_mid (by linarith) (by linarith)]
      ring
    · rw [muInv_high h', muFun_high (by linarith)]
      ring

lemma muFun_lt (i : ℕ) {a b : ℚ} (h : a < b) : muFun i a < muFun i b := by
  unfold muFun
  split_ifs <;> linarith

lemma muFun_le_iff (i : ℕ) (a b : ℚ) : muFun i a ≤ muFun i b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hab
    exact absurd (muFun_lt i (not_le.mp hab)) (not_lt.mpr h)
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (muFun_lt i h).le
    · rw [h]

/-- The order automorphism that puts the intervals `[i-1, i]` and `[i, i+1]` into the two halves
of `[i-1, i]`. -/
def mu (i : ℕ) : ℚ ≃o ℚ where
  toFun := muFun i
  invFun := muInv i
  left_inv := muInv_muFun i
  right_inv := muFun_muInv i
  map_rel_iff' {a b} := muFun_le_iff i a b

lemma mu_low {i : ℕ} {x : ℚ} (h : x ≤ (i : ℚ) - 1) : mu i x = x := muFun_low h

lemma mu_mid {i : ℕ} {x : ℚ} (h : (i : ℚ) - 1 ≤ x) (h' : x ≤ (i : ℚ) + 1) :
    mu i x = (x + i - 1) / 2 := muFun_mid h h'

lemma mu_high {i : ℕ} {x : ℚ} (h : (i : ℚ) + 1 ≤ x) : mu i x = x - 1 := muFun_high h

lemma mu_nat_lt {i k : ℕ} (h : k < i) : mu i (k : ℚ) = k := by
  have h' : (k : ℚ) + 1 ≤ i := by exact_mod_cast h
  exact mu_low (by linarith)

lemma mu_nat_self (i : ℕ) : mu i (i : ℚ) = (i : ℚ) - 1 / 2 := by
  rw [mu_mid (by linarith) (by linarith)]
  ring

lemma mu_nat_succ {i k : ℕ} (h : i ≤ k) : mu i ((k + 1 : ℕ) : ℚ) = k := by
  have h' : (i : ℚ) ≤ k := by exact_mod_cast h
  rw [mu_high (by rw [Nat.cast_succ]; linarith), Nat.cast_succ]
  ring

lemma mu_half_lt {i k : ℕ} (h : k < i) : mu i ((k : ℚ) - 1 / 2) = (k : ℚ) - 1 / 2 := by
  have h' : (k : ℚ) + 1 ≤ i := by exact_mod_cast h
  exact mu_low (by linarith)

lemma mu_half_succ {i k : ℕ} (h : i < k) :
    mu i (((k + 1 : ℕ) : ℚ) - 1 / 2) = (k : ℚ) - 1 / 2 := by
  have h' : (i : ℚ) + 1 ≤ k := by exact_mod_cast h
  rw [mu_high (by rw [Nat.cast_succ]; linarith), Nat.cast_succ]
  ring

lemma nat_ne_half (k j : ℕ) : (k : ℚ) ≠ (j : ℚ) - 1 / 2 := by
  intro h
  have h1 : (2 * k + 1 : ℚ) = 2 * j := by linarith
  have h2 : 2 * k + 1 = 2 * j := by exact_mod_cast h1
  omega

/-- (F0) Splitting the leaves `i < j` in either order gives the same. -/
theorem mu_comm {i j : ℕ} (h : i < j) : mu i * mu (j + 1) = mu j * mu i := by
  have hij : (i : ℚ) + 1 ≤ j := by exact_mod_cast h
  have hj : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := Nat.cast_succ j
  refine DFunLike.ext _ _ fun x => ?_
  rw [RelIso.mul_apply, RelIso.mul_apply]
  rcases le_total x ((i : ℚ) - 1) with h1 | h1
  · rw [mu_low (i := j + 1) (x := x) (by rw [hj]; linarith), mu_low (i := i) (x := x) h1,
      mu_low (i := j) (x := x) (by linarith)]
  rcases le_total x ((i : ℚ) + 1) with h2 | h2
  · rw [mu_low (i := j + 1) (x := x) (by rw [hj]; linarith), mu_mid (i := i) (x := x) h1 h2,
      mu_low (i := j) (x := (x + i - 1) / 2) (by linarith)]
  rcases le_total x (j : ℚ) with h3 | h3
  · rw [mu_low (i := j + 1) (x := x) (by rw [hj]; linarith), mu_high (i := i) (x := x) h2,
      mu_low (i := j) (x := x - 1) (by linarith)]
  rcases le_total x ((j : ℚ) + 2) with h4 | h4
  · rw [mu_mid (i := j + 1) (x := x) (by rw [hj]; linarith) (by rw [hj]; linarith),
      mu_high (i := i) (x := (x + ((j + 1 : ℕ) : ℚ) - 1) / 2) (by rw [hj]; linarith),
      mu_high (i := i) (x := x) h2,
      mu_mid (i := j) (x := x - 1) (by linarith) (by linarith), hj]
    ring
  · rw [mu_high (i := j + 1) (x := x) (by rw [hj]; linarith),
      mu_high (i := i) (x := x - 1) (by linarith), mu_high (i := i) (x := x) h2,
      mu_high (i := j) (x := x - 1) (by linarith)]

/-! ### Forests -/

/-- `Forest m n e`: the map `e` is a forest with `m` roots and `n` leaves, that is, it arises from
the identity by splitting leaves. -/
inductive Forest (m : ℕ) : ℕ → (ℚ ≃o ℚ) → Prop
  | refl : Forest m m 1
  | split {n : ℕ} {e : ℚ ≃o ℚ} {i : ℕ} (h : Forest m n e) (h1 : 1 ≤ i) (h2 : i ≤ n) :
      Forest m (n + 1) (e * mu i)

lemma Forest.le {m n : ℕ} {e : ℚ ≃o ℚ} (h : Forest m n e) : m ≤ n := by
  induction h with
  | refl => exact le_rfl
  | split _ _ _ ih => exact ih.trans (Nat.le_succ _)

lemma Forest.eq_one {m n : ℕ} {e : ℚ ≃o ℚ} (h : Forest m n e) (hn : n ≤ m) : e = 1 := by
  cases h with
  | refl => rfl
  | split h _ _ => exact absurd h.le (by omega)

lemma Forest.trans {m n k : ℕ} {e f : ℚ ≃o ℚ} (h : Forest m n e) (h' : Forest n k f) :
    Forest m k (e * f) := by
  induction h' with
  | refl => rw [mul_one]; exact h
  | split _ h1 h2 ih => rw [← mul_assoc]; exact ih.split h1 h2

lemma Forest.single {m i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) : Forest m (m + 1) (mu i) := by
  have h := (Forest.refl (m := m)).split h1 h2
  rwa [one_mul] at h

/-- A root `i` of a forest is either split at the very beginning, or it is still a leaf, with some
number `j`, and splitting this leaf is the same as splitting the root first. -/
theorem Forest.head_or {m n : ℕ} {e : ℚ ≃o ℚ} (h : Forest m n e) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ m) :
    (∃ e', Forest (m + 1) n e' ∧ e = mu i * e') ∨
      ∃ (j : ℕ) (e' : ℚ ≃o ℚ), 1 ≤ j ∧ j ≤ n ∧ e ((j : ℚ) - 1 / 2) = (i : ℚ) - 1 / 2 ∧
        Forest (m + 1) (n + 1) e' ∧ e * mu j = mu i * e' := by
  induction h with
  | refl => exact Or.inr ⟨i, 1, h1, h2, rfl, .refl, by rw [one_mul, mul_one]⟩
  | @split n e k _ hk1 hk2 ih =>
    rcases ih with ⟨e', he', rfl⟩ | ⟨j, e', hj1, hj2, hj, he', heq⟩
    · exact Or.inl ⟨e' * mu k, he'.split hk1 hk2, mul_assoc _ _ _⟩
    · rcases lt_trichotomy k j with hkj | hkj | hkj
      · refine Or.inr ⟨j + 1, e' * mu k, by omega, by omega, ?_, he'.split hk1 (by omega), ?_⟩
        · rw [RelIso.mul_apply, mu_half_succ hkj, hj]
        · calc e * mu k * mu (j + 1) = e * (mu k * mu (j + 1)) := mul_assoc _ _ _
            _ = e * (mu j * mu k) := by rw [mu_comm hkj]
            _ = e * mu j * mu k := (mul_assoc _ _ _).symm
            _ = mu i * e' * mu k := by rw [heq]
            _ = mu i * (e' * mu k) := mul_assoc _ _ _
      · subst hkj
        exact Or.inl ⟨e', he', heq⟩
      · refine Or.inr ⟨j, e' * mu (k + 1), hj1, by omega, ?_,
          he'.split (by omega) (by omega), ?_⟩
        · rw [RelIso.mul_apply, mu_half_lt hkj, hj]
        · calc e * mu k * mu j = e * (mu k * mu j) := mul_assoc _ _ _
            _ = e * (mu j * mu (k + 1)) := by rw [mu_comm hkj]
            _ = e * mu j * mu (k + 1) := (mul_assoc _ _ _).symm
            _ = mu i * e' * mu (k + 1) := by rw [heq]
            _ = mu i * (e' * mu (k + 1)) := mul_assoc _ _ _

/-- A forest that is not trivial begins with the splitting of a root. -/
theorem Forest.head {m n : ℕ} {e : ℚ ≃o ℚ} (h : Forest m n e) (hmn : m < n) :
    ∃ (i : ℕ) (e' : ℚ ≃o ℚ), 1 ≤ i ∧ i ≤ m ∧ Forest (m + 1) n e' ∧ e = mu i * e' := by
  induction h with
  | refl => exact absurd hmn (lt_irrefl _)
  | @split n e k h hk1 hk2 ih =>
    rcases h.le.lt_or_eq with hlt | heq
    · obtain ⟨i, e', h1, h2, he', rfl⟩ := ih hlt
      exact ⟨i, e' * mu k, h1, h2, he'.split hk1 hk2, mul_assoc _ _ _⟩
    · subst heq
      exact ⟨k, 1, hk1, hk2, .refl, by rw [h.eq_one le_rfl, one_mul, mul_one]⟩

lemma Forest.strip {m n : ℕ} {e : ℚ ≃o ℚ} (h : Forest m n e) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    ∃ (M : ℕ) (a a' : ℚ ≃o ℚ), Forest n M a ∧ Forest (m + 1) M a' ∧ e * a = mu i * a' := by
  rcases h.head_or h1 h2 with ⟨e', he', heq⟩ | ⟨j, e', hj1, hj2, _, he', heq⟩
  · exact ⟨n, 1, e', .refl, he', by rw [mul_one, heq]⟩
  · exact ⟨n + 1, mu j, e', .single hj1 hj2, he', heq⟩

/-- (F1) Two forests with the same roots have a common refinement. -/
theorem Forest.ore {m N N' : ℕ} {e e' : ℚ ≃o ℚ} (he : Forest m N e) (he' : Forest m N' e') :
    ∃ (M : ℕ) (a a' : ℚ ≃o ℚ), Forest N M a ∧ Forest N' M a' ∧ e * a = e' * a' := by
  induction he' with
  | refl => exact ⟨N, 1, e, .refl, he, by rw [mul_one, one_mul]⟩
  | @split n e1 k _ hk1 hk2 ih =>
    obtain ⟨M, a, a1, ha, ha1, h1⟩ := ih
    obtain ⟨K, b, b', hb, hb', h2⟩ := ha1.strip hk1 hk2
    refine ⟨K, a * b, b', ha.trans hb, hb', ?_⟩
    calc e * (a * b) = e * a * b := (mul_assoc _ _ _).symm
      _ = e1 * a1 * b := by rw [h1]
      _ = e1 * (a1 * b) := mul_assoc _ _ _
      _ = e1 * (mu k * b') := by rw [h2]
      _ = e1 * mu k * b' := (mul_assoc _ _ _).symm

/-! ### Marked partitions and Thompson's group F -/

/-- `h` is a marked partition of `[0, 1]` into `n` intervals, the images of `[k-1, k]` for
`1 ≤ k ≤ n`: after finitely many splits it becomes a tree. -/
def Marked (n : ℕ) (h : ℚ ≃o ℚ) : Prop :=
  ∃ (N : ℕ) (e : ℚ ≃o ℚ), Forest n N e ∧ Forest 1 N (h * e)

lemma marked_of_tree {n : ℕ} {e : ℚ ≃o ℚ} (h : Forest 1 n e) : Marked n e :=
  ⟨n, 1, .refl, by rwa [mul_one]⟩

lemma marked_one : Marked 1 1 := marked_of_tree .refl

lemma Marked.mul {n : ℕ} {b h : ℚ ≃o ℚ} (hb : Marked 1 b) (hh : Marked n h) :
    Marked n (b * h) := by
  obtain ⟨N, e, he, hbe⟩ := hb
  obtain ⟨N', e', he', hhe⟩ := hh
  obtain ⟨M, a, a', ha, ha', heq⟩ := he.ore hhe
  refine ⟨M, e' * a', he'.trans ha', ?_⟩
  have h1 : b * h * (e' * a') = b * e * a := by
    calc b * h * (e' * a') = b * (h * e' * a') := by simp only [mul_assoc]
      _ = b * (e * a) := by rw [heq]
      _ = b * e * a := (mul_assoc _ _ _).symm
  rw [h1]
  exact hbe.trans ha

/-- (F2) Two marked partitions into the same number of intervals differ by an element of F. -/
lemma Marked.div {n : ℕ} {h h' : ℚ ≃o ℚ} (hh : Marked n h) (hh' : Marked n h') :
    Marked 1 (h' * h⁻¹) := by
  obtain ⟨N, e, he, hhe⟩ := hh
  obtain ⟨N', e', he', hhe'⟩ := hh'
  obtain ⟨M, a, a', ha, ha', heq⟩ := he.ore he'
  refine ⟨M, h * e * a, hhe.trans ha, ?_⟩
  have h1 : h' * h⁻¹ * (h * e * a) = h' * e' * a' := by
    calc h' * h⁻¹ * (h * e * a) = h' * (h⁻¹ * h) * (e * a) := by simp only [mul_assoc]
      _ = h' * (e' * a') := by rw [inv_mul_cancel, mul_one, heq]
      _ = h' * e' * a' := (mul_assoc _ _ _).symm
  rw [h1]
  exact hhe'.trans ha'

/-- Splitting the interval with number `i`. -/
lemma Marked.split {n : ℕ} {h : ℚ ≃o ℚ} (hh : Marked n h) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    Marked (n + 1) (h * mu i) := by
  obtain ⟨N, e, he, hhe⟩ := hh
  obtain ⟨M, a, a', ha, ha', heq⟩ := he.strip h1 h2
  refine ⟨M, a', ha', ?_⟩
  rw [mul_assoc, ← heq, ← mul_assoc]
  exact hhe.trans ha

/-- (F4) Joining the intervals with the numbers `i` and `i + 1`. -/
lemma Marked.merge {n : ℕ} {h : ℚ ≃o ℚ} (hh : Marked (n + 1) h) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ n) : Marked n (h * (mu i)⁻¹) := by
  obtain ⟨N, e, he, hhe⟩ := hh
  refine ⟨N, mu i * e, (Forest.single h1 h2).trans he, ?_⟩
  have h3 : h * (mu i)⁻¹ * (mu i * e) = h * e := by
    rw [mul_assoc, inv_mul_cancel_left]
  rwa [h3]

lemma Marked.refine {n N : ℕ} {h e : ℚ ≃o ℚ} (hh : Marked n h) (he : Forest n N e) :
    Marked N (h * e) := by
  induction he with
  | refl => rwa [mul_one]
  | split _ h1 h2 ih => rw [← mul_assoc]; exact ih.split h1 h2

/-- (F7) Two marked partitions have a common refinement. -/
theorem Marked.common {n n' : ℕ} {h h' : ℚ ≃o ℚ} (hh : Marked n h) (hh' : Marked n' h') :
    ∃ (M : ℕ) (e e' : ℚ ≃o ℚ), Forest n M e ∧ Forest n' M e' ∧ h * e = h' * e' := by
  obtain ⟨N, e, he, hhe⟩ := hh
  obtain ⟨N', e', he', hhe'⟩ := hh'
  obtain ⟨M, a, a', ha, ha', heq⟩ := hhe.ore hhe'
  exact ⟨M, e * a, e' * a', he.trans ha, he'.trans ha', by
    rw [← mul_assoc, heq, mul_assoc]⟩

/-- Thompson's group F. -/
def thompson : Subgroup (ℚ ≃o ℚ) where
  carrier := {b | Marked 1 b}
  mul_mem' {a b} ha hb := Marked.mul (n := 1) (b := a) (h := b) ha hb
  one_mem' := marked_one
  inv_mem' {b} hb := by
    have h : Marked 1 (1 * b⁻¹) := Marked.div (n := 1) (h := b) hb marked_one
    rwa [one_mul] at h

lemma mem_thompson {b : ℚ ≃o ℚ} : b ∈ thompson ↔ Marked 1 b := Iff.rfl

lemma Forest.top {m n : ℕ} {e : ℚ ≃o ℚ} (h : Forest m n e) :
    ∀ x : ℚ, (n : ℚ) ≤ x → e x = x - n + m := by
  induction h with
  | refl => intro x _; rw [RelIso.one_apply]; ring
  | @split n e k _ _ hk2 ih =>
    intro x hx
    have hk : (k : ℚ) ≤ n := by exact_mod_cast hk2
    have hn : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := Nat.cast_succ n
    rw [hn] at hx ⊢
    rw [RelIso.mul_apply, mu_high (by linarith), ih _ (by linarith)]
    ring

lemma Marked.top {n : ℕ} {h : ℚ ≃o ℚ} (hh : Marked n h) (y : ℚ) (hy : (n : ℚ) ≤ y) :
    h y = y - n + 1 := by
  obtain ⟨N, e, he, hhe⟩ := hh
  have h1 := he.top (y - n + N) (by linarith)
  have h2 := hhe.top (y - n + N) (by linarith)
  rw [RelIso.mul_apply, h1] at h2
  have h3 : y - n + N - N + n = y := by ring
  rw [h3] at h2
  rw [h2, Nat.cast_one]
  ring

/-- The number of intervals is determined by the map. -/
lemma Marked.unique {n n' : ℕ} {h : ℚ ≃o ℚ} (hh : Marked n h) (hh' : Marked n' h) : n = n' := by
  have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have h0' : (0 : ℚ) ≤ n' := Nat.cast_nonneg n'
  have h1 := hh.top ((n : ℚ) + n') (by linarith)
  have h2 := hh'.top ((n : ℚ) + n') (by linarith)
  have h3 : (n : ℚ) = n' := by linarith
  exact_mod_cast h3

/-! ### Break points and midpoints -/

/-- The break points between the `n` intervals of `h`. -/
def breaks (n : ℕ) (h : ℚ ≃o ℚ) : Finset ℚ := (Finset.Ico 1 n).image fun k : ℕ => h (k : ℚ)

/-- The midpoints of the `n` intervals of `h`. -/
def mids (n : ℕ) (h : ℚ ≃o ℚ) : Finset ℚ :=
  (Finset.Icc 1 n).image fun k : ℕ => h ((k : ℚ) - 1 / 2)

lemma mem_breaks {n : ℕ} {h : ℚ ≃o ℚ} {x : ℚ} :
    x ∈ breaks n h ↔ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ h (k : ℚ) = x := by
  simp only [breaks, Finset.mem_image, Finset.mem_Ico, and_assoc]

lemma mem_mids {n : ℕ} {h : ℚ ≃o ℚ} {x : ℚ} :
    x ∈ mids n h ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ h ((k : ℚ) - 1 / 2) = x := by
  simp only [mids, Finset.mem_image, Finset.mem_Icc, and_assoc]

/-- (F3) A split adds the midpoint to the break points. -/
lemma breaks_split {n i : ℕ} (h : ℚ ≃o ℚ) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    breaks (n + 1) (h * mu i) = insert (h ((i : ℚ) - 1 / 2)) (breaks n h) := by
  ext x
  rw [Finset.mem_insert, mem_breaks, mem_breaks]
  constructor
  · rintro ⟨k, hk1, hk2, rfl⟩
    rcases lt_trichotomy k i with hk | hk | hk
    · exact Or.inr ⟨k, hk1, by omega, by rw [RelIso.mul_apply, mu_nat_lt hk]⟩
    · subst hk
      exact Or.inl (by rw [RelIso.mul_apply, mu_nat_self])
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      exact Or.inr ⟨l, by omega, by omega, by rw [RelIso.mul_apply, mu_nat_succ (by omega)]⟩
  · rintro (rfl | ⟨k, hk1, hk2, rfl⟩)
    · exact ⟨i, h1, by omega, by rw [RelIso.mul_apply, mu_nat_self]⟩
    · rcases lt_or_ge k i with hk | hk
      · exact ⟨k, hk1, by omega, by rw [RelIso.mul_apply, mu_nat_lt hk]⟩
      · exact ⟨k + 1, by omega, by omega, by rw [RelIso.mul_apply, mu_nat_succ hk]⟩

/-- (F3) The other midpoints stay midpoints. -/
lemma mids_split {n i : ℕ} {h : ℚ ≃o ℚ} {x : ℚ} (hx : x ∈ mids n h)
    (hxi : x ≠ h ((i : ℚ) - 1 / 2)) : x ∈ mids (n + 1) (h * mu i) := by
  obtain ⟨k, hk1, hk2, rfl⟩ := mem_mids.mp hx
  rw [mem_mids]
  rcases lt_trichotomy k i with hk | hk | hk
  · exact ⟨k, hk1, by omega, by rw [RelIso.mul_apply, mu_half_lt hk]⟩
  · subst hk
    exact absurd rfl hxi
  · exact ⟨k + 1, by omega, by omega, by rw [RelIso.mul_apply, mu_half_succ hk]⟩

lemma breaks_mul (n : ℕ) (b h : ℚ ≃o ℚ) : breaks n (b * h) = (breaks n h).image b := by
  rw [breaks, breaks, Finset.image_image]
  rfl

lemma mids_mul (n : ℕ) (b h : ℚ ≃o ℚ) : mids n (b * h) = (mids n h).image b := by
  rw [mids, mids, Finset.image_image]
  rfl

lemma Forest.breaks_subset {n N : ℕ} {e : ℚ ≃o ℚ} (he : Forest n N e) (h : ℚ ≃o ℚ) :
    breaks n h ⊆ breaks N (h * e) := by
  induction he with
  | refl => exact fun x hx => by rwa [mul_one]
  | split _ h1 h2 ih =>
    rw [← mul_assoc, breaks_split _ h1 h2]
    exact ih.trans (Finset.subset_insert _ _)

/-- (F6), first part: a midpoint of `h` that is a break point of a refinement is split there. -/
theorem Forest.split_of_mem {n N : ℕ} {e : ℚ ≃o ℚ} (he : Forest n N e) {h : ℚ ≃o ℚ} {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ n) (hm : h ((i : ℚ) - 1 / 2) ∈ breaks N (h * e)) :
    ∃ e', Forest (n + 1) N e' ∧ e = mu i * e' := by
  rcases he.head_or h1 h2 with h3 | ⟨j, _, _, _, hj, _, _⟩
  · exact h3
  · obtain ⟨k, _, _, hk⟩ := mem_breaks.mp hm
    rw [RelIso.mul_apply] at hk
    have h4 : e (k : ℚ) = (i : ℚ) - 1 / 2 := h.injective hk
    exact absurd (e.injective (h4.trans hj.symm)) (nat_ne_half k j)

/-- (F6), second part: a refinement that splits no interval is trivial. -/
theorem Forest.trivial_of_disjoint {n N : ℕ} {e : ℚ ≃o ℚ} (he : Forest n N e) {h : ℚ ≃o ℚ}
    (hd : ∀ x ∈ mids n h, x ∉ breaks N (h * e)) : n = N ∧ e = 1 := by
  rcases he.le.lt_or_eq with hlt | heq
  · obtain ⟨i, e', h1, h2, he', rfl⟩ := he.head hlt
    refine absurd ?_ (hd (h ((i : ℚ) - 1 / 2)) (mem_mids.mpr ⟨i, h1, h2, rfl⟩))
    rw [← mul_assoc]
    refine he'.breaks_subset (h * mu i) ?_
    rw [breaks_split h h1 h2]
    exact Finset.mem_insert_self _ _
  · exact ⟨heq, he.eq_one heq.ge⟩

/-- A forest is determined by its values at the ends of its leaves. -/
theorem Forest.ext_breaks (d : ℕ) : ∀ {m n : ℕ} {e t : ℚ ≃o ℚ}, n = m + d → Forest m n e →
    Forest m n t → (∀ k : ℕ, 1 ≤ k → k < n → e (k : ℚ) = t (k : ℚ)) → e = t := by
  induction d with
  | zero =>
    intro m n e t hn he ht _
    rw [he.eq_one (by omega), ht.eq_one (by omega)]
  | succ d ih =>
    intro m n e t hn he ht hk
    obtain ⟨i, e', h1, h2, he', rfl⟩ := he.head (by omega)
    have h3 : (i : ℚ) ∈ breaks (m + 1) 1 := mem_breaks.mpr ⟨i, h1, by omega, rfl⟩
    have h4 := he'.breaks_subset 1 h3
    rw [one_mul] at h4
    obtain ⟨k, hk1, hk2, hki⟩ := mem_breaks.mp h4
    have htk : t (k : ℚ) = (i : ℚ) - 1 / 2 := by
      rw [← hk k hk1 hk2, RelIso.mul_apply, hki, mu_nat_self]
    rcases ht.head_or h1 h2 with ⟨t', ht', rfl⟩ | ⟨j, _, _, _, hj, _, _⟩
    · have h5 : e' = t' := ih (by omega) he' ht' fun l hl1 hl2 => by
        have h6 := hk l hl1 hl2
        rw [RelIso.mul_apply, RelIso.mul_apply] at h6
        exact (mu i).injective h6
      rw [h5]
    · exact absurd (t.injective (htk.trans hj.symm)) (nat_ne_half k j)

/-! ### The set of all break points -/

/-- The set of all break points of marked partitions (the dyadic fractions between 0 and 1). -/
def omegaSet : Set ℚ := {x | ∃ (n : ℕ) (h : ℚ ≃o ℚ), Marked n h ∧ x ∈ breaks n h}

theorem omega_inv {b : ℚ ≃o ℚ} (hb : b ∈ thompson) {x : ℚ} (hx : x ∈ omegaSet) :
    b x ∈ omegaSet := by
  obtain ⟨n, h, hh, hx⟩ := hx
  refine ⟨n, b * h, Marked.mul (mem_thompson.mp hb) hh, ?_⟩
  rw [breaks_mul]
  exact Finset.mem_image_of_mem _ hx

/-- Finitely many points of `omegaSet` are break points of one marked partition. -/
theorem exists_breaks (E : Finset ℚ) (hE : ∀ x ∈ E, x ∈ omegaSet) :
    ∃ (n : ℕ) (h : ℚ ≃o ℚ), Marked n h ∧ E ⊆ breaks n h := by
  induction E using Finset.induction_on_max with
  | empty => exact ⟨1, 1, marked_one, Finset.empty_subset _⟩
  | insert a s _ ih =>
    obtain ⟨n, h, hh, hs⟩ := ih fun x hx => hE x (Finset.mem_insert_of_mem hx)
    obtain ⟨n', h', hh', ha⟩ := hE a (Finset.mem_insert_self _ _)
    obtain ⟨M, e, e', he, he', heq⟩ := hh.common hh'
    refine ⟨M, h * e, hh.refine he, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [heq]
      exact he'.breaks_subset h' ha
    · exact he.breaks_subset h (hs hx)

/-- (F8) Directly below a point of `omegaSet` there are points of `omegaSet`. -/
theorem omega_left {c : ℚ} (hc : c ∈ omegaSet) (E : Finset ℚ) (hE : ∀ x ∈ E, x ∈ omegaSet) :
    ∃ y ∈ omegaSet, y < c ∧ ∀ x ∈ E, x < c → x < y := by
  obtain ⟨n, h, hh, hsub⟩ := exists_breaks (insert c E) fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc
    · exact hE x hx
  have hE' : ∀ x ∈ E, x ∈ breaks n h := fun x hx => hsub (Finset.mem_insert_of_mem hx)
  obtain ⟨i, hi1, hi2, rfl⟩ := mem_breaks.mp (hsub (Finset.mem_insert_self c E))
  refine ⟨h ((i : ℚ) - 1 / 2), ⟨n + 1, h * mu i, hh.split hi1 hi2.le, ?_⟩,
    h.strictMono (by linarith), fun x hx hxc => ?_⟩
  · rw [breaks_split h hi1 hi2.le]
    exact Finset.mem_insert_self _ _
  · obtain ⟨j, _, _, rfl⟩ := mem_breaks.mp (hE' x hx)
    have h1 : (j : ℚ) < i := h.lt_iff_lt.mp hxc
    have h2 : j < i := by exact_mod_cast h1
    have h3 : (j : ℚ) + 1 ≤ i := by exact_mod_cast h2
    exact h.strictMono (by linarith)

theorem omega_infinite : omegaSet.Infinite := by
  intro hfin
  have h1 : (1 : ℚ ≃o ℚ) (((1 : ℕ) : ℚ) - 1 / 2) ∈ omegaSet := by
    refine ⟨1 + 1, 1 * mu 1, marked_one.split le_rfl le_rfl, ?_⟩
    rw [breaks_split 1 le_rfl le_rfl]
    exact Finset.mem_insert_self _ _
  obtain ⟨y, hy, hlt, hall⟩ :=
    omega_left h1 hfin.toFinset fun x hx => hfin.mem_toFinset.mp hx
  exact lt_irrefl y (hall y (hfin.mem_toFinset.mpr hy) hlt)

/-- (F10) An element of F that fixes all points of `omegaSet` is trivial. -/
theorem thompson_eq_one {b : ℚ ≃o ℚ} (hb : b ∈ thompson) (hfix : ∀ x ∈ omegaSet, b x = x) :
    b = 1 := by
  obtain ⟨N, e, he, hbe⟩ := mem_thompson.mp hb
  have h1 : b * e = e := by
    refine Forest.ext_breaks (N - 1) (by have := he.le; omega) hbe he fun k hk1 hk2 => ?_
    rw [RelIso.mul_apply]
    exact hfix _ ⟨N, e, marked_of_tree he, mem_breaks.mpr ⟨k, hk1, hk2, rfl⟩⟩
  exact mul_right_cancel (h1.trans (one_mul e).symm)

/-! ### Transitivity -/

/-- Splitting the interval `i` again and again, `d` times: the break points below it keep their
numbers, the others are shifted by `d`. -/
lemma Marked.spread {n : ℕ} {h : ℚ ≃o ℚ} (hh : Marked n h) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n)
    (d : ℕ) : ∃ h' : ℚ ≃o ℚ, Marked (n + d) h' ∧ (∀ l : ℕ, l < i → h' (l : ℚ) = h (l : ℚ)) ∧
      ∀ l : ℕ, i ≤ l → h' ((l + d : ℕ) : ℚ) = h (l : ℚ) := by
  induction d with
  | zero => exact ⟨h, hh, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨h', hh', ha, hb⟩ := ih
    refine ⟨h' * mu i, hh'.split h1 (by omega), fun l hl => ?_, fun l hl => ?_⟩
    · rw [RelIso.mul_apply, mu_nat_lt hl, ha l hl]
    · rw [RelIso.mul_apply, ← Nat.add_assoc, mu_nat_succ (by omega), hb l hl]

lemma Marked.move {n : ℕ} {h : ℚ ≃o ℚ} (hh : Marked n h) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j < n) : ∃ b ∈ thompson, (∀ l : ℕ, l < i → b (h (l : ℚ)) = h (l : ℚ)) ∧
      b (h (i : ℚ)) = h (j : ℚ) := by
  obtain ⟨h1, hh1, a1, b1⟩ := hh.spread hi (by omega) (j - i)
  obtain ⟨h2, hh2, a2, _⟩ := hh.spread (i := n) (by omega) le_rfl (j - i)
  have e1 : h1 (j : ℚ) = h (i : ℚ) := by
    have h3 := b1 i le_rfl
    rwa [Nat.add_sub_cancel' hij] at h3
  refine ⟨h2 * h1⁻¹, mem_thompson.mpr (hh1.div hh2), fun l hl => ?_, ?_⟩
  · rw [RelIso.mul_apply, ← a1 l hl, RelIso.inv_apply_self, a1 l hl, a2 l (by omega)]
  · rw [RelIso.mul_apply, ← e1, RelIso.inv_apply_self, a2 j hj]

/-- Two points above a finite set can be moved to each other without moving the set. -/
lemma omega_move (T : Finset ℚ) (hT : ∀ x ∈ T, x ∈ omegaSet) {y z : ℚ} (hy : y ∈ omegaSet)
    (hz : z ∈ omegaSet) (hTy : ∀ x ∈ T, x < y) (hTz : ∀ x ∈ T, x < z) :
    ∃ b ∈ thompson, (∀ x ∈ T, b x = x) ∧ b y = z := by
  obtain ⟨n, h, hh, hsub⟩ := exists_breaks (insert y (insert z T)) fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hy
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hz
      · exact hT x hx
  have hy' : y ∈ breaks n h := hsub (Finset.mem_insert_self _ _)
  have hz' : z ∈ breaks n h := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hT' : ∀ x ∈ T, x ∈ breaks n h := fun x hx =>
    hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  obtain ⟨i, hi1, hi2, rfl⟩ := mem_breaks.mp hy'
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_breaks.mp hz'
  have hidx : ∀ x ∈ T, ∃ l : ℕ, l < i ∧ l < j ∧ h (l : ℚ) = x := by
    intro x hx
    obtain ⟨l, _, _, rfl⟩ := mem_breaks.mp (hT' x hx)
    have h1 : (l : ℚ) < i := h.lt_iff_lt.mp (hTy _ hx)
    have h2 : (l : ℚ) < j := h.lt_iff_lt.mp (hTz _ hx)
    exact ⟨l, by exact_mod_cast h1, by exact_mod_cast h2, rfl⟩
  rcases le_total i j with hij | hij
  · obtain ⟨b, hb, hb1, hb2⟩ := hh.move hi1 hij hj2
    refine ⟨b, hb, fun x hx => ?_, hb2⟩
    obtain ⟨l, hl, _, rfl⟩ := hidx x hx
    exact hb1 l hl
  · obtain ⟨b, hb, hb1, hb2⟩ := hh.move hj1 hij hi2
    refine ⟨b⁻¹, thompson.inv_mem hb, fun x hx => ?_, ?_⟩
    · obtain ⟨l, _, hl, rfl⟩ := hidx x hx
      calc b⁻¹ (h (l : ℚ)) = b⁻¹ (b (h (l : ℚ))) := by rw [hb1 l hl]
        _ = h (l : ℚ) := RelIso.inv_apply_self _ _
    · rw [← hb2]
      exact RelIso.inv_apply_self _ _

/-- (F9) Finite subsets of `omegaSet` with the same number of members can be moved to each
other. -/
theorem omega_trans (S : Finset ℚ) : ∀ S' : Finset ℚ, (∀ x ∈ S, x ∈ omegaSet) →
    (∀ x ∈ S', x ∈ omegaSet) → S.card = S'.card →
      ∃ b ∈ thompson, S.map b.toEquiv.toEmbedding = S' := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro S' _ _ hc
    have h1 : S' = ∅ := Finset.card_eq_zero.mp (by rw [← hc, Finset.card_empty])
    exact ⟨1, thompson.one_mem, by rw [h1, Finset.map_empty]⟩
  | insert a s has ih =>
    intro S' hS hS' hc
    have hane : a ∉ s := fun h => lt_irrefl _ (has a h)
    rw [Finset.card_insert_of_notMem hane] at hc
    have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hcm, hcmax⟩ : ∃ c ∈ S', ∀ x ∈ S'.erase c, x < c :=
      ⟨S'.max' hne, S'.max'_mem hne, fun _ hx => S'.lt_max'_of_mem_erase_max' hne hx⟩
    obtain ⟨b1, hb1, hm1⟩ := ih (S'.erase c) (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      (fun x hx => hS' x (Finset.mem_of_mem_erase hx))
      (by rw [Finset.card_erase_of_mem hcm]; omega)
    have hlow : ∀ x ∈ S'.erase c, x < b1 a := by
      intro x hx
      rw [← hm1] at hx
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx
      exact b1.strictMono (has x0 hx0)
    obtain ⟨b2, hb2, hfix, hmv⟩ := omega_move (S'.erase c)
      (fun x hx => hS' x (Finset.mem_of_mem_erase hx))
      (omega_inv hb1 (hS a (Finset.mem_insert_self _ _))) (hS' c hcm) hlow hcmax
    refine ⟨b2 * b1, thompson.mul_mem hb2 hb1, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro x hx
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx
      change b2 (b1 x0) ∈ S'
      rcases Finset.mem_insert.mp hx0 with h1 | h1
      · rw [h1, hmv]
        exact hcm
      · have h2 : b1 x0 ∈ S'.erase c := by
          rw [← hm1]
          exact Finset.mem_map_of_mem b1.toEquiv.toEmbedding h1
        rw [hfix _ h2]
        exact Finset.mem_of_mem_erase h2
    · rw [Finset.card_map, Finset.card_insert_of_notMem hane]
      exact hc.ge

/-! ### The mirror -/

/-- The mirror image of a map from `[0, n]` to `[0, m]`. -/
def mirror (m n : ℕ) (e : ℚ ≃o ℚ) : ℚ ≃o ℚ where
  toFun x := (m : ℚ) - e ((n : ℚ) - x)
  invFun y := (n : ℚ) - e.symm ((m : ℚ) - y)
  left_inv x := by
    change (n : ℚ) - e.symm ((m : ℚ) - ((m : ℚ) - e ((n : ℚ) - x))) = x
    rw [sub_sub_cancel, OrderIso.symm_apply_apply, sub_sub_cancel]
  right_inv y := by
    change (m : ℚ) - e ((n : ℚ) - ((n : ℚ) - e.symm ((m : ℚ) - y))) = y
    rw [sub_sub_cancel, OrderIso.apply_symm_apply, sub_sub_cancel]
  map_rel_iff' {a b} := by
    change (m : ℚ) - e ((n : ℚ) - a) ≤ (m : ℚ) - e ((n : ℚ) - b) ↔ a ≤ b
    rw [sub_le_sub_iff_left, e.le_iff_le, sub_le_sub_iff_left]

lemma mirror_apply (m n : ℕ) (e : ℚ ≃o ℚ) (x : ℚ) :
    mirror m n e x = (m : ℚ) - e ((n : ℚ) - x) := rfl

lemma mirror_mul (m n k : ℕ) (e f : ℚ ≃o ℚ) :
    mirror m n e * mirror n k f = mirror m k (e * f) := by
  refine DFunLike.ext _ _ fun x => ?_
  rw [RelIso.mul_apply, mirror_apply, mirror_apply, mirror_apply, RelIso.mul_apply,
    sub_sub_cancel]

lemma mirror_mu {n i : ℕ} (h2 : i ≤ n) : mirror n (n + 1) (mu i) = mu (n + 1 - i) := by
  have hn : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := Nat.cast_succ n
  have hc : ((n + 1 - i : ℕ) : ℚ) = (n : ℚ) + 1 - i := by
    rw [Nat.cast_sub (by omega), hn]
  refine DFunLike.ext _ _ fun x => ?_
  rw [mirror_apply, hn]
  rcases le_total x ((n : ℚ) - i) with hx | hx
  · rw [mu_high (i := i) (x := (n : ℚ) + 1 - x) (by linarith),
      mu_low (i := n + 1 - i) (x := x) (by rw [hc]; linarith)]
    ring
  rcases le_total x ((n : ℚ) - i + 2) with hx' | hx'
  · rw [mu_mid (i := i) (x := (n : ℚ) + 1 - x) (by linarith) (by linarith),
      mu_mid (i := n + 1 - i) (x := x) (by rw [hc]; linarith) (by rw [hc]; linarith), hc]
    ring
  · rw [mu_low (i := i) (x := (n : ℚ) + 1 - x) (by linarith),
      mu_high (i := n + 1 - i) (x := x) (by rw [hc]; linarith)]
    ring

lemma forest_mirror {m n : ℕ} {e : ℚ ≃o ℚ} (h : Forest m n e) : Forest m n (mirror m n e) := by
  induction h with
  | refl =>
    have h1 : mirror m m 1 = 1 := by
      refine DFunLike.ext _ _ fun x => ?_
      rw [mirror_apply, RelIso.one_apply, RelIso.one_apply, sub_sub_cancel]
    rw [h1]
    exact .refl
  | @split n e i _ h1 h2 ih =>
    rw [← mirror_mul m n (n + 1), mirror_mu h2]
    exact ih.split (by omega) (by omega)

lemma marked_mirror {n : ℕ} {h : ℚ ≃o ℚ} (hh : Marked n h) : Marked n (mirror 1 n h) := by
  obtain ⟨N, e, he, hhe⟩ := hh
  refine ⟨N, mirror n N e, forest_mirror he, ?_⟩
  rw [mirror_mul]
  exact forest_mirror hhe

/-- (F11) The mirror `x ↦ 1 - x` preserves `omegaSet`. -/
theorem omega_mirror {x : ℚ} (hx : x ∈ omegaSet) : 1 - x ∈ omegaSet := by
  obtain ⟨n, h, hh, hx⟩ := hx
  obtain ⟨k, hk1, hk2, rfl⟩ := mem_breaks.mp hx
  refine ⟨n, mirror 1 n h, marked_mirror hh, mem_breaks.mpr ⟨n - k, by omega, by omega, ?_⟩⟩
  rw [mirror_apply, Nat.cast_sub hk2.le, sub_sub_cancel, Nat.cast_one]

/-- (F11) The mirror `x ↦ 1 - x` preserves Thompson's group F. -/
theorem thompson_mirror {b : ℚ ≃o ℚ} (hb : b ∈ thompson) :
    ∃ b' ∈ thompson, ∀ x, b' x = 1 - b (1 - x) :=
  ⟨mirror 1 1 b, mem_thompson.mpr (marked_mirror (mem_thompson.mp hb)), fun x => by rw [mirror_apply, Nat.cast_one]⟩

end BieriCentre
