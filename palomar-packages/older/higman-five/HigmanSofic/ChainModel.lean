/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.AlmostEvery
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Chain models

The generators are `b_0, b_1, b_2, …`. The chain group of length `l` has the
relators `b_i⁻¹ b_(i+1) b_i b_(i+1)^(-m)` for `i < l`; the generators `b_i` with
`i > l` are killed, so that all chain groups share one set of generators. A
chain model is a sequence of finite sets on which the generators act and the
relators fix almost every point, and which keeps the words apart that do not lie
in `⟨b_0⟩⟨b_l⟩`.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open FreeGroup (of)

namespace HigmanSofic

/-- The relator `b_i⁻¹ b_(i+1) b_i b_(i+1)^(-m)`. -/
def bsRel (m i : ℕ) : FreeGroup ℕ :=
  (of i)⁻¹ * of (i + 1) * of i * (of (i + 1) ^ m)⁻¹

/-- The relators of the chain group of length `l`. -/
def chainRel (m l : ℕ) : Set (FreeGroup ℕ) :=
  {r | (∃ i, i < l ∧ r = bsRel m i) ∨ ∃ i, l < i ∧ r = of i}

/-- The canonical map to the chain group. -/
abbrev chainMk (m l : ℕ) : FreeGroup ℕ →* PresentedGroup (chainRel m l) :=
  PresentedGroup.mk (chainRel m l)

/-- A sequence of finite sets with permutations `b_0, …, b_l` that model the
chain group of length `l`. The number `m ^ n` is the order of `b_0` and of `b_l`
on the `n`-th set. -/
structure ChainModel (m l : ℕ) where
  X : ℕ → Type
  fin : ∀ n, Finite (X n)
  ne : ∀ n, Nonempty (X n)
  φ : ∀ n, FreeGroup ℕ →* Equiv.Perm (X n)
  junk : ∀ n i, l < i → φ n (of i) = 1
  pow_first : ∀ n, φ n (of 0) ^ (m ^ n) = 1
  pow_last : ∀ n, φ n (of l) ^ (m ^ n) = 1
  clock_first : ∀ n, ∃ θ : X n → ZMod (m ^ n), ∀ x, θ (φ n (of 0) x) = θ x + 1
  clock_last : ∀ n, ∃ θ : X n → ZMod (m ^ n), ∀ x, θ (φ n (of l) x) = θ x + 1
  indep : ∀ n x (i j : ℤ), φ n (of 0 ^ i) x = φ n (of l ^ j) x → ((m ^ n : ℕ) : ℤ) ∣ i
  resp : Respects φ (chainRel m l)
  sep : ∀ w : FreeGroup ℕ, (∀ i j : ℤ, chainMk m l w ≠ chainMk m l (of 0 ^ i * of l ^ j)) →
    AE fun n x => ∀ i j : ℤ, φ n w x ≠ φ n (of 0 ^ i * of l ^ j) x

attribute [instance] ChainModel.fin ChainModel.ne

/-- The relator `bsRel m i` fixes almost every point as soon as `b_(i+1) b_i` and
`b_i b_(i+1)^m` agree almost everywhere. -/
theorem ae_bsRel {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    {φ : ∀ n, FreeGroup ℕ →* Equiv.Perm (X n)} {m i : ℕ}
    (h : AE fun n x =>
      φ n (of (i + 1)) (φ n (of i) x) = φ n (of i) ((φ n (of (i + 1)) ^ m) x)) :
    AE fun n x => φ n (bsRel m i) x = x := by
  refine (h.perm fun n => (φ n (of (i + 1)) ^ m)⁻¹).mono' fun n x hx => ?_
  rw [← Equiv.Perm.mul_apply (φ n (of (i + 1)) ^ m), mul_inv_cancel,
    Equiv.Perm.one_apply] at hx
  rw [bsRel, map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, Equiv.Perm.inv_eq_iff_eq]

section Clock

variable {X : Type} {K : ℕ}

theorem clock_pow {σ : Equiv.Perm X} {θ : X → ZMod K} (h : ∀ x, θ (σ x) = θ x + 1) (k : ℕ)
    (x : X) : θ ((σ ^ k) x) = θ x + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
    push_cast
    ring

theorem clock_zpow {σ : Equiv.Perm X} {θ : X → ZMod K} (h : ∀ x, θ (σ x) = θ x + 1) (k : ℤ)
    (x : X) : θ ((σ ^ k) x) = θ x + k := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, clock_pow h]
    push_cast
    rfl
  · have h1 := clock_pow h k ((σ ^ (-(k : ℤ))) x)
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h1
    rw [h1]
    push_cast
    ring

theorem invariant_zpow {T : Type} {σ : Equiv.Perm X} {θ : X → T} (h : ∀ x, θ (σ x) = θ x)
    (k : ℤ) (x : X) : θ ((σ ^ k) x) = θ x := by
  have nat : ∀ (k : ℕ) (x : X), θ ((σ ^ k) x) = θ x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, nat]
  · have h1 := nat k ((σ ^ (-(k : ℤ))) x)
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h1
    exact h1.symm

/-- A permutation with a clock modulo `K` has only cycles of length divisible by
`K`. -/
theorem dvd_of_clock {σ : Equiv.Perm X} {θ : X → ZMod K} (h : ∀ x, θ (σ x) = θ x + 1)
    {k : ℤ} {x : X} (hx : (σ ^ k) x = x) : (K : ℤ) ∣ k := by
  have h1 := clock_zpow h k x
  rw [hx] at h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k K).1 (by simpa using h1.symm)

/-- A permutation all of whose cycles have length divisible by `K` has a clock:
choose a starting point on each cycle and count the steps from there. -/
theorem exists_clock {σ : Equiv.Perm X}
    (h : ∀ (x : X) (k : ℤ), (σ ^ k) x = x → (K : ℤ) ∣ k) :
    ∃ θ : X → ZMod K, ∀ x, θ (σ x) = θ x + 1 := by
  classical
  let r : X → X := fun x => (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out
  have hr : ∀ x, ∃ k : ℤ, (σ ^ k) (r x) = x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x))
  choose c hc using hr
  refine ⟨fun x => (c x : ZMod K), fun x => ?_⟩
  have hrx : r (σ x) = r x := by
    have : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ x) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x :=
      Quotient.sound (⟨-1, by simp⟩ : Equiv.Perm.SameCycle σ (σ x) x)
    exact congrArg Quotient.out this
  have h1 : (σ ^ (c (σ x))) (r x) = (σ ^ (1 + c x)) (r x) := by
    rw [zpow_add, Equiv.Perm.mul_apply, hc x, zpow_one, ← hrx, hc]
  have h2 : (σ ^ (-(1 + c x) + c (σ x))) (r x) = r x := by
    rw [zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).2 (h _ _ h2)
  push_cast at h3
  linear_combination h3

theorem zpow_eq_one_of_dvd {G : Type} [Group G] {g : G} {k : ℤ} (hg : g ^ K = 1)
    (hk : (K : ℤ) ∣ k) : g ^ k = 1 := by
  obtain ⟨j, rfl⟩ := hk
  rw [zpow_mul, zpow_natCast, hg, one_zpow]

end Clock

/-- For a fixed nonzero exponent `k`, the number `m ^ n` does not divide `k` once `n` is
large. -/
theorem eventually_not_dvd {m : ℕ} (hm : 2 ≤ m) {k : ℤ} (hk : k ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ¬ ((m ^ n : ℕ) : ℤ) ∣ k := by
  filter_upwards [eventually_ge_atTop k.natAbs] with n hn h
  have h1 : m ^ n ≤ k.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hk) (Int.natCast_dvd.1 h)
  have h2 : n < m ^ n := Nat.lt_pow_self (by omega)
  omega

namespace ChainModel

variable {m l : ℕ} (M : ChainModel m l)

theorem dvd_first {n : ℕ} {x : M.X n} {i : ℤ} (h : M.φ n (of 0 ^ i) x = x) :
    ((m ^ n : ℕ) : ℤ) ∣ i := by
  obtain ⟨θ, hθ⟩ := M.clock_first n
  rw [map_zpow] at h
  exact dvd_of_clock hθ h

theorem dvd_last {n : ℕ} {x : M.X n} {i : ℤ} (h : M.φ n (of l ^ i) x = x) :
    ((m ^ n : ℕ) : ℤ) ∣ i := by
  obtain ⟨θ, hθ⟩ := M.clock_last n
  rw [map_zpow] at h
  exact dvd_of_clock hθ h

theorem indep_last {n : ℕ} {x : M.X n} {i j : ℤ}
    (h : M.φ n (of 0 ^ i) x = M.φ n (of l ^ j) x) : ((m ^ n : ℕ) : ℤ) ∣ j := by
  have h1 := M.indep n x i j h
  refine M.dvd_last (x := x) ?_
  rw [← h, map_zpow, zpow_eq_one_of_dvd (M.pow_first n) h1, Equiv.Perm.one_apply]

/-- (C5) for the first generator: a word outside `⟨b_0⟩` moves almost every point out
of its `b_0`-orbit. -/
theorem sep_first (hm : 2 ≤ m) {w : FreeGroup ℕ}
    (hw : ∀ i : ℤ, chainMk m l w ≠ chainMk m l (of 0 ^ i)) :
    AE fun n x => ∀ i : ℤ, M.φ n w x ≠ M.φ n (of 0 ^ i) x := by
  by_cases h : ∀ i j : ℤ, chainMk m l w ≠ chainMk m l (of 0 ^ i * of l ^ j)
  · refine (M.sep w h).mono' fun n x hx i => ?_
    simpa using hx i 0
  · push Not at h
    obtain ⟨i, j, hij⟩ := h
    have hj : j ≠ 0 := by
      rintro rfl
      exact hw i (by simpa using hij)
    refine (M.resp.of_mk_eq hij).mono ?_
    filter_upwards [eventually_not_dvd hm hj] with n hn x hx p hp
    rw [hx, map_mul, Equiv.Perm.mul_apply] at hp
    apply hn
    refine M.indep_last (x := x) (i := p - i) ?_
    rw [← neg_add_eq_sub, zpow_add, map_mul, Equiv.Perm.mul_apply, ← hp, zpow_neg, map_inv,
      ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-- (C5) for the last generator. -/
theorem sep_last (hm : 2 ≤ m) {w : FreeGroup ℕ}
    (hw : ∀ i : ℤ, chainMk m l w ≠ chainMk m l (of l ^ i)) :
    AE fun n x => ∀ i : ℤ, M.φ n w x ≠ M.φ n (of l ^ i) x := by
  by_cases h : ∀ i j : ℤ, chainMk m l w ≠ chainMk m l (of 0 ^ i * of l ^ j)
  · refine (M.sep w h).mono' fun n x hx i => ?_
    simpa using hx 0 i
  · push Not at h
    obtain ⟨i, j, hij⟩ := h
    have hi : i ≠ 0 := by
      rintro rfl
      exact hw j (by simpa using hij)
    refine (M.resp.of_mk_eq hij).mono ?_
    filter_upwards [eventually_not_dvd hm hi] with n hn x hx p hp
    rw [hx, map_mul, Equiv.Perm.mul_apply] at hp
    apply hn
    refine M.indep n (M.φ n (of l ^ j) x) i (p - j) ?_
    rw [hp, ← Equiv.Perm.mul_apply, ← map_mul, ← zpow_add, sub_add_cancel]

/-- (C6): the same separation with the two generators in the other order. -/
theorem sep_reverse {w : FreeGroup ℕ}
    (hw : ∀ i j : ℤ, chainMk m l w ≠ chainMk m l (of l ^ i * of 0 ^ j)) :
    AE fun n x => ∀ i j : ℤ, M.φ n w x ≠ M.φ n (of l ^ i * of 0 ^ j) x := by
  have h : ∀ i j : ℤ, chainMk m l w⁻¹ ≠ chainMk m l (of 0 ^ i * of l ^ j) := by
    intro i j hij
    apply hw (-j) (-i)
    rw [map_inv, inv_eq_iff_eq_inv, ← map_inv, mul_inv_rev, ← zpow_neg, ← zpow_neg] at hij
    exact hij
  refine ((M.sep w⁻¹ h).perm fun n => M.φ n w).mono' fun n x hx i j hij => ?_
  apply hx (-j) (-i)
  have h1 : M.φ n w⁻¹ (M.φ n w x) = x := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have h2 : (of 0 ^ (-j) * of l ^ (-i) * (of l ^ i * of 0 ^ j) : FreeGroup ℕ) = 1 := by group
  rw [h1, hij, ← Equiv.Perm.mul_apply, ← map_mul, h2, map_one, Equiv.Perm.one_apply]

end ChainModel

end HigmanSofic
