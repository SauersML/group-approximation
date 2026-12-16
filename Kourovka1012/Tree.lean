/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# The space of sequences and the maps used for Kourovka Problem 10.12

A point is a sequence `x 0, x 1, …` whose entry `x k` lies in `A k`, the disjoint union of
`ZMod (p k)` and two signs. The pairs `(p k, q k)` run through all pairs of a prime at least `3`
and a natural number, each of them infinitely often.

* `site k ρ` applies the permutation `ρ` to the entry in place `k`.
* `act k φ` looks for the first nonzero entry in a place `m ≥ k` and applies the permutation
  `φ m (x m)` to the next entry.

The main results are `act_update`, which describes `act k` in terms of `act (k + 1)`, and the fact
that `act k` is a homomorphism.
-/

@[expose] public section

namespace Kourovka1012

open Function Equiv

/-- The prime (or `3`) used in place `k`. -/
def p (k : ℕ) : ℕ :=
  if (Nat.unpair (Nat.unpair k).1).1.Prime ∧ 3 ≤ (Nat.unpair (Nat.unpair k).1).1 then
    (Nat.unpair (Nat.unpair k).1).1 else 3

/-- The slope used in place `k`. -/
def q (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).1).2

theorem three_le_p (k : ℕ) : 3 ≤ p k := by
  unfold p
  split_ifs with h
  · exact h.2
  · exact le_rfl

instance (k : ℕ) : NeZero (p k) := ⟨by have := three_le_p k; omega⟩

/-- Every pair of a prime `P ≥ 3` and a slope `r` occurs in arbitrarily late places. -/
theorem exists_level {P : ℕ} (hP : P.Prime) (h3 : 3 ≤ P) (r m : ℕ) :
    ∃ k, m ≤ k ∧ p k = P ∧ q k = r := by
  refine ⟨Nat.pair (Nat.pair P r) m, Nat.right_le_pair _ _, ?_, ?_⟩
  · simp [p, hP, h3]
  · simp [q]

/-- The entries allowed in place `k`: the residues modulo `p k` and two signs. -/
def A (k : ℕ) : Type := ZMod (p k) ⊕ Bool

instance (k : ℕ) : DecidableEq (A k) := inferInstanceAs (DecidableEq (ZMod (p k) ⊕ Bool))

instance (k : ℕ) : Fintype (A k) := inferInstanceAs (Fintype (ZMod (p k) ⊕ Bool))

/-- A residue as an entry. -/
def dig {k : ℕ} (v : ZMod (p k)) : A k := Sum.inl v

/-- A sign as an entry. -/
def sgn {k : ℕ} (b : Bool) : A k := Sum.inr b

instance (k : ℕ) : Zero (A k) := ⟨dig 0⟩

theorem zero_eq_dig (k : ℕ) : (0 : A k) = dig 0 := rfl

theorem dig_inj {k : ℕ} {u v : ZMod (p k)} : (dig u : A k) = dig v ↔ u = v :=
  Sum.inl_injective.eq_iff

theorem sgn_inj {k : ℕ} {b c : Bool} : (sgn b : A k) = sgn c ↔ b = c :=
  Sum.inr_injective.eq_iff

theorem natCast_ne {k i j : ℕ} (hi : i < p k) (hj : j < p k) (h : i ≠ j) :
    (i : ZMod (p k)) ≠ (j : ZMod (p k)) := by
  rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  exact h

theorem card_A (k : ℕ) : Fintype.card (A k) = p k + 2 := by
  change Fintype.card (ZMod (p k) ⊕ Bool) = _
  rw [Fintype.card_sum, ZMod.card, Fintype.card_bool]

/-- The space of sequences. -/
abbrev X : Type := ∀ k : ℕ, A k

/-- A rule that says, for each place `m` and entry `d`, how the next entry is permuted. -/
abbrev Drv : Type := ∀ m : ℕ, A m → Perm (A (m + 1))

/-- Apply a permutation to the entry in place `k`. -/
def site (k : ℕ) : Perm (A k) →* Perm X where
  toFun ρ :=
    { toFun := fun x => update x k (ρ (x k))
      invFun := fun x => update x k (ρ⁻¹ (x k))
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  map_one' := Equiv.ext fun x => by simp
  map_mul' ρ σ := Equiv.ext fun x => by simp

theorem site_apply {k : ℕ} (ρ : Perm (A k)) (x : X) : site k ρ x = update x k (ρ (x k)) := rfl

theorem site_self {k : ℕ} (ρ : Perm (A k)) (x : X) : site k ρ x k = ρ (x k) := by
  rw [site_apply, update_self]

theorem site_of_ne {k j : ℕ} (h : j ≠ k) (ρ : Perm (A k)) (x : X) : site k ρ x j = x j := by
  rw [site_apply, update_of_ne h]

theorem site_update {k : ℕ} (ρ : Perm (A k)) (z : X) (e : A k) :
    site k ρ (update z k e) = update z k (ρ e) := by
  rw [site_apply, update_self, update_idem]

theorem site_succ_update {k : ℕ} (π : Perm (A (k + 1))) (z : X) (e : A k) :
    site (k + 1) π (update z k e) = update (site (k + 1) π z) k e := by
  rw [site_apply, site_apply, update_of_ne (Nat.succ_ne_self k)]
  exact update_comm (Nat.succ_ne_self k).symm _ _ _

/-- `m` is the first place, from `k` on, in which `x` has a nonzero entry. -/
def Hit (k m : ℕ) (x : X) : Prop :=
  k ≤ m ∧ x m ≠ 0 ∧ ∀ l, k ≤ l → l < m → x l = 0

theorem hit_congr {k m : ℕ} {x y : X} (h : ∀ l, k ≤ l → l ≤ m → x l = y l) :
    Hit k m x ↔ Hit k m y := by
  unfold Hit
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun l hl hm => ?_⟩
    · rwa [← h m h1 le_rfl]
    · rw [← h l hl hm.le]
      exact h3 l hl hm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun l hl hm => ?_⟩
    · rwa [h m h1 le_rfl]
    · rw [h l hl hm.le]
      exact h3 l hl hm

open scoped Classical in
/-- The map underlying `act`. -/
noncomputable def actFun (k : ℕ) (φ : Drv) (x : X) : ∀ j : ℕ, A j
  | 0 => x 0
  | m + 1 => if Hit k m x then φ m (x m) (x (m + 1)) else x (m + 1)

theorem actFun_hit {k m : ℕ} {φ : Drv} {x : X} (h : Hit k m x) :
    actFun k φ x (m + 1) = φ m (x m) (x (m + 1)) := ite_eq_left h

theorem actFun_not_hit {k m : ℕ} {φ : Drv} {x : X} (h : ¬ Hit k m x) :
    actFun k φ x (m + 1) = x (m + 1) := ite_eq_right h

theorem actFun_of_le {k j : ℕ} {φ : Drv} {x : X} (h : j ≤ k) : actFun k φ x j = x j := by
  cases j with
  | zero => rfl
  | succ j => exact actFun_not_hit fun h' => by have := h'.1; omega

theorem actFun_of_hit_le {k m j : ℕ} {φ : Drv} {x : X} (h : Hit k m x) (hj : j ≤ m) :
    actFun k φ x j = x j := by
  cases j with
  | zero => rfl
  | succ j => exact actFun_not_hit fun h' => h'.2.1 (h.2.2 j h'.1 (by omega))

theorem actFun_eq_of_zeros {k m : ℕ} {φ : Drv} {x : X}
    (h : ∀ l, k ≤ l → l < m → actFun k φ x l = 0) (l : ℕ) (hl : l ≤ m) :
    actFun k φ x l = x l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    refine actFun_not_hit fun h' => h'.2.1 ?_
    rw [← ih (by omega)]
    exact h l h'.1 (by omega)

theorem hit_actFun {k m : ℕ} {φ : Drv} {x : X} : Hit k m (actFun k φ x) ↔ Hit k m x := by
  constructor
  · intro h
    exact (hit_congr fun l _ hl => actFun_eq_of_zeros h.2.2 l hl).1 h
  · intro h
    exact (hit_congr fun l _ hl => actFun_of_hit_le h hl).2 h

theorem actFun_one (k : ℕ) (x : X) : actFun k 1 x = x := by
  funext j
  cases j with
  | zero => rfl
  | succ m =>
    by_cases h : Hit k m x
    · exact actFun_hit h
    · exact actFun_not_hit h

theorem actFun_mul (k : ℕ) (φ ψ : Drv) (x : X) :
    actFun k (φ * ψ) x = actFun k φ (actFun k ψ x) := by
  funext j
  cases j with
  | zero => rfl
  | succ m =>
    by_cases h : Hit k m x
    · have h1 : actFun k φ (actFun k ψ x) (m + 1)
          = φ m (actFun k ψ x m) (actFun k ψ x (m + 1)) := actFun_hit (hit_actFun.2 h)
      rw [h1, actFun_of_hit_le h le_rfl, actFun_hit (φ := ψ) h]
      exact actFun_hit h
    · have h1 : actFun k φ (actFun k ψ x) (m + 1) = actFun k ψ x (m + 1) :=
        actFun_not_hit (mt hit_actFun.1 h)
      rw [h1, actFun_not_hit (φ := ψ) h]
      exact actFun_not_hit h

/-- Find the first nonzero entry in a place `m ≥ k` and apply `φ m (x m)` to the next entry. -/
noncomputable def act (k : ℕ) : Drv →* Perm X where
  toFun φ :=
    { toFun := actFun k φ
      invFun := actFun k φ⁻¹
      left_inv := fun x => by rw [← actFun_mul, inv_mul_cancel, actFun_one]
      right_inv := fun x => by rw [← actFun_mul, mul_inv_cancel, actFun_one] }
  map_one' := Equiv.ext fun x => actFun_one k x
  map_mul' φ ψ := Equiv.ext fun x => actFun_mul k φ ψ x

theorem act_hit {k m : ℕ} {φ : Drv} {x : X} (h : Hit k m x) :
    act k φ x (m + 1) = φ m (x m) (x (m + 1)) := actFun_hit h

theorem act_not_hit {k m : ℕ} {φ : Drv} {x : X} (h : ¬ Hit k m x) :
    act k φ x (m + 1) = x (m + 1) := actFun_not_hit h

theorem act_of_le {k j : ℕ} {φ : Drv} {x : X} (h : j ≤ k) : act k φ x j = x j := actFun_of_le h

theorem act_of_hit_le {k m j : ℕ} {φ : Drv} {x : X} (h : Hit k m x) (hj : j ≤ m) :
    act k φ x j = x j := actFun_of_hit_le h hj

theorem hit_act {k m : ℕ} {φ : Drv} {x : X} : Hit k m (act k φ x) ↔ Hit k m x := hit_actFun

/-- `act (k + 1)` does not see the entry in place `k`. -/
theorem act_succ_update {k : ℕ} (φ : Drv) (z : X) (e : A k) :
    act (k + 1) φ (update z k e) = update (act (k + 1) φ z) k e := by
  funext j
  by_cases hj : j ≤ k + 1
  · rw [act_of_le hj]
    by_cases hjk : j = k
    · subst hjk
      rw [update_self, update_self]
    · rw [update_of_ne hjk, update_of_ne hjk, act_of_le hj]
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hiff : Hit (k + 1) m (update z k e) ↔ Hit (k + 1) m z :=
      hit_congr fun l hl _ => update_of_ne (by omega) _ _
    have h1 : (update z k e) m = z m := update_of_ne (by omega) _ _
    have h2 : (update z k e) (m + 1) = z (m + 1) := update_of_ne (by omega) _ _
    have h3 : (update (act (k + 1) φ z) k e) (m + 1) = act (k + 1) φ z (m + 1) :=
      update_of_ne (by omega) _ _
    rw [h3]
    by_cases h : Hit (k + 1) m z
    · rw [act_hit (hiff.2 h), act_hit h, h1, h2]
    · rw [act_not_hit (mt hiff.1 h), act_not_hit h, h2]

/-- How `act k φ` works on a point with entry `e` in place `k`: if `e = 0`, it works as
`act (k + 1) φ` on the places after `k`, and otherwise it applies `φ k e` in place `k + 1`. -/
theorem act_update {k : ℕ} (φ : Drv) (z : X) (e : A k) :
    act k φ (update z k e) =
      update (if e = 0 then act (k + 1) φ z else site (k + 1) (φ k e) z) k e := by
  funext j
  rcases lt_trichotomy j k with hj | hj | hj
  · rw [act_of_le hj.le, update_of_ne hj.ne, update_of_ne hj.ne]
    split_ifs
    · rw [act_of_le (by omega)]
    · rw [site_of_ne (by omega)]
  · subst hj
    rw [act_of_le le_rfl, update_self, update_self]
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h2 : (update z k e) (m + 1) = z (m + 1) := update_of_ne (by omega) _ _
    by_cases he : e = 0
    · rw [ite_eq_left he]
      have h3 : (update (act (k + 1) φ z) k e) (m + 1) = act (k + 1) φ z (m + 1) :=
        update_of_ne (by omega) _ _
      rw [h3]
      have hiff : Hit k m (update z k e) ↔ Hit (k + 1) m z := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hne : m ≠ k := by
            rintro rfl
            exact h2 (by rw [update_self, he])
          refine ⟨by omega, ?_, fun l hl hlm => ?_⟩
          · rwa [update_of_ne hne] at h2
          · have h4 := h3 l (by omega) hlm
            rwa [update_of_ne (by omega)] at h4
        · rintro ⟨h1, h2, h3⟩
          refine ⟨by omega, ?_, fun l hl hlm => ?_⟩
          · rwa [update_of_ne (by omega)]
          · by_cases hlk : l = k
            · subst hlk
              rw [update_self, he]
            · rw [update_of_ne hlk]
              exact h3 l (by omega) hlm
      by_cases h : Hit (k + 1) m z
      · have h1 : (update z k e) m = z m := update_of_ne (by have := h.1; omega) _ _
        rw [act_hit (hiff.2 h), act_hit h, h1, h2]
      · rw [act_not_hit (mt hiff.1 h), act_not_hit h, h2]
    · rw [ite_eq_right he]
      have h3 : (update (site (k + 1) (φ k e) z) k e) (m + 1) = site (k + 1) (φ k e) z (m + 1) :=
        update_of_ne (by omega) _ _
      rw [h3]
      by_cases hmk : m = k
      · subst hmk
        have h : Hit m m (update z m e) :=
          ⟨le_rfl, by rwa [update_self], fun l h1 h2 => by omega⟩
        rw [act_hit h, h2, update_self, site_self]
      · have h : ¬ Hit k m (update z k e) := by
          rintro ⟨h1, -, h4⟩
          have h5 := h4 k le_rfl (by omega)
          rw [update_self] at h5
          exact he h5
        rw [act_not_hit h, h2, site_of_ne (by omega)]

end Kourovka1012

end
