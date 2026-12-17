/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartPeelUniq

/-! # The peel tower, and existence of the decomposition -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

namespace K1Injectivity.CharClass

noncomputable section

namespace KnCP

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-! ## 1. One peel, with the generator on the right -/

set_option maxHeartbeats 1000000 in
/-- **`cpSplit_closed` with the generator cupped on the right**, and the degree
written as `m + 2`.  This is where the single `cup_comm` is spent. -/
theorem peel_right (hd : 1 ≤ d + 1) (m : ℕ) (z : Hmod2 (cpProdTop U d) (m + 2)) :
    ∃ (a : Hmod2 (TopCat.of U) (m + 2)) (y : Hmod2 (cpProdTop U d) m),
      z = pull (cpPrU U d) (m + 2) a
        + cup y (pull (cpPrCP U d) 2 (cpGen (d + 1) hd)) := by
  obtain ⟨a, y, hay⟩ :=
    cpSplit_closed (d + 1) (by omega) U hd m (cohCast (Nat.add_comm m 2) z)
  refine ⟨cohCast (Nat.add_comm 2 m) a, y, ?_⟩
  have h := congrArg (cohCast (Nat.add_comm 2 m)) hay
  rw [cohCast_cohCast, cohCast_self, cohCast_add, ← KnHemi.pull_cohCast,
    cup_comm (pull (cpSnd U (d + 1)) 2 (cpGen (d + 1) hd)) y, cohCast_cohCast,
    cohCast_self] at h
  exact h

/-! ## 2. The tower -/

/-- **The Horner polynomial in the generator**, with every coefficient pulled back
from the base.  Expanded, `peelTower … a k` is the sum over `i ≤ k` of `a i`
pulled back and cupped with the `(k - i)`-th power of the generator: coefficient
on the left, power on the right, which is `lhTerm`'s convention. -/
def peelTower (hd : 1 ≤ d + 1) (m : ℕ)
    (a : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j)) :
    (k : ℕ) → Hmod2 (cpProdTop U d) (m + 2 * k)
  | 0 => pull (cpPrU U d) (m + 2 * 0) (a 0)
  | (k + 1) => pull (cpPrU U d) (m + 2 * (k + 1)) (a (k + 1))
      + cup (peelTower hd m a k) (pull (cpPrCP U d) 2 (cpGen (d + 1) hd))

/-- The tower reads only the coefficients up to its length. -/
theorem peelTower_congr (hd : 1 ≤ d + 1) (m : ℕ)
    (a b : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j)) :
    ∀ (k : ℕ), (∀ j, j ≤ k → a j = b j) →
      peelTower U d hd m a k = peelTower U d hd m b k := by
  intro k
  induction k with
  | zero =>
    intro h
    simp only [peelTower]
    rw [h 0 (by omega)]
  | succ e ih =>
    intro h
    simp only [peelTower]
    rw [h (e + 1) (by omega), ih (fun j hj => h j (by omega))]

/-- Extending a tower by one coefficient at the top.  The new coefficient is
stated at the index the tower needs, so the branch that selects it carries a cast
between syntactically equal degrees and disappears. -/
theorem peelTower_succ_of (hd : 1 ≤ d + 1) (m k : ℕ)
    (a : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j))
    (atop : Hmod2 (TopCat.of U) (m + 2 * (k + 1))) :
    ∃ b : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j),
      peelTower U d hd m b (k + 1)
        = pull (cpPrU U d) (m + 2 * (k + 1)) atop
          + cup (peelTower U d hd m a k)
              (pull (cpPrCP U d) 2 (cpGen (d + 1) hd)) := by
  refine ⟨fun j => if h : j = k + 1 then cohCast (by omega) atop else a j, ?_⟩
  have hcong : peelTower U d hd m
      (fun j => if h : j = k + 1 then cohCast (by omega) atop else a j) k
      = peelTower U d hd m a k :=
    peelTower_congr U d hd m _ a k (fun j hj => by rw [dite_eq_right (by omega)])
  simp only [peelTower]
  rw [dite_eq_left trivial, cohCast_self, hcong]

/-! ## 3. Existence -/

set_option maxHeartbeats 1000000 in
/-- **Every class on `U × ℂP^{d+1}` is a tower.**  The recursion is on the degree,
not the rank: each peel drops the degree by two, and below two the
statement is direct.  No truncation is needed, because the coefficients beyond the rank
multiply powers of the generator that vanish. -/
theorem exists_peelTower (hd : 1 ≤ d + 1) :
    ∀ (N : ℕ) (z : Hmod2 (cpProdTop U d) N),
      ∃ (m k : ℕ) (_ : m < 2) (hN : m + 2 * k = N)
        (a : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j)),
        z = cohCast hN (peelTower U d hd m a k) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro z
    rcases Nat.lt_or_ge N 2 with hN | hN
    · obtain ⟨a₀, ha₀⟩ := exists_pull_cpFst_of_lt U (d + 1) N hN z
      refine ⟨N, 0, hN, by omega,
        fun j => Nat.casesOn (motive := fun j => Hmod2 (TopCat.of U) (N + 2 * j)) j a₀
          (fun _ => 0), ?_⟩
      rw [cohCast_self]
      exact ha₀
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      obtain ⟨atop, y, hay⟩ := peel_right U d hd M z
      obtain ⟨m, k, hm, hMk, a', ha'⟩ := ih M (by omega) y
      subst hMk
      rw [cohCast_self] at ha'
      obtain ⟨b, hb⟩ := peelTower_succ_of U d hd m k a' atop
      refine ⟨m, k + 1, hm, by omega, b, ?_⟩
      rw [cohCast_self, hb, ← ha']
      exact hay

end KnCP

end

end K1Injectivity.CharClass
