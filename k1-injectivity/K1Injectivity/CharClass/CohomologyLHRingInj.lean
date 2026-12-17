/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyLHRingComponent

/-! # Injectivity of the ring-level Leray–Hirsch combination -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace K1Injectivity.CharClass

noncomputable section

namespace LHCast

open LH

variable {X P : TopCat.{0}}

set_option maxHeartbeats 1000000 in
/-- **The ring-level combination is injective.**  Reach the `i`-th coefficient in
degree `m` by looking at degree `2i + m`, where `i` is in range. -/
theorem lhFun_injective {π : P ⟶ X} {ξ : Hmod2 P 2} {r : ℕ}
    (L : LerayHirschGraded π ξ r) : Function.Injective (lhFun π r ξ) := by
  intro c c' h
  funext i
  ext m
  have hn : (i : ℕ) < lhDomainCard r (2 * (i : ℕ) + m) :=
    (mem_lhDomain_iff r (2 * (i : ℕ) + m) (i : ℕ)).mpr ⟨i.isLt, by omega⟩
  have hcomp := congrArg (TotalH.component P (2 * (i : ℕ) + m)) h
  rw [component_lhFun, component_lhFun] at hcomp
  have hval := congrFun ((L.bij (2 * (i : ℕ) + m)).1 hcomp) ⟨(i : ℕ), hn⟩
  simp only [degFun, dite_eq_left i.isLt] at hval
  have hm : 2 * (i : ℕ) + m - 2 * (i : ℕ) = m := by omega
  show TotalH.component X m (c i) = TotalH.component X m (c' i)
  rw [← hm]
  exact hval

end LHCast

end

end K1Injectivity.CharClass
