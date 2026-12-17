/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschCompact
public import K1Injectivity.CharClass.ParityEvenFlag
public import K1Injectivity.CharClass.RelativeBundleNonempty

/-! # The flag tower's pullback injectivity, unconditionally -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Wu

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- Every stage of the flag tower is compact when the base is. -/
theorem flag_compactSpace [CompactSpace X] (p : Bundle X ι) (n : ℕ) :
    CompactSpace (Bundle.Flag p n) := by
  induction n with
  | zero => exact (Bundle.flagZero p).symm.compactSpace
  | succ n ih =>
    have := ih
    exact (Bundle.flagSucc p n).symm.compactSpace

/-- The rank of the rest bundle at stage `n`, in the additive form. -/
theorem flagRest_rank_eq (p : Bundle X ι) (r : ℕ) (hr : ∀ x, p.rank x = r) (n : ℕ)
    (w : Bundle.Flag p n) : (Bundle.flagRest p n).rank w + n = r := by
  have h := Bundle.rank_flagRest p n w
  rw [hr (Bundle.flagProj p n w)] at h
  exact h

/-- Every stage of the tower up to the top is non-empty. -/
theorem flag_nonempty [CompactSpace X] [Nonempty X] (p : Bundle X ι) (r : ℕ)
    (hr : ∀ x, p.rank x = r) : ∀ n : ℕ, n ≤ r → Nonempty (Bundle.Flag p n) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨(Bundle.flagZero p).symm (Classical.arbitrary X)⟩
  | succ n ih =>
    intro hn
    have := ih (by omega)
    have := flag_compactSpace p n
    have hpos : ∀ w : Bundle.Flag p n, 0 < (Bundle.flagRest p n).rank w := by
      intro w
      have h := flagRest_rank_eq p r hr n w
      omega
    have : Nonempty (Bundle.Proj (Bundle.flagRest p n)) :=
      RelativeSupport.nonempty_proj_of_forall (Bundle.flagRest p n) hpos
    exact ⟨(Bundle.flagSucc p n).symm (Classical.arbitrary _)⟩

/-- **The per-stage input, discharged.** -/
theorem flagRest_map_injective [DecidableEq ι] [CompactSpace X] [Nonempty X] (p : Bundle X ι)
    (r : ℕ) (hr : ∀ x, p.rank x = r) (n : ℕ) (hn : n < r) :
    Function.Injective (TotalH.map (cmap (Bundle.projPi (Bundle.flagRest p n)))) := by
  have := flag_compactSpace p n
  have := flag_nonempty p r hr n (by omega)
  refine totalH_map_injective _ ?_
  intro k
  exact (LH.lerayHirschGraded_compact (Bundle.flagRest p n) (r - n)
    (fun w => by have h := flagRest_rank_eq p r hr n w; omega) (by omega)).pull_injective
    (by omega) k

/-- **The flag pullback is injective, unconditionally.**  Nothing is left as a
hypothesis except what the LIX mapping torus has: a compact non-empty base and
constant rank. -/
theorem flagProj_map_injective_compact [DecidableEq ι] [CompactSpace X] [Nonempty X]
    (p : Bundle X ι)
    (r : ℕ) (hr : ∀ x, p.rank x = r) :
    Function.Injective (TotalH.map (cmap (Bundle.flagProj p r))) :=
  flagProj_map_injective_of_proj p r
    (fun n hn => flagRest_map_injective p r hr n hn)

end

end Wu
end CharClass
end K1Injectivity
