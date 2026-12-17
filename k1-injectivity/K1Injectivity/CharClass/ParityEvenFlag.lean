/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleFlagStage
public import K1Injectivity.CharClass.ParityEvenTransport

/-! # Injectivity of the flag pullback, from the per-stage statement -/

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

/-- **Injectivity from a continuous left inverse.**  Stated with `cmap` only: going
through `TopCat.isoOfHomeo` and `Iso.hom` instead exhausts the heartbeat budget on
these spaces, because the unifier has to whnf `Proj (flagRest p n)`, whose defining
predicate mentions the rest bundle applied at points. -/
theorem totalH_map_injective_of_leftInv {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (g : C(B, A)) (hfg : ∀ b, f (g b) = b) :
    Function.Injective (TotalH.map (cmap f)) := by
  have hcomp : cmap g ≫ cmap f = 𝟙 (TopCat.of B) := by
    apply TopCat.ext
    intro b
    exact hfg b
  intro c c' hcc
  have h2 := congrArg (TotalH.map (cmap g)) hcc
  rw [← totalH_map_comp, ← totalH_map_comp, hcomp, totalH_map_id, totalH_map_id] at h2
  exact h2

/-- **One stage of the tower.**  Forgetting the last line is injective on cohomology as
soon as the projection of the projective bundle of the rest is. -/
theorem flagForget_map_injective (p : Bundle X ι) (n : ℕ)
    (h : Function.Injective
      (TotalH.map (cmap (Bundle.projPi (Bundle.flagRest p n))))) :
    Function.Injective (TotalH.map (cmap (Bundle.flagForget p n))) := by
  have hfe : cmap (Bundle.flagForget p n)
      = cmap (⟨Bundle.flagSucc p n, (Bundle.flagSucc p n).continuous⟩ :
            C(Bundle.Flag p (n + 1), Bundle.Proj (Bundle.flagRest p n))) ≫
          cmap (Bundle.projPi (Bundle.flagRest p n)) := by
    apply TopCat.ext
    intro w
    exact (Bundle.flagSucc_over_base p n w).symm
  rw [hfe]
  refine totalH_map_injective_comp _ _ ?_ h
  exact totalH_map_injective_of_leftInv _
    ⟨(Bundle.flagSucc p n).symm, (Bundle.flagSucc p n).symm.continuous⟩
    (fun b => (Bundle.flagSucc p n).apply_symm_apply b)

theorem flagProj_zero_map_injective (p : Bundle X ι) :
    Function.Injective (TotalH.map (cmap (Bundle.flagProj p 0))) :=
  totalH_map_injective_of_leftInv _
    ⟨(Bundle.flagZero p).symm, (Bundle.flagZero p).symm.continuous⟩
    (fun x => by
      rw [← Bundle.flagZero_eq_flagProj]
      exact (Bundle.flagZero p).apply_symm_apply x)

/-- **The whole tower.**  The per-stage hypothesis is asked for only at the stages
the induction to height `r` uses, `n < r`: at `n ≥ r` the rest bundle has rank zero,
where the projective-bundle statement is not available. -/
theorem flagProj_map_injective (p : Bundle X ι) :
    ∀ r : ℕ, (∀ n : ℕ, n < r →
        Function.Injective (TotalH.map (cmap (Bundle.flagForget p n)))) →
      Function.Injective (TotalH.map (cmap (Bundle.flagProj p r))) := by
  intro r
  induction r with
  | zero => intro _; exact flagProj_zero_map_injective p
  | succ r ih =>
    intro hstage
    have hcomp : cmap (Bundle.flagProj p (r + 1))
        = cmap (Bundle.flagForget p r) ≫ cmap (Bundle.flagProj p r) := by
      apply TopCat.ext
      intro w
      rfl
    rw [hcomp]
    exact totalH_map_injective_comp _ _ (hstage r (by omega))
      (ih fun n hn => hstage n (by omega))

theorem flagProj_map_injective_of_proj (p : Bundle X ι) (r : ℕ)
    (hproj : ∀ n : ℕ, n < r → Function.Injective
      (TotalH.map (cmap (Bundle.projPi (Bundle.flagRest p n))))) :
    Function.Injective (TotalH.map (cmap (Bundle.flagProj p r))) :=
  flagProj_map_injective p r (fun n hn => flagForget_map_injective p n (hproj n hn))

end

end Wu
end CharClass
end K1Injectivity
