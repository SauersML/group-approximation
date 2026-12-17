/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.BallTop

/-!
# `W` reflected has top homology

`Sphere.not_isZero_WReflected`: let `W` be path connected, of dimension `k ≥ 2`, and reflect it in its
mirrors.  Then `H_k` of the result is not zero.

`W` reflected, times the plane, is an open piece of the reflected ball (`Sphere.exists_thick_reflected`),
and the reflected ball is a closed manifold of dimension `k + 2` whose top homology is not zero
(`Sphere.not_isZero_ballReflected`).  The rest is `ManifoldDegree.not_isZero_of_plane`: cut twice.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology CategoryTheory CategoryTheory.Limits
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ManifoldDegree

noncomputable section

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) [Fintype V] [DecidableEq V] [Nonempty V]
  {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- The mirrors of `W`. -/
abbrev wall (r : S.Mirror γ l) : Set (S.W γ l) := {x | S.mir r.1 x.1 = 0}

omit [DecidableEq V] in
theorem isClosed_wall (r : S.Mirror γ l) : IsClosed (S.wall γ l r) :=
  isClosed_eq ((HalfCube.continuous_mir r.1).comp continuous_subtypeVal) continuous_const

omit [DecidableEq V] in
theorem wall_nonempty (r : S.Mirror γ l) : (S.wall γ l r).Nonempty := by
  obtain ⟨r, x, hx, h⟩ := r
  exact ⟨⟨x, hx⟩, h⟩

omit [DecidableEq V] in
theorem compactSpace_WReflected : CompactSpace (Reflected (S.wall γ l)) := by
  haveI : CompactSpace (S.W γ l) := isCompact_iff_compactSpace.1 (S.isCompact_W γ l)
  exact compactSpace_reflected (S.isClosed_wall γ l)

theorem hasBalls_WReflected [Fintype I] :
    HasBalls (EuclideanSpace ℝ (Fin S.dim)) (Reflected (S.wall γ l)) := by
  haveI : Finite (S.Mirror γ l) := S.finite_mirror γ l
  obtain ⟨hc⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin S.dim)) (Reflected (S.wall γ l))) :=
    nonempty_chartedSpace_reflected (S.cornerAt_W γ l)
  haveI := hc
  exact hasBalls_of_chartedSpace _ _

/-- **`W` reflected has top homology.** -/
theorem not_isZero_WReflected [Fintype I] [PathConnectedSpace (S.W γ l)] {k : ℕ} (hk : 2 ≤ k)
    (hI : Fintype.card I = k + 2) : ¬ IsZero (Homology k (Reflected (S.wall γ l))) := by
  haveI : Finite (S.Mirror γ l) := S.finite_mirror γ l
  haveI := S.compactSpace_WReflected γ l
  haveI : PathConnectedSpace (Reflected (S.wall γ l)) :=
    Reflected.pathConnectedSpace (S.wall_nonempty γ l)
  haveI := S.compactSpace_ballReflected
  haveI := S.pathConnectedSpace_ballReflected
  obtain ⟨hc⟩ := S.nonempty_chartedSpace_ballReflected
  haveI := hc
  have hd : S.dim = k := by
    show Fintype.card I - 2 = k
    omega
  obtain ⟨e, he⟩ := S.exists_thick_reflected γ l
  let ψ : Reflected (S.wall γ l) × ℂ ≃ₜ Reflected (S.wall γ l) × (ℝ × ℝ) :=
    (Homeomorph.refl _).prodCongr Complex.equivRealProdCLM.toHomeomorph
  have hφ : IsOpenEmbedding (e ∘ ψ) := he.comp ψ.isOpenEmbedding
  exact not_isZero_of_plane (E₀ := EuclideanSpace ℝ (Fin S.dim))
    (E := EuclideanSpace ℝ (Fin (Fintype.card I))) (S.hasBalls_WReflected γ l) hk
    (finrank_euclideanSpace_fin.trans hd) (hasBalls_of_chartedSpace _ (Reflected S.ballWall))
    (finrank_euclideanSpace_fin.trans hI) (S.not_isZero_ballReflected (k := k + 1) (by omega) hI)
    ⟨e ∘ ψ, hφ.continuous⟩ hφ

end Sphere

end

end AsphericalHopfQuestion.Aspherical
