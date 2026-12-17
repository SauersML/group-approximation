/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.ManifoldDegree.ChartBalls
public import AsphericalHopfQuestion.ManifoldDegree.CoversOnce

/-!
# The top homology of a closed manifold, and the degree of a map read off from one open set

Let `M` be a closed connected topological manifold of dimension `n ≥ 2`: a compact connected
Hausdorff space with charts in `ℝⁿ`.  It need not be smooth, and no orientation is chosen.

* `isZero_or_nonempty_iso_int`: `H_n(M; ℤ)` is `0` or isomorphic to `ℤ`.
* `injective_of_coversOnce`: let `f : M → N` be a map to another such manifold, and `U ≠ ∅` an open
  set in `N` such that every point of `U` has exactly one preimage. Then `f` is injective on
  `H_n( ; ℤ)`.
* `isIso_of_coversOnce`, `hasDegreeOne_comp_self`: if moreover `N = M`, then `f` is an isomorphism
  on `H_n(M; ℤ)`, and `f ∘ f` is the identity on it.

If `M` is orientable, the last item means that `f` has degree `1` or `-1`; this is said here in
words only. If `H_n(M; ℤ) = 0`, it says nothing.

The first statement is Hatcher, *Algebraic Topology*, Theorem 3.26 (a), (b), for integer
coefficients.

Over `U` the map `f` has a continuous inverse, because `M` is compact and `N` is Hausdorff
(`coversOnce_of_existsUnique`). The proofs are in `CoversOnce.lean`, for spaces with balls; a
manifold has balls by `hasBalls_of_chartedSpace`.

No human expert has reviewed this.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Topology

namespace AsphericalHopfQuestion.ManifoldDegree

open AsphericalHopfQuestion.Construction

noncomputable section

section Manifold

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

variable {n : ℕ} (hn : 2 ≤ n) [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

include hn in
/-- **The top homology of a closed connected topological manifold is `0` or `ℤ`.** -/
theorem isZero_or_nonempty_iso_int :
    IsZero (Homology n M) ∨ Nonempty (Homology n M ≅ ModuleCat.of ℤ ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact isZero_or_nonempty_iso_int_of_hasBalls
    (hasBalls_of_chartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M) (by omega)
    finrank_euclideanSpace_fin

include hn in
/-- **The square of a self-map has degree one, if all points of some nonempty open set have exactly
one preimage.**  Here `HasDegreeOne` means that the map is the identity on `H_n(M; ℤ)`, so the
statement is empty if this group is zero. -/
theorem hasDegreeOne_comp_self {f : C(M, M)} {U : Set M} (hU : IsOpen U) (hne : U.Nonempty)
    (hf : ∀ y ∈ U, ∃! x, f x = y) : HasDegreeOne n (f.comp f) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (homologyMap_comp (k + 1) f f).trans (comp_self_of_coversOnce_of_hasBalls
    (hasBalls_of_chartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M) (by omega)
    finrank_euclideanSpace_fin hU hne (coversOnce_of_existsUnique hf))

end Manifold

end

end AsphericalHopfQuestion.ManifoldDegree
