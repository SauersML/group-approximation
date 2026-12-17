/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Transport
public import DegreeOneSelfMap.Construction.CubeDegree
public import DegreeOneSelfMap.Construction.Domain
public import DegreeOneSelfMap.Construction.Double
public import DegreeOneSelfMap.Construction.Retract
public import DegreeOneSelfMap.Construction.SelfMap
public import DegreeOneSelfMap.Construction.Smooth

/-!
# From a finite complex that dominates itself to a closed manifold

Let `X` be a connected finite complex with maps `r, s : X → X` such that `r ∘ s` is homotopic to the
identity.  One says that `X` *dominates itself*.  If `r` is not a homotopy equivalence, then `X`
loses something under `r` although `r` has a right inverse.

This file turns `r` into a self-map of a closed manifold without losing anything of it.  If `X` has
`v` vertices, then in every dimension from `2 v + 2` on there are a closed connected orientable
smooth manifold `M`, which contains `X` as a retract up to homotopy, and a map `f : M → M` that is
an isomorphism on the top homology, so of degree `±1`, and that is `r` on `X` up to homotopy
(`exists_manifold_of_selfDomination`).

So what goes wrong for `r` goes wrong for `f`.

* If `f` is a homotopy equivalence, so is `r` (`RestrictsTo.isHomotopyEquivalence`).
* If `r` kills a loop, so does `f` (`RestrictsTo.killsLoop`).

The map `f ∘ f` has degree one and is `r ∘ r` on `X`.  Hence every self-domination of a finite
complex that is not a homotopy equivalence gives closed manifolds with self-maps of degree one that
are not homotopy equivalences (`exists_degreeOne_of_selfDomination`).

The idea.  Thicken `X` to a compact domain `D` in a space of large dimension.  There is so much room
that `s` becomes an embedding `J` of `D` into its own interior, and `r` can be changed by a homotopy
until it is the inverse of `J` on the small copy `J(D)`.  Let `M` be the double of `D`, and let `f`
fold `M` onto `D`, apply `r`, and put the result into the top half for points of the small copy in
the top half, into the bottom half for all others.  Each point inside the top half is hit exactly
once, so the degree is `±1`.  On the bottom half `f` is `r`.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open CategoryTheory ContinuousMap
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X]

/-! ## The manifold -/

/-- A domain and its product with a cube are homotopy equivalent. -/
noncomputable def Domain.IsCube.equiv {ι κ : Type} [Fintype ι] [Fintype κ] {D : Domain ι}
    {Q : Domain (ι ⊕ κ)} (hQ : D.IsCube Q) : D.carrier ≃ₕ Q.carrier where
  toFun := hQ.zero
  invFun := hQ.proj
  left_inv := Homotopic.refl (.id D.carrier)
  right_inv := hQ.zero_comp_proj

/-- The general lemma for a compact domain `D` in `ℝ^ι`: every dimension from `2 (card ι)` on is
possible. -/
theorem Domain.exists_manifold_of_selfDomination {ι : Type} [Fintype ι] (D : Domain ι)
    (h2 : 2 ≤ Fintype.card ι) (hD : ConnectedSpace D.carrier) (r s : C(D.carrier, D.carrier))
    (hrs : (r.comp s).Homotopic (.id D.carrier)) {n : ℕ} (hn : 2 * Fintype.card ι ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)), IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        IsIso (homologyMap n f) ∧ HasDegreeOne n (f.comp f) ∧ RestrictsTo f r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, hQ, -⟩ := exists_cube ι (ι ⊕ Fin (k + 1 - 2 * Fintype.card ι)) D
  have hcard : Fintype.card (ι ⊕ (ι ⊕ Fin (k + 1 - 2 * Fintype.card ι))) = k + 1 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    omega
  have hk : Fintype.card ι ≤ k := by omega
  have hQc : ConnectedSpace Q.carrier := connectedSpace_of_homotopyEquiv hQ.equiv hD
  have hQc' : _root_.IsConnected Q.carrier := isConnected_iff_connectedSpace.mpr hQc
  obtain ⟨f, hf, htop⟩ := D.exists_selfMap_restrictsTo Q hQ r s hrs
  obtain ⟨hcomp, hT2, hconn, hcharts⟩ := Q.double_closed_manifold (by omega) hQc
  have hsmooth := Q.exists_smooth_double
  rw [hcard] at hcharts hsmooth
  exact ⟨Q.double, inferInstance, f,
    ⟨hcomp, hT2, hconn, hcharts, hQ.homology_double hcard h2 hk hQc'⟩, hsmooth,
    hQ.isIso_of_coversTopOnce hcard h2 hk hQc' htop,
    hQ.hasDegreeOne_comp_self hcard h2 hk hQc' htop, hf⟩

/-- The same for a space that is homotopy equivalent to a compact domain. -/
theorem Domain.exists_manifold_of_homotopyEquiv {ι : Type} [Fintype ι] (D : Domain ι)
    (h2 : 2 ≤ Fintype.card ι) (c : X ≃ₕ D.carrier) (hX : ConnectedSpace X) (r s : C(X, X))
    (hrs : (r.comp s).Homotopic (.id X)) {n : ℕ} (hn : 2 * Fintype.card ι ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)), IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        IsIso (homologyMap n f) ∧ HasDegreeOne n (f.comp f) ∧ RestrictsTo f r := by
  have hD : ConnectedSpace D.carrier := connectedSpace_of_homotopyEquiv c hX
  have h1 : ((c.toFun.comp (r.comp c.invFun)).comp (c.toFun.comp (s.comp c.invFun))).Homotopic
      (.id D.carrier) := by
    have h3 : ((c.toFun.comp r).comp ((c.invFun.comp c.toFun).comp (s.comp c.invFun))).Homotopic
        ((c.toFun.comp r).comp ((ContinuousMap.id X).comp (s.comp c.invFun))) :=
      (Homotopic.refl _).comp (c.left_inv.comp (.refl _))
    have h4 : (c.toFun.comp ((r.comp s).comp c.invFun)).Homotopic
        (c.toFun.comp ((ContinuousMap.id X).comp c.invFun)) :=
      (Homotopic.refl _).comp (hrs.comp (.refl _))
    exact (h3.trans h4).trans c.right_inv
  obtain ⟨M, tM, f, hM, hs, hiso, hdeg, hf⟩ :=
    D.exists_manifold_of_selfDomination h2 hD _ _ h1 hn
  exact ⟨M, tM, f, hM, hs, hiso, hdeg, hf.congr c⟩

/-- **Every self-domination of a finite complex sits inside a self-map of degree `±1` of a closed
manifold.**  Let `X` be a connected space that is homotopy equivalent to a finite simplicial complex
with `v` vertices, and let `r ∘ s` be homotopic to the identity of `X`.  Then in every dimension
`n ≥ 2 v + 2` there are a closed connected orientable smooth manifold `M` that contains `X` as a
retract up to homotopy, and a map `f : M → M` that is an isomorphism on the top homology and is `r`
on `X`. -/
theorem exists_manifold_of_selfDomination {V : Type} [Fintype V] [Nonempty V] (L : FinComplex V)
    (e : X ≃ₕ L.space) (hX : ConnectedSpace X) (r s : C(X, X))
    (hrs : (r.comp s).Homotopic (.id X)) {n : ℕ} (hn : 2 * Fintype.card V + 2 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)), IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        IsIso (homologyMap n f) ∧ HasDegreeOne n (f.comp f) ∧ RestrictsTo f r := by
  obtain ⟨D, ⟨d⟩⟩ := exists_domain V L
  -- one more coordinate, so that there are at least two
  obtain ⟨Q, hQ, -⟩ := exists_cube V Unit D
  have hcard : Fintype.card (V ⊕ Unit) = Fintype.card V + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit]
  have hV : 0 < Fintype.card V := Fintype.card_pos
  exact Q.exists_manifold_of_homotopyEquiv (by omega) ((e.trans d.symm).trans hQ.equiv) hX r s hrs
    (by omega)

/-- **A finite complex that dominates itself by a map that is not a homotopy equivalence gives
closed manifolds with self-maps of degree one that are not homotopy equivalences**, in every
dimension from `2 v + 2` on, where `v` is the number of vertices. -/
theorem exists_degreeOne_of_selfDomination {V : Type} [Fintype V] [Nonempty V] (L : FinComplex V)
    (e : X ≃ₕ L.space) (hX : ConnectedSpace X) (r s : C(X, X))
    (hrs : (r.comp s).Homotopic (.id X)) (hr : ¬ IsHomotopyEquivalence r) {n : ℕ}
    (hn : 2 * Fintype.card V + 2 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)), IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        HasDegreeOne n f ∧ ¬ IsHomotopyEquivalence f := by
  obtain ⟨M, tM, f, hM, hs, -, hdeg, hf⟩ :=
    exists_manifold_of_selfDomination L e hX r s hrs hn
  exact ⟨M, tM, f.comp f, hM, hs, hdeg, hf.not_isHomotopyEquivalence_comp_self hrs hr⟩

end DegreeOneSelfMap.Construction
