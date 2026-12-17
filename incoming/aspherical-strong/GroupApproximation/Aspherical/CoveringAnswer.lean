import GroupApproximation.Aspherical.LargeAnswer
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homotopy.Lifting

/-!
# The self-map is not homotopic to a covering

C. Neofytidis, *On a problem of Hopf for circle bundles over aspherical manifolds with hyperbolic fundamental
groups*, arXiv:1712.03582, Problem 1.2: "Is every non-zero degree self-map of a closed oriented aspherical
manifold either a homotopy equivalence or homotopic to a non-trivial covering?"

* `injective_map_of_homotopic_isCoveringMap`: a map that is homotopic to a covering map is injective on the
  fundamental group, at every base point.
* `StrongHopfQuestion`: the question of Neofytidis, for topological manifolds.
* `not_strongHopfQuestion`: the answer is no.  The self-map of `ontoAnswerIn_of_le` has degree one and is not
  injective on the fundamental group, so it is neither a homotopy equivalence nor homotopic to a covering.
-/

namespace GroupApproximation.Aspherical

open CategoryTheory GroupApproximation.HopfDegreeOne

/-- **A map that is homotopic to a covering map is injective on the fundamental group.**  If `F` is the homotopy
from `f` to `g` and `c` is the path of `x` under `F`, then `f(p) c` is homotopic to `c g(p)` for every loop `p` at
`x`.  So `f(p)` decides the class of `g(p)`, and this decides the class of `p`, because `g` is a covering map. -/
theorem injective_map_of_homotopic_isCoveringMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (H : f.Homotopic g) (hg : IsCoveringMap g) (x : X) :
    Function.Injective (FundamentalGroup.map f x) := by
  intro a b hab
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  obtain ⟨F⟩ := H
  have key : ∀ r : Path x x,
      (Path.Homotopic.Quotient.mk (r.map (map_continuous f))).trans
          (Path.Homotopic.Quotient.mk (F.evalAt x))
        = (Path.Homotopic.Quotient.mk (F.evalAt x)).trans
          (Path.Homotopic.Quotient.mk (r.map (map_continuous g))) := fun r ↦ by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    exact Path.Homotopic.map_trans_evalAt F r
  have h1 : Path.Homotopic.Quotient.mk (p.map (map_continuous f))
      = Path.Homotopic.Quotient.mk (q.map (map_continuous f)) := hab
  have h2 := key p
  rw [h1, key q] at h2
  have h3 := congrArg (Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.mk (F.evalAt x)).symm) h2
  rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.refl_trans] at h3
  exact hg.injective_path_homotopic_map x x h3.symm

/-- The question of Neofytidis: is every self-map of non-zero degree of a closed orientable aspherical manifold
either a homotopy equivalence or homotopic to a non-trivial covering?  A covering is non-trivial if it is not
injective, that is, if it has more than one sheet. -/
def StrongHopfQuestion : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M], IsClosedOrientableManifold n M → IsAspherical M →
    ∀ f : C(M, M), homologyMap n f ≠ 0 → IsHomotopyEquivalence f ∨
      ∃ g : C(M, M), f.Homotopic g ∧ IsCoveringMap g ∧ ¬ Function.Injective g

/-- The identity of `H_n(M; ℤ)` is not zero, because this group is isomorphic to `ℤ`. -/
theorem homologyMap_ne_zero_of_hasDegreeOne {n : ℕ} {M : Type} [TopologicalSpace M]
    (hM : IsClosedOrientableManifold n M) {f : C(M, M)} (hf : HasDegreeOne n f) :
    homologyMap n f ≠ 0 := by
  obtain ⟨e⟩ := hM.orientable
  intro h0
  have h1 : 𝟙 (Homology n M) = 0 := Eq.trans (Eq.symm hf) h0
  have h2 : Limits.IsZero (ModuleCat.of ℤ ℤ) :=
    ((Limits.IsZero.iff_id_eq_zero _).2 h1).of_iso e.symm
  have h3 : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero h2
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

/-- **The answer to the question of Neofytidis is no.** -/
theorem not_strongHopfQuestion : ¬ StrongHopfQuestion := by
  obtain ⟨M, _, f, hM, hA, hf, -⟩ := ontoAnswerIn_of_le (le_refl 630)
  obtain ⟨x, hx⟩ := hf.notInjective
  intro q
  rcases q 630 M hM hA f (homologyMap_ne_zero_of_hasDegreeOne hM hf.degree) with h | ⟨g, h, hg, -⟩
  · exact hf.notEquivalence h
  · exact hx (injective_map_of_homotopic_isCoveringMap h hg x)

end GroupApproximation.Aspherical
