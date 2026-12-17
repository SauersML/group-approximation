/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.LargeAnswer

/-!
# The self-map is not homotopic to a covering

`injective_map_of_homotopic_isCoveringMap`: a map that is homotopic to a covering map is injective on the
fundamental group, at every base point.  The self-map of `LargeAnswer.lean` is not injective there, so it is
not homotopic to a covering map.

C. Neofytidis asks (arXiv:1712.03582, Problem 1.2) whether every self-map of non-zero degree of a closed
oriented aspherical manifold is a homotopy equivalence or homotopic to a non-trivial covering.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

/-- **A map that is homotopic to a covering map is injective on the fundamental group.**  If `F` is the homotopy
from `f` to `g` and `c` is the path of `x` under `F`, then `f(p) c` is homotopic to `c g(p)` for every loop `p` at
`x`.  So `f(p)` decides the class of `g(p)`, and this decides the class of `p`, because `g` is a covering map. -/
theorem injective_map_of_homotopic_isCoveringMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (H : f.Homotopic g) (hg : IsCoveringMap g) (x : X) :
    Function.Injective (FundamentalGroup.map f x) := by
  intro a b hab
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  obtain ⟨F⟩ := H
  have key : ∀ r : Path x x,
      (Path.Homotopic.Quotient.mk (r.map (map_continuous f))).trans
          (Path.Homotopic.Quotient.mk (F.evalAt x))
        = (Path.Homotopic.Quotient.mk (F.evalAt x)).trans
          (Path.Homotopic.Quotient.mk (r.map (map_continuous g))) := fun r ↦ by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    exact Path.Homotopic.map_trans_evalAt F r
  have h0 : a.toPath.map f = b.toPath.map f := congrArg FundamentalGroup.toPath hab
  rw [← hp, ← hq] at h0
  have h1 : Path.Homotopic.Quotient.mk (p.map (map_continuous f))
      = Path.Homotopic.Quotient.mk (q.map (map_continuous f)) := h0
  have h2 := key p
  rw [h1, key q] at h2
  have h3 := congrArg (Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.mk (F.evalAt x)).symm) h2
  rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.refl_trans] at h3
  have h4 : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q :=
    hg.injective_path_homotopic_map x x h3.symm
  exact congrArg FundamentalGroup.fromPath (hp.symm.trans (h4.trans hq))

end AsphericalHopfQuestion.Aspherical
