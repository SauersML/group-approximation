/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.EulerLocalChart
public import K1Injectivity.CharClass.ThomPuncturedRecursion

/-! # Top-punctured acyclicity of a `Fin`-indexed product -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits
open K1Injectivity.Singular

namespace PuncturedAcyclic

/-- **Top-punctured acyclicity transports along a homeomorphism.**  Both halves are
`CohomologyToolkit.homeo`: the first directly, the second after restricting the
homeomorphism to the punctured spaces (`homeomorphCompl`). -/
theorem congr (T : CohomologyToolkit) {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    {d : ℕ} {z : Z} (e : Z ≃ₜ W) (h : PuncturedAcyclic W d (e z)) :
    PuncturedAcyclic Z d z :=
  ⟨h.pos, fun k hk => T.homeo _ _ e k (h.vanish k hk),
    fun k hk => T.homeo _ _ (homeomorphCompl e z) k (h.puncturedVanish k hk)⟩

/-- **Transport with the image of the point named separately.**  The convenient form when
the homeomorphism is a symmetry of the space carrying an arbitrary point to a
distinguished one: `CP d` is homogeneous, so a unitary conjugation carries the zero `z`
to the base point, and top-punctured acyclicity at the base point transports to `z`. -/
theorem congr' (T : CohomologyToolkit) {Z W : Type} [TopologicalSpace Z]
    [TopologicalSpace W] {d : ℕ} {z : Z} {w : W} (e : Z ≃ₜ W) (hw : e z = w)
    (h : PuncturedAcyclic W d w) : PuncturedAcyclic Z d z :=
  congr T e (by rw [hw]; exact h)

end PuncturedAcyclic

end K1Injectivity.CharClass
