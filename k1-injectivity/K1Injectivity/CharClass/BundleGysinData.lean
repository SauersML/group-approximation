/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleGysinPieces
public import K1Injectivity.CharClass.BundleReindex

/-! # Complex vector bundles in the projection model: the sphere bundle of the tautological line -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

/-! ### The sphere bundle of the tautological line -/

section TautSphere

variable {d : ℕ}

theorem rankOneProj_mem_cpSet {u : Fin (d + 1) → ℂ} (hu : u ∈ unitVectors (Fin (d + 1))) :
    rankOneProj u ∈ cpSet d :=
  ⟨(isStarProjection_matrix_iff.mp (isStarProjection_rankOneProj hu)).1,
    (isStarProjection_matrix_iff.mp (isStarProjection_rankOneProj hu)).2,
    trace_rankOneProj hu⟩

theorem sphereCpTaut_mem {u : Fin (d + 1) → ℂ} (hu : u ∈ unitVectors (Fin (d + 1))) :
    ((⟨rankOneProj u, rankOneProj_mem_cpSet hu⟩ : CP d), u) ∈ sphereSet (cpTaut d) :=
  ⟨rankOneProj_mulVec_self hu, hu⟩

/-- **The sphere bundle of the tautological line over `ℂP^d` is the unit sphere
of `ℂ^{d+1}`**, that is, `S^{2d+1}`.  The line is recovered from the vector, so
the second coordinate alone is the homeomorphism. -/
noncomputable def sphereCpTautHomeo (d : ℕ) :
    Sphere (cpTaut d) ≃ₜ ↥(unitVectors (Fin (d + 1))) where
  toFun w := ⟨(w : CP d × (Fin (d + 1) → ℂ)).2, w.2.2⟩
  invFun u := ⟨((⟨rankOneProj (u : Fin (d + 1) → ℂ), rankOneProj_mem_cpSet u.2⟩ : CP d),
    (u : Fin (d + 1) → ℂ)), sphereCpTaut_mem u.2⟩
  left_inv w := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    have hv : (w : CP d × (Fin (d + 1) → ℂ)).2 ≠ 0 :=
      ne_zero_of_eucNormSq_eq_one w.2.2
    have hfix : ((w : CP d × (Fin (d + 1) → ℂ)).1
        : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ (w : CP d × (Fin (d + 1) → ℂ)).2
        = (w : CP d × (Fin (d + 1) → ℂ)).2 := w.2.1
    have hline : lineOf (w : CP d × (Fin (d + 1) → ℂ)).2
        = ((w : CP d × (Fin (d + 1) → ℂ)).1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :=
      lineOf_eq_of_mem_fibre (isStarProjection_taut d _)
        (trace_taut d _) hv hfix
    rw [← hline, lineOf_of_mem_unitVectors w.2.2]
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (((continuous_rankOneProj'.comp continuous_subtypeVal).subtype_mk _).prodMk
      continuous_subtypeVal).subtype_mk _

end TautSphere

end Bundle

end CharClass
end K1Injectivity
