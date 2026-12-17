/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Classes
public import LochNessFiniteQuotients.SurfaceGroup.Genus

/-!
# Different classes of circles of the same level cross

`exists_crosses`: let `n ≥ 1`, let `h` be a homeomorphism of the surface that fixes the point
`(0, 0)` and moves the class of the `n`-th circle, and let `φ` be the automorphism of a lift of `h`.
Then some conjugate of the image of `circleGen n` under `φ` crosses the line of the `n`-th circle.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.HalfPlane

open PingPong

theorem exists_crosses {Γ : Subgroup (Surface ≃ₜ Surface)} {n : ℕ} (hn : 1 ≤ n)
    {h : fixing Γ basePoint}
    (hh : h ∉ classGroup Γ (circleGen n)) {k : Plane ≃ₜ Plane} {φ : MulAut surfaceGroup}
    (H : IsLift (toHomeo h) k φ) :
    ∃ g : surfaceGroup, (circleLine n hn).Crosses (g * φ (circleGen n) * g⁻¹) := by
  by_contra hne
  obtain ⟨k', φ', H', hu⟩ := exists_isLift (toHomeo_fix h)
  obtain ⟨g₀, e⟩ := H.unique H'
  have hc : ∀ g : surfaceGroup, ¬ (circleLine n hn).Crosses (g * φ' (circleGen n) * g⁻¹) := by
    intro g hg
    refine hne ⟨g * g₀, ?_⟩
    have e1 : φ' (circleGen n) = g₀ * φ (circleGen n) * g₀⁻¹ := by
      rw [e]
      rfl
    have e2 : g * g₀ * φ (circleGen n) * (g * g₀)⁻¹ = g * φ' (circleGen n) * g⁻¹ := by
      rw [e1]
      group
    rwa [e2]
  obtain ⟨g, hg⟩ := exists_conj_eq hn k' φ' H'.map_smul hu hc
  exact hh (mem_classGroup_of_zpowers H' hg)

end LochNessFiniteQuotients.HalfPlane
