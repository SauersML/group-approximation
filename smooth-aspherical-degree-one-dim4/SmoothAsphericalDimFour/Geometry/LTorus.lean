module

public import SmoothAsphericalDimFour.Geometry.LIso
public import SmoothAsphericalDimFour.Aspherical.TorusInduction

/-!
# The space of tori of `L` is aspherical (`lem:Y`)

The graph of `L` has a universal voltage (`LIso.lean`), so the space of tori over it is aspherical and
its fundamental group is the semidirect product of the right angled Artin group of the universal cover
of `L` with the group of `L`.
-/

@[expose] public section

namespace SmoothAsphericalDimFour.Aspherical.LData

open Planes

/-- **The space of tori over `L`**: there is a voltage on the graph of `L` for which the transport of
the space of tori is full and faithful, and the space is aspherical. -/
theorem exists_torus (D : Geometry.PlaneData ((Fin 4 → ℝ) × ℂ) VertL)
    (hD : ∀ S, D.Simp S ↔ SqSimp centresL (S.map (Function.Embedding.subtype _))) :
    ∃ γ : Voltage D.graph G3, (γ.torusAtlas Set.univ).transport.Full ∧
      (γ.torusAtlas Set.univ).transport.Faithful ∧ IsAsph (XX D.graph Set.univ) := by
  obtain ⟨γ, u⟩ := exists_voltage D hD
  exact ⟨γ, γ.torus_main u.full u.faithful u.asph⟩

end SmoothAsphericalDimFour.Aspherical.LData
