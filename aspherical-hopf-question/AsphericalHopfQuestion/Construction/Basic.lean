/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Shared definitions of the proof

* `KillsLoop f`: some loop that is not nullhomotopic becomes nullhomotopic under `f`.  This takes
  the place of "not injective on the fundamental group": it needs no base point and does not change
  under homotopies.
* `FinComplex V`: a finite simplicial complex with vertex set `V`, and `FinComplex.space`, its
  realization in `V → ℝ`, normalized by `max x = 1`.
* `Domain ι`: a compact domain `{H ≤ 0}` in `ι → ℝ` with the few properties of `H` that the proof
  uses.  `Domain.double` is the double; `D.IsCube Q` says that `Q` is the product of `D` with a
  cube.
* `PresData`: the letters and the relators of a finite presentation.  A relator may be empty; its
  disc is then a sphere.
-/

@[expose] public section

namespace AsphericalHopfQuestion.Construction

open Topology ContinuousMap

section KillsLoop

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Some loop that is not nullhomotopic becomes nullhomotopic under `f`. -/
def KillsLoop (f : C(X, Y)) : Prop :=
  ∃ g : C(Circle, X), ¬ g.Nullhomotopic ∧ (f.comp g).Nullhomotopic

theorem nullhomotopic_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (hg : g.Nullhomotopic) :
    f.Nullhomotopic := by
  obtain ⟨y, hy⟩ := hg
  exact ⟨y, h.trans hy⟩

/-- What `f` kills, `g ∘ f` kills. -/
theorem KillsLoop.comp_left {f : C(X, Y)} (hf : KillsLoop f) (g : C(Y, Z)) :
    KillsLoop (g.comp f) := by
  obtain ⟨c, hc, hfc⟩ := hf
  exact ⟨c, hc, hfc.comp_right g⟩

/-- A map that kills a loop has no left inverse up to homotopy. -/
theorem KillsLoop.not_leftInverse {f : C(X, Y)} (hf : KillsLoop f) (g : C(Y, X)) :
    ¬ (g.comp f).Homotopic (.id X) := by
  intro h
  obtain ⟨c, hc, hfc⟩ := hf
  exact hc (nullhomotopic_of_homotopic (h.symm.comp (.refl c)) (hfc.comp_right g))

end KillsLoop

/-- A compact domain `{H ≤ 0}` in `ι → ℝ`.

* `dir` is a Lipschitz field of directions along which `H` grows with speed one, as long as its
  value stays between `-c` and `c`.  It gives collars and retractions.
* `H_add_dir_le` is the same for an upper bound of `H`.  The product with a cube needs it.
* `shift` says more near one point `x₀`: the direction at any point near `x₀` serves for all points
  near `x₀`.  It gives the charts of the double and its smooth structure.
* `boxes` says that the sets `{H ≤ a}` for small `a` are unions of `num` closed boxes.  It gives the
  homology. -/
structure Domain (ι : Type) [Fintype ι] where
  H : C(ι → ℝ, ℝ)
  c : ℝ
  c_pos : 0 < c
  c_lt_one : c < 1
  isCompact_le : IsCompact {x | H x ≤ c}
  dir : C(ι → ℝ, ι → ℝ)
  dir_lipschitz : ∃ K, LipschitzWith K dir
  H_add_dir_le : ∀ x u s, |u| ≤ c → |u + s| ≤ c → H x ≤ u → H (x + s • dir x) ≤ u + s
  H_add_dir : ∀ x s, |H x| ≤ c → |H x + s| ≤ c → H (x + s • dir x) = H x + s
  shift : ∀ x₀, |H x₀| < c → ∀ᶠ q : (ι → ℝ) × (ι → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
    H (q.2.1 + q.2.2 • dir q.1) = H q.2.1 + q.2.2
  num : ℕ
  boxes : ∀ a, |a| ≤ c → ∃ l u : Fin num → ι → ℝ, {x | H x ≤ a} = ⋃ j, Set.Icc (l j) (u j)

namespace Domain

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The double of the domain, as the hypersurface `max (H z) (|y| - 1) = 0`: a top `y = 1`, a bottom
`y = -1`, and the side `{H = 0} × [-1, 1]`. -/
def double (D : Domain ι) : Set ((ι → ℝ) × ℝ) := {p | max (D.H p.1) (|p.2| - 1) = 0}

end Domain

attribute [instance] PresData.fintypeS PresData.fintypeR

namespace PresData

end PresData

end AsphericalHopfQuestion.Construction
