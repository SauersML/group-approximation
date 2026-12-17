/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Main

/-!
# Light Steiner spanners: the theorem

The statement of `LightRoadNetworks/Challenge.lean`, proved. The proof is put together in `LightRoadNetworks/Main.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace LightRoadNetworks

/-- **Light Steiner spanners.** For each dimension `d ≥ 3` there is a constant `C`, depending on `d` only, such that for every
`0 < ε ≤ 1 / 2` each finite set `P` of points in `ℝ ^ d` has a Steiner spanner with stretch `1 + ε` whose total length is at
most `C * ε ^ (-d / 2)` times the length of a shortest spanning tree of `P`. -/
theorem exists_light_steinerSpanner (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ S : Finset (Sym2 (EuclideanSpace ℝ (Fin d))), IsSteinerSpanner P S ε ∧
        ∑ e ∈ S, edgeLength e ≤ C * ε ^ (-(d : ℝ) / 2) * mstLength P :=
  lightNetworks d hd

end LightRoadNetworks
