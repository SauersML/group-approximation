/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Model
public import QuaternionicCayleyMERigidity.Taut.Frame.Interface

set_option autoImplicit false

/-!
# The barycentre on hyperbolic space, for the proof of Theorem 1

`hypBarycentreExists` is `exists_barycentre` in the words of `Frame/Interface.lean`. The mathematics
is due to G. Besson, G. Courtois and S. Gallot; see `Bary/Statement.lean`.
-/

@[expose] public section

open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut.Bary

variable (K : Type*) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  [MeasurableSpace K] [BorelSpace K] (n : ℕ)

theorem hypBarycentreExists : HypBarycentreExists K n := fun hn hN _ h => by
  obtain ⟨𝓑, h𝓑⟩ := exists_barycentre hn hN h.frame_eq h.β_eq h.ν_eq h.h_eq
  exact ⟨𝓑, fun g μ _ _ => h𝓑 g μ⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Bary
