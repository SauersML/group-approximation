/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Escape
public import LochNessFiniteQuotients.Twist.Bands

/-!
# The rings of the proof

`exists_rings`: there are levels `n 0 < n 1 < ...` and compact sets `B 0, B 1, ...` of the surface,
pairwise disjoint and locally finite, such that `B k` contains the circle of level `n k`, and twists
about this circle and about the bridge of the same level that are the identity outside `B k`. By
`circle_crosses_bridge` the bridge crosses the circle.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.HalfPlane

open PingPong Set Filter

/-- **The rings.** -/
theorem exists_rings : ∃ (n : ℕ → ℕ) (B : ℕ → Set Surface), StrictMono n ∧
    (∀ k, IsCompact (B k)) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧ LocallyFinite B ∧
      ∀ k, ∃ hn : 1 ≤ n k, (∀ z ∈ PingPong.arc (n k) 0, (puncturedCover z).1 ∈ B k) ∧
        HasTwist puncturedCover (circleLine (n k) hn) (B k) ∧
          HasTwist puncturedCover (bridgeLine (n k) hn) (B k) := by
  obtain ⟨n, B, h1, h2, h3, h4, h5⟩ := exists_disjoint_bands (X := Surface)
    (Q := fun n B => ∃ hn : 1 ≤ n, (∀ z ∈ PingPong.arc n 0, (puncturedCover z).1 ∈ B) ∧
      HasTwist puncturedCover (circleLine n hn) B ∧ HasTwist puncturedCover (bridgeLine n hn) B)
    (fun K hK => by
      filter_upwards [circle_escapes hK, bridge_escapes hK, eventually_ge_atTop 1] with n c b hn
      obtain ⟨B, b1, b2, b3, b4⟩ := exists_twist_off isQuotientCoveringMap_punctured
        (circleLine n hn) hK fun z hz => c z ((circleLine_zero hn z).1 hz)
      obtain ⟨B', c1, c2, -, c4⟩ := exists_twist_off isQuotientCoveringMap_punctured
        (bridgeLine n hn) hK fun z hz => b z ((bridgeLine_zero hn z).1 hz)
      exact ⟨B ∪ B', b1.union c1, disjoint_union_left.2 ⟨b2, c2⟩, hn,
        fun z hz => Or.inl (b3 z ((circleLine_zero hn z).2 hz)), b4.mono subset_union_left,
        c4.mono subset_union_right⟩)
  exact ⟨n, B, h1, h2, h4, h5, h3⟩

end LochNessFiniteQuotients.HalfPlane
