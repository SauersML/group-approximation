/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Boxes
public import KExclusionFlux.KExclusion.Price.Defs

/-!
# Heights are least prices: statement

This file contains two definitions only.  Nothing is proved here.

A height of K-exclusion after `n` units of time is a least price.  Follow the rule back in time from
the place `x`: at every ring of the place where one is, one either waits and pays one, or goes to a
neighbour.  In heights that are tilted by the slope `p` a step to the right costs `K - p` and a step
to the left costs `p`.  At the beginning one pays the height of the start.  So the height at `x` is

`⨅ y, g y + p * (x - y) + price (K - p) p univ ω 0 n y x`,

if `g` is the start (`heightAt`).

`HeightsArePrices K p` says that this has the right law: for every admissible start the mean of a
function of the height at one place, for the rule in the box from `-m` to `m`, tends to the mean of
this function of the least price when `m` goes to infinity.

The description of the heights by least prices is due to T. Seppäläinen, Ann. Probab. 27 (1999),
361-415.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings

/-- The height at the place `x` after `n` units of time, for the start `g`, read off the clocks as a
least price. -/
noncomputable def heightAt (K p : ℝ) (g : ℤ → ℝ) (ω : Blocks) (n : ℕ) (x : ℤ) : ℝ :=
  ⨅ y : ℤ, g y + p * ((x : ℝ) - y) + price (K - p) p Set.univ ω 0 n y x

/-- **Heights are least prices:** in large boxes the height at one place has nearly the law of
`heightAt`, tested with continuous functions that grow at most exponentially. -/
def HeightsArePrices (K p : ℝ) : Prop :=
  ∀ g : ℤ → ℝ, Admissible K g → ∀ (n : ℕ) (x : ℤ) (G : ℝ → ℝ), Continuous G →
    (∃ c C : ℝ, ∀ r, |G r| ≤ C * Real.exp (c * |r|)) →
      Tendsto (fun m : ℕ ↦ (box K (wide m)).semi n (fun h ↦ G (h x)) g) atTop
        (𝓝 (∫ ω, G (heightAt K p g ω n x) ∂blockLaw))

end KExclusionFlux.KExclusion.Price
