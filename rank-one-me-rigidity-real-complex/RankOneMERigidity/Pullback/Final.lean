/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Approx

/-!
# Pullbacks are dense
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory

namespace RankOneMERigidity.Lib.Taut

open Deform Forms Lib.Pull Lib.Whitney
open scoped ChartAction

variable (K : Type) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] (n : ℕ)

/-- **Step 4**: pullbacks by the natural maps and exact forms are dense. -/
theorem pullbackDensity : PullbackDensity.{0, 0} K n := by
  intro 𝓗 h𝓗 𝓑 h𝓑 Γ hΓ hO Ω mΩ sb act m hc he X hX Φ hm ha hq i k hk2 hk a hac hacl haL haD
  haveI : Countable Γ := Quotient.countable_of_isUniformLattice hΓ
  obtain ⟨c, -⟩ := exists_cover hΓ
  obtain ⟨P, -⟩ := exists_domain h𝓗 𝓑 h𝓑 hΓ hO c
  let S : Setting (K := K) (n := n) Ω :=
    { 𝓗 := 𝓗
      h𝓗 := h𝓗
      𝓑 := 𝓑
      Γ := Γ
      hΓ := hΓ
      c := c
      act := act
      m := m
      hc := hc
      X := X
      hX := hX
      Φ := Φ
      hΦm := hm
      ha := ha
      hΦ := hq
      hact := hypActionStatement K n 𝓗 𝓑 h𝓗 h𝓑 Γ hO
      i := i
      k := k
      hk := hk2
      hdim := hk }
  exact S.approx P a hac hacl haD

end RankOneMERigidity.Lib.Taut
