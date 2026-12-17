import EndlessLoops.Mesh.Defs
import ElboimSly.Frozen.Defs.FinZeroEvent
import ElboimSly.Frozen.Defs.InfEvent
import ElboimSly.Frozen.Defs.IsPoissonPointProcess

/-!
# What the pieces prove

`MeshBound` is the estimate in the cube. It is NOT proved in this package: it is the one hypothesis
of the main theorem. `CoinLaw` and `DirectedClocks` are about the law of the clocks, `LinesOnTheMesh`
is about one fixed configuration of clocks. `FiniteCycleBound` follows from these four, and
`InfiniteCycles` from it by the zero-one law.
-/

namespace EndlessLoops

open MeasureTheory Filter
open scoped ENNReal

universe u

/-- The estimate in the cube, on a fine mesh: with a probability bounded away from one the line of the
origin leaves the inner cube, for all large `β`, in every cube. This is the hypothesis of the main
theorem and is not proved here. -/
def MeshBound (d : ℕ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ n : ℕ, ∀ᶠ k : ℕ in atTop,
    open scoped Classical in
    ∑ c : Tick d n k → Bool, (if Inside d n k c then coinWeight d n β k c else 0) ≤ p

/-- The coins are independent with probability `ringProb β k`. -/
def CoinLaw (d : ℕ) : Prop :=
  ∀ (β : ℝ) [Fact (0 < β)] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure (Bool × ElboimSly.RingSpace (d+1) β)),
    ElboimSly.IsPoissonPointProcess M (directedIntensity d β) P →
      ∀ (n k : ℕ) (c : Tick d n k → Bool),
        MeasurableSet {ω | coins d n k β (M ω) = c} ∧
        P {ω | coins d n k β (M ω) = c} = ENNReal.ofReal (coinWeight d n β k c)

/-- Clocks with directions exist, and without their directions they are the clocks of the stirring. -/
def DirectedClocks (d : ℕ) : Prop :=
  ∀ (β : ℝ) [Fact (0 < β)], ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (M : Ω → Measure (Bool × ElboimSly.RingSpace (d+1) β)),
    ElboimSly.IsPoissonPointProcess M (directedIntensity d β) P ∧
      ElboimSly.IsPoissonPointProcess (fun ω => (M ω).map Prod.snd)
        (ElboimSly.ringIntensity (d+1) β) P ∧
      ∀ᵐ ω ∂P, ∀ (n k : ℕ) (t : Tick d n k), ∃ i : ℕ, M ω (tickSet d n k β t) = i

/-- If the origin lies on a finite cycle of the stirring, then its line stays inside every large cube on
every mesh that is fine enough for this cube. The numbers of rings with a given direction have to be
whole numbers, so that exactly one of the two directions shows a ring. -/
def LinesOnTheMesh (d : ℕ) : Prop :=
  ∀ (β : ℝ) [Fact (0 < β)] (m : Measure (Bool × ElboimSly.RingSpace (d+1) β)),
    m.map Prod.snd ∈ ElboimSly.finZeroEvent (d+1) β →
    (∀ (n k : ℕ) (t : Tick d n k), ∃ i : ℕ, m (tickSet d n k β t) = i) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ᶠ k : ℕ in atTop, Inside d n k (coins d n k β m)

/-- The cycle of the origin is finite with probability at most `p < 1`. -/
def FiniteCycleBound (d : ℕ) : Prop :=
  ∃ p : ℝ, p < 1 ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ [Fact (0 < β)],
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (N : Ω → Measure (ElboimSly.RingSpace (d+1) β)),
      ElboimSly.IsPoissonPointProcess N (ElboimSly.ringIntensity (d+1) β) P →
        P {ω | N ω ∈ ElboimSly.finZeroEvent (d+1) β} ≤ ENNReal.ofReal p

/-- Almost surely the stirring has an infinite cycle: the conclusion of Theorem 1 of Elboim and Sly,
word for word as in `ElboimSly.root_R2`. Every edge rings at rate one. Unlike the statements above, this
one is about the dimension `d` and not `d+1`. -/
def InfiniteCycles (d : ℕ) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ [Fact (0 < β)],
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (N : Ω → Measure (ElboimSly.RingSpace d β)),
      ElboimSly.IsPoissonPointProcess N (ElboimSly.ringIntensity d β) P →
        ∀ᵐ ω ∂P, N ω ∈ ElboimSly.infEvent d β

end EndlessLoops
