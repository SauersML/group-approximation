/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Challenge
public import ProximityRoutesKPZ.Poisson
public import ProximityRoutesKPZ.Chains
public import ProximityRoutesKPZ.Independence
public import ProximityRoutesKPZ.Planarity
public import ProximityRoutesKPZ.Peierls
public import ProximityRoutesKPZ.Forest
public import ProximityRoutesKPZ.Blocks
public import ProximityRoutesKPZ.Assembly
public import ProximityRoutesKPZ.LinearBound
public import ProximityRoutesKPZ.Moments
public import ProximityRoutesKPZ.Rate
public import ProximityRoutesKPZ.MuGtOne
public import ProximityRoutesKPZ.SmallBall
public import ProximityRoutesKPZ.Winding
public import ProximityRoutesKPZ.Good
public import ProximityRoutesKPZ.GoodProb
public import ProximityRoutesKPZ.Fence
public import ProximityRoutesKPZ.FenceWalk
public import ProximityRoutesKPZ.Cells
public import ProximityRoutesKPZ.Irregular
public import ProximityRoutesKPZ.CutMap
public import ProximityRoutesKPZ.IrregularProb
public import ProximityRoutesKPZ.CutFence
public import ProximityRoutesKPZ.CutWay
public import ProximityRoutesKPZ.Connections
public import ProximityRoutesKPZ.Reroute
public import ProximityRoutesKPZ.Contacts
public import ProximityRoutesKPZ.CutMeas
public import ProximityRoutesKPZ.ContactMeas
public import ProximityRoutesKPZ.Mix
public import ProximityRoutesKPZ.Erase
public import ProximityRoutesKPZ.Relabel
public import ProximityRoutesKPZ.Tiles
public import ProximityRoutesKPZ.Shift

/-!
# What is proved so far

`PoissonProcessExists` of the file `Challenge` is proved. `KPZStatement` is not yet proved.
`kpz_of_openBounds` derives it from `OpenBounds`, the bounds on length and straying which remain to
be proved; see `PROGRESS.md`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace ProximityRoutesKPZ

universe u

/-- A Poisson point process of rate `1` in the plane exists. -/
theorem exists_poissonProcess : PoissonProcessExists :=
  ⟨PoissonConstruction.Config, inferInstance, PoissonConstruction.configLaw, inferInstance,
    PoissonConstruction.points, PoissonConstruction.isPoisson⟩

/-- **Open.** The two bounds on the length of routes of order `r ^ (1/3)`, as in `ExponentsHold`. -/
def LengthOrder {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ)
    (E : Set ℂ → ℂ → ℂ → Prop) (V s t : ℝ → Ω → Set ℂ) : Prop :=
  ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ r ≥ r₀,
    let D : Ω → ℝ := fun a => routeDist E (V r a) (s r a) (t r a)
    MemLp D 2 P ∧
      c * r ^ (1 / 3 : ℝ) ≤ Real.sqrt (ProbabilityTheory.variance D P) ∧
      Real.sqrt (ProbabilityTheory.variance D P) ≤ C * r ^ (1 / 3 : ℝ) ∧
      |(∫ a, D a ∂P) - μ * r| ≤ C * r ^ (1 / 3 : ℝ)

/-- **Open.** With high probability no shortest route strays much less or much more than
`r ^ (2/3)`. That a shortest route exists is proved. -/
def WanderingOrder {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set ℂ → ℂ → ℂ → Prop) (V s t : ℝ → Ω → Set ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ r ≥ r₀,
    P {a | ∃ l, Connects E (V r a) (s r a) (t r a) l ∧
        pathLength l = routeDist E (V r a) (s r a) (t r a) ∧
        ¬ (c * r ^ (2 / 3 : ℝ) ≤ wandering l ∧ wandering l ≤ C * r ^ (2 / 3 : ℝ))}
      ≤ ENNReal.ofReal ε

lemma exponentsHold_of {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℝ}
    {E : Set ℂ → ℂ → ℂ → Prop} {V s t : ℝ → Ω → Set ℂ} (hl : LengthOrder P μ E V s t)
    (hw : WanderingOrder P E V s t)
    (hex : ∀ᵐ a ∂P, ∀ r, ∃ l, Connects E (V r a) (s r a) (t r a) l ∧
      pathLength l = routeDist E (V r a) (s r a) (t r a)) :
    ExponentsHold P μ E V s t := by
  refine ⟨hl, fun ε hε => ?_⟩
  obtain ⟨c, C, r₀, hc, hC, h⟩ := hw ε hε
  refine ⟨c, C, r₀, hc, hC, fun r hr => le_trans (measure_mono_ae ?_) (h r hr)⟩
  filter_upwards [hex] with a ha hbad
  by_contra hno
  refine hbad ⟨ha r, fun l hl hlen => ?_⟩
  by_contra hb
  exact hno ⟨l, hl, hlen, hb⟩

/-- **Open.** The bounds for the length between the nearest points which remain once the second
moment is known (`Linear.exists_moment_bound`). -/
def LengthBounds {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ)
    (E : Set ℂ → ℂ → ℂ → Prop) (ω : Ω → Set ℂ) : Prop :=
  ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ r ≥ r₀,
    let D : Ω → ℝ := fun a => routeDist E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ))
    c * r ^ (1 / 3 : ℝ) ≤ Real.sqrt (ProbabilityTheory.variance D P) ∧
      Real.sqrt (ProbabilityTheory.variance D P) ≤ C * r ^ (1 / 3 : ℝ) ∧
      |(∫ a, D a ∂P) - μ * r| ≤ C * r ^ (1 / 3 : ℝ)

/-- The second moment is proved, so only the bounds are needed. -/
theorem lengthOrder_of_bounds {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ω : Ω → Set ℂ} (hω : IsPoissonProcess P ω)
    {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) {μ : ℝ} (h : LengthBounds P μ E ω) :
    LengthOrder P μ E (fun _ a => ω a) (fun _ a => nearest (ω a) 0)
      (fun r a => nearest (ω a) (r : ℂ)) := by
  obtain ⟨c, C, r₀, hc, hC, h⟩ := h
  obtain ⟨_, _, hm⟩ := Linear.exists_moment_bound
  refine ⟨c, C, max r₀ 1, hc, hC, fun r hr => ?_⟩
  exact ⟨(hm Ω P ω hω E hE r (le_trans (le_max_right _ _) hr)).1,
    h r (le_trans (le_max_left _ _) hr)⟩

/-- **Open.** What is left of `KPZStatement`: the bounds, for the rate `μ > 1` whose existence is
proved (`Fast.exists_mu`). -/
def OpenBounds : Prop :=
  ∀ E : Set ℂ → ℂ → ℂ → Prop, IsNetworkRule E → ∀ μ : ℝ, 1 < μ →
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Filter.Tendsto (fun r => Rate.f P ω E r / r) Filter.atTop (nhds μ)) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
      (LengthBounds P μ E ω ∧
        WanderingOrder P E (fun _ a => ω a) (fun _ a => nearest (ω a) 0)
          (fun r a => nearest (ω a) (r : ℂ))) ∧
      (LengthOrder P μ E (fun r a => ω a ∪ {0, (r : ℂ)}) (fun _ _ => {0})
          (fun r _ => {(r : ℂ)}) ∧
        WanderingOrder P E (fun r a => ω a ∪ {0, (r : ℂ)}) (fun _ _ => {0})
          (fun r _ => {(r : ℂ)}))

/-- The statement follows from the open bounds. -/
theorem kpz_of_openBounds (H : OpenBounds.{u}) : KPZStatement.{u} := by
  intro E hE
  obtain ⟨μ, hμ, hrate⟩ := Fast.exists_mu.{u} E hE
  refine ⟨μ, hμ, fun Ω _ P _ ω hω => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ :=
    H E hE μ hμ (fun Ω _ P _ ω hω => (hrate Ω P ω hω).1) Ω P ω hω
  refine ⟨exponentsHold_of (lengthOrder_of_bounds hω hE h1) h2 ?_, exponentsHold_of h3 h4 ?_⟩
  · filter_upwards [hω.ae_exists_shortest hE, hω.ae_nearest] with a ha hn r
    have := ha ∅ Set.finite_empty (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) (hn 0).2
      (fun x hx => Or.inl hx.1) (fun x hx => Or.inl hx.1) (hn 0).1 (hn r).1
    rwa [Set.union_empty] at this
  · filter_upwards [hω.ae_exists_shortest hE] with a ha r
    exact ha {0, (r : ℂ)} (Set.toFinite _) {0} {(r : ℂ)} (Set.finite_singleton _)
      (by simp) (by simp) (Set.singleton_nonempty _) (Set.singleton_nonempty _)

end ProximityRoutesKPZ
