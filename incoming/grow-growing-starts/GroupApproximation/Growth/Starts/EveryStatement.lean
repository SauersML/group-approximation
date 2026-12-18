import GroupApproximation.Growth.Frame.Relative
import GroupApproximation.Growth.Law.CornerStatement

/-!
# From corners to every start of linear growth: statement

* `StartsNear c k c₀`: along starts that converge after rescaling, the rule with the parameters `c`
  and `k` and the exclusion process with the parameter `c₀` have nearly the same means of increasing
  test functions at finitely many times.
* `StartsAlong T c k c₀`: the same for parameters `c j` and `k j` that may change with the time
  `T j`.
* `StartsAgree`: the case `c₀ = c`.  Windows of any size, drawn anew at any rate, do not change
  these means.
* `WeightsNear c k c₀` and `WeightsAlong T c k c₀`: the same comparisons for corner starts with a
  weight.

`StartsAlong` is proved in `Every.lean` from `WeightsAlong`, and so `StartsNear` from `WeightsNear`,
both **relative to `HasLimit`** for the exclusion process with the parameter `c₀` alone.  The
convergence of the exclusion process is a theorem of the literature and is not proved here.  The
passage from corners to a given start (`Encloses`) needs no such hypothesis.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped NNReal

namespace GroupApproximation.Growth.Starts

open Law

/-- The unit of height at the time `T`.  Places have the unit `scale T ^ 2`, and `T` itself is
`2 * scale T ^ 3`. -/
noncomputable def scale (T : ℝ) : ℝ :=
  (T / 2) ^ (1 / 3 : ℝ)

/-- The mean of a product of test functions along a process: the functions of the list `l`, the
first of them at the time `s * ρ ^ 3`, and `Ψ` at the end. -/
noncomputable def pathMean {Ω S : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → Front)
    (y : S → ℝ) (ρ s : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ) : ℝ :=
  ∫ ω, lineChain X (s * ρ ^ 3) (onFronts (place y ρ) ρ s l) (atEnd (place y ρ) ρ s l Ψ) ω ∂P

/-- **A weight in the start**, for the rule with the parameters `c` and `k` and the exclusion
process with the parameter `c₀`.  This is `Law.WeightsAgree` with `c₀` in the place of `c` on one
side. -/
def WeightsNear (c k c₀ : ℝ) : Prop :=
  ∀ (m : ℕ) (a b τ : ℝ) ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ) (f : (S → ℝ) → ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ), a ≠ b → (∃ L : ℝ≥0, LipschitzWith L f) →
    HasCompactSupport f → 0 < τ → (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → Law.IsTest Ψ →
    Small fun ρ N ↦ ∑' h, boxWeight N (a / ρ) (b / ρ) h * (onFront (place y ρ) ρ 0 f h *
      ((grow N m (a / ρ) (b / ρ) c k).semi (τ * ρ ^ 3)
          (chain (grow N m (a / ρ) (b / ρ) c k) (onFronts (place y ρ) ρ τ l)
            (atEnd (place y ρ) ρ τ l Ψ)) h -
        (grow N m (a / ρ) (b / ρ) c₀ 0).semi (τ * ρ ^ 3)
          (chain (grow N m (a / ρ) (b / ρ) c₀ 0) (onFronts (place y ρ) ρ τ l)
            (atEnd (place y ρ) ρ τ l Ψ)) h))

/-- **A weight in the start, along the times `T j`**, for parameters `c j` and `k j` that may change
with the time.  This is `WeightsNear` at the scales of these times only. -/
def WeightsAlong (T c k : ℕ → ℝ) (c₀ : ℝ) : Prop :=
  ∀ (m : ℕ) (a b τ : ℝ) ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ) (f : (S → ℝ) → ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ), a ≠ b → (∃ L : ℝ≥0, LipschitzWith L f) →
    HasCompactSupport f → 0 < τ → (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → Law.IsTest Ψ →
    ∀ ε > 0, ∀ᶠ j in atTop, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      |∑' h, boxWeight N (a / scale (T j)) (b / scale (T j)) h *
        (onFront (place y (scale (T j))) (scale (T j)) 0 f h *
          ((grow N m (a / scale (T j)) (b / scale (T j)) (c j) (k j)).semi (τ * scale (T j) ^ 3)
              (chain (grow N m (a / scale (T j)) (b / scale (T j)) (c j) (k j))
                (onFronts (place y (scale (T j))) (scale (T j)) τ l)
                (atEnd (place y (scale (T j))) (scale (T j)) τ l Ψ)) h -
            (grow N m (a / scale (T j)) (b / scale (T j)) c₀ 0).semi (τ * scale (T j) ^ 3)
              (chain (grow N m (a / scale (T j)) (b / scale (T j)) c₀ 0)
                (onFronts (place y (scale (T j))) (scale (T j)) τ l)
                (atEnd (place y (scale (T j))) (scale (T j)) τ l Ψ)) h))| ≤ ε * scale (T j)

/-- **Every start, against one exclusion process.**  Let the starts `h j`, rescaled with the times
`T j → ∞`, converge to a continuous function, with linear growth.  Let `X j` grow from `h j` with
the parameters `c` and `k`, and `X' j` from the same start with `c₀` and without window moves.  Then
the means of increasing test functions at finitely many times have the same limit. -/
def StartsNear (c k c₀ : ℝ) : Prop :=
  ∀ (m : ℕ) (f : C(ℝ, ℝ)) (T : ℕ → ℝ) (h : ℕ → Front), StartsConverge T h f →
    ∀ ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ) (τ : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ))
      (Ψ : (S → ℝ) → ℝ), 0 < τ → (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → Law.IsTest Ψ →
      ∀ (Ω Ω' : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ω j)) (_ : ∀ j, MeasurableSpace (Ω' j))
        (P : ∀ j, Measure (Ω j)) (P' : ∀ j, Measure (Ω' j)) (X : ∀ j, ℝ≥0 → Ω j → Front)
        (X' : ∀ j, ℝ≥0 → Ω' j → Front), (∀ j, GrowsFrom (P j) m c k (h j) (X j)) →
        (∀ j, GrowsFrom (P' j) m c₀ 0 (h j) (X' j)) →
        Tendsto (fun j ↦ pathMean (P j) (X j) y (scale (T j)) τ l Ψ -
          pathMean (P' j) (X' j) y (scale (T j)) τ l Ψ) atTop (𝓝 0)

/-- **Every start, for parameters that may change with the time.**  This is `StartsNear` along the
times `T j`, with the parameters `c j` and `k j` for the process `X j`. -/
def StartsAlong (T c k : ℕ → ℝ) (c₀ : ℝ) : Prop :=
  ∀ (m : ℕ) (f : C(ℝ, ℝ)) (h : ℕ → Front), StartsConverge T h f →
    ∀ ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ) (τ : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ))
      (Ψ : (S → ℝ) → ℝ), 0 < τ → (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → Law.IsTest Ψ →
      ∀ (Ω Ω' : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ω j)) (_ : ∀ j, MeasurableSpace (Ω' j))
        (P : ∀ j, Measure (Ω j)) (P' : ∀ j, Measure (Ω' j)) (X : ∀ j, ℝ≥0 → Ω j → Front)
        (X' : ∀ j, ℝ≥0 → Ω' j → Front), (∀ j, GrowsFrom (P j) m (c j) (k j) (h j) (X j)) →
        (∀ j, GrowsFrom (P' j) m c₀ 0 (h j) (X' j)) →
        Tendsto (fun j ↦ pathMean (P j) (X j) y (scale (T j)) τ l Ψ -
          pathMean (P' j) (X' j) y (scale (T j)) τ l Ψ) atTop (𝓝 0)

/-- **Every start**, the case `c₀ = c` of `StartsNear`.  Let the starts `h j`, rescaled with the
times `T j → ∞`, converge to a continuous function, with linear growth.  Let `X j` grow from `h j`
with window moves at rate `k`, and `X' j` from the same start without them.  Then the means of
increasing test functions at finitely many times have the same limit. -/
def StartsAgree : Prop :=
  ∀ (m : ℕ) (c k : ℝ), 0 ≤ c → 0 ≤ k → ∀ (f : C(ℝ, ℝ)) (T : ℕ → ℝ) (h : ℕ → Front),
    StartsConverge T h f → ∀ ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ) (τ : ℝ)
      (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ), 0 < τ →
      (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → Law.IsTest Ψ →
      ∀ (Ω Ω' : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ω j)) (_ : ∀ j, MeasurableSpace (Ω' j))
        (P : ∀ j, Measure (Ω j)) (P' : ∀ j, Measure (Ω' j)) (X : ∀ j, ℝ≥0 → Ω j → Front)
        (X' : ∀ j, ℝ≥0 → Ω' j → Front), (∀ j, GrowsFrom (P j) m c k (h j) (X j)) →
        (∀ j, GrowsFrom (P' j) m c 0 (h j) (X' j)) →
        Tendsto (fun j ↦ pathMean (P j) (X j) y (scale (T j)) τ l Ψ -
          pathMean (P' j) (X' j) y (scale (T j)) τ l Ψ) atTop (𝓝 0)

end GroupApproximation.Growth.Starts
