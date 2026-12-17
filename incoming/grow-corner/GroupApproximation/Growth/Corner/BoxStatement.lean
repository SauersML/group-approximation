import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import GroupApproximation.Growth.Frame.Statement

/-!
# Corners in a box: statements

The model is the box of `Frame/Defs.lean`.  Its weights `boxWeight N a b` are multiplied by
`exp (cornerRate a b * t)` under the growth rule.  For `a ≠ b` a function that is `0` far below, or
`1` far above, has a finite mass on one side.  This pays for the energy in the squeeze.

* `CornerMeanOne`: the corner with height `0` at the site `0` is a probability.
* `BoxTail`: the mass of the fronts that are high at a site, for `b < a`, and of those that are low
  there, for `a < b`.
* `TestMass`: on the scale of growth, the mass of a test function centred at half the time, on the
  side where it is finite (`side`), is at most a constant times the unit of height.
* `EndValues`: so is the variance at the end of each interval of time, forwards and backwards.  It
  is what the energy costs in the squeeze for corners.
-/

set_option autoImplicit false

open scoped ENNReal

namespace GroupApproximation.Growth

/-- The corner is a probability. -/
def CornerMeanOne : Prop :=
  ∀ (N : ℕ) (a b : ℝ), 0 < N → HasSum (fun h : Front ↦ if h 0 = 0 then boxWeight N a b h else 0) 1

/-- The integral of a nonnegative function over all fronts of the box. -/
noncomputable def boxMass (N : ℕ) (a b : ℝ) (f : Front → ℝ) : ℝ≥0∞ :=
  ∑' h : Front, ENNReal.ofReal (boxWeight N a b h * f h)

/-- **Tails.**  The mass of the fronts that are high, or low, at the site `y` of the box. -/
def BoxTail : Prop :=
  ∀ (N : ℕ) (a b M : ℝ) (y : ℤ), 0 < N → |y| ≤ N →
    (b < a → boxMass N a b (fun h ↦ if M ≤ h y then 1 else 0) ≤
      ENNReal.ofReal ((1 + 1 / (2 * (a - b))) * Real.exp (-(a - b) * M) *
        Real.exp (|(y : ℝ)| * (a ^ 2 + b ^ 2) / 2))) ∧
    (a < b → boxMass N a b (fun h ↦ if h y ≤ M then 1 else 0) ≤
      ENNReal.ofReal ((1 + 1 / (2 * (b - a))) * Real.exp ((b - a) * M) *
        Real.exp (|(y : ℝ)| * (a ^ 2 + b ^ 2) / 2)))

/-- The side on which a function with values in `[0, 1]` has a finite integral: the function itself
for `b < a`, and its distance from `1` otherwise. -/
noncomputable def side (a b : ℝ) (F : Front → ℝ) (h : Front) : ℝ :=
  if b < a then F h else 1 - F h

/-- **The mass of a test function.**  Heights are measured in units of `ρ`, distances in units of
`ρ ^ 2`, times in units of `ρ ^ 3`.  The function is centred at `s / 2`, and the factor
`exp (cornerRate * s)` is the growth of the weights up to the time `s`. -/
def TestMass : Prop :=
  ∀ (a b Q S : ℝ), a ≠ b → 1 ≤ Q → 0 ≤ S → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ s : ℝ) (N : ℕ) (A : Finset ℤ)
    (F : Front → ℝ), 1 ≤ ρ → 0 ≤ s → s ≤ S * ρ ^ 3 → Q * ρ ^ 2 ≤ N → (A.card : ℝ) ≤ Q →
    (∀ x ∈ A, |(x : ℝ)| ≤ Q * ρ ^ 2) → IsTest A (s / 2) (Q * ρ) F →
    ENNReal.ofReal (Real.exp (cornerRate (a / ρ) (b / ρ) * s)) *
      boxMass N (a / ρ) (b / ρ) (side (a / ρ) (b / ρ) F) ≤ ENNReal.ofReal (C * ρ)

/-- What lies before an interval of time, moved by the reversed rule `R'` to its beginning: for the
list `[(F₁, t₁), ..., (Fⱼ, tⱼ)]` it is `R'.semi tⱼ (R'.semi tⱼ₋₁ (⋯ R'.semi t₁ F₁ ⋯) * Fⱼ)`. -/
noncomputable def past {I : Type*} [Fintype I] (R' : Rings Front I) :
    (Front → ℝ) → List ((Front → ℝ) × ℝ) → Front → ℝ
  | B, [] => B
  | B, (F, t) :: l => past R' (R'.semi t fun h ↦ B h * F h) l

/-- The length of a list of intervals of time. -/
def duration (l : List ((Front → ℝ) × ℝ)) : ℝ :=
  (l.map Prod.snd).sum

/-- **The values at the ends.**  Let the list of functions and times be `l₁ ++ (F, t) :: l₂`, with
`G` at the end.  On the interval that belongs to `F` the forward function at its beginning is
`V = semi t (chain l₂ G)`, and the backward function at its end is `U = past (l₁ ++ [(F, t)])`.
The integrals of `V (1 - V)` and `U (1 - U)`, with the growth of the weights up to these two times,
are at most a constant times `ρ`.  The constant depends neither on the rates nor on the box. -/
def EndValues : Prop :=
  ∀ (n : ℕ) (a b Q : ℝ), a ≠ b → 1 ≤ Q → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (N m : ℕ) (c k t : ℝ)
    (l₁ l₂ : List ((Front → ℝ) × ℝ)) (F G : Front → ℝ), 1 ≤ ρ → Q * ρ ^ 2 ≤ N → 0 ≤ c → 0 ≤ k →
    (l₁ ++ (F, t) :: l₂).length ≤ n → OnScale Q ρ 0 (l₁ ++ (F, t) :: l₂) G →
    let V := (grow N m (a / ρ) (b / ρ) c k).semi t (chain (grow N m (a / ρ) (b / ρ) c k) l₂ G)
    let U := past (growBack N m (a / ρ) (b / ρ) c k) (fun _ ↦ 1) (l₁ ++ [(F, t)])
    ENNReal.ofReal (Real.exp (cornerRate (a / ρ) (b / ρ) * duration l₁)) *
        boxMass N (a / ρ) (b / ρ) (fun h ↦ V h * (1 - V h)) ≤ ENNReal.ofReal (C * ρ) ∧
      ENNReal.ofReal (Real.exp (cornerRate (a / ρ) (b / ρ) * (duration l₁ + t))) *
        boxMass N (a / ρ) (b / ρ) (fun h ↦ U h * (1 - U h)) ≤ ENNReal.ofReal (C * ρ)

end GroupApproximation.Growth
