import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Endless loops: localization, expected leakage, and the finite downward induction

Statements for Sections 7.2, 7.4 and 7.5 of OpenAI, *Spontaneous magnetization in the quantum
Heisenberg ferromagnet* (24 September 2026), with weight one for every cycle and one slot per site.
With weight one the law of the picture does not depend on the pins. The mathematics is that of the
source; the proofs are in the other files of this folder.

What comes from other sections is a hypothesis here. Two hypotheses deserve attention.

* `PinModel.PinTest` is the simultaneous pin test in the cube (Proposition 3.1 of the source, with
  `r ^ m` in place of `(2 r) ^ m`). It is assumed, and it is not proved in this development.
* The bound for the return fraction in `UniformPinEstimate` is what Sections 4 to 7.4 deliver.

## Order of the constants

1. `d`, and the exponents `1/100` (growth of a sparse set) and `11/10` (time scale).
2. `Cst`, the constant of the ball radius. It depends on `d` only, see `Localization`.
3. `L`, then the local radii, then `p₀`, `C`, `c`, `ξ`, `R₀` from Sections 5 and 6.
4. `pst`, after all of these.

No constant of steps 1 to 3 is chosen in terms of `pst`, so there is no circle. In
`UniformPinEstimate` this is the order of the quantifiers.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace GroupApproximation.Stirring.Close

/-! ## Scales and errors -/

/-- The time scale `s = p ^ (-11/10)`. -/
noncomputable def timeScale (p : ℝ) : ℝ := p ^ (-(11 / 10) : ℝ)

/-- The radius `R = ⌈Cst * s⌉` of the balls in which mass is kept. -/
noncomputable def ballRadius (Cst p : ℝ) : ℕ := ⌈Cst * timeScale p⌉₊

/-- The bound `δ` of (7.12) for the probability that a time is not regular for an anchor. -/
noncomputable def irregularity (d : ℕ) (C c ξ : ℝ) (R : ℕ) (p : ℝ) : ℝ :=
  C * (R : ℝ) ^ d * p ^ (2 * d) + C * Real.exp (-(c * (R : ℝ) ^ ξ))

/-- The error `ε` of (7.19) in terms of `s`, `R` and `δ`. -/
noncomputable def leakage (d : ℕ) (C c s : ℝ) (R : ℕ) (δ : ℝ) : ℝ :=
  C * (Real.exp (-(c * s)) + (R : ℝ) ^ (1 / 100 : ℝ) * (s ^ (-(d : ℝ) / 2) + δ + s⁻¹))

/-- The error `ε(p)` of (7.19), all scales expressed by `p`. -/
noncomputable def leakageAt (d : ℕ) (C c ξ Cst p : ℝ) : ℝ :=
  leakage d C c (timeScale p) (ballRadius Cst p)
    (irregularity d C c ξ (ballRadius Cst p) p)

/-- (7.25) in the form in which it is used: `ε(p) ≤ p` for all small `p`, and the radius is as large
as one wants. -/
def SmallError (d : ℕ) : Prop :=
  ∀ (C c ξ Cst : ℝ) (R₀ : ℕ), 0 < C → 0 < c → 0 < ξ → 1 ≤ Cst →
    ∃ p₁ : ℝ, 0 < p₁ ∧ ∀ p : ℝ, 0 < p → p ≤ p₁ →
      leakageAt d C c ξ Cst p ≤ p ∧ R₀ ≤ ballRadius Cst p

/-! ## The pinned cube, seen from the induction -/

/-- What the induction sees of the stirring in one cube with a fixed finite time grid. The boundary
is pinned at all times throughout; the finite sets of points below are additional pins and tests, so
`Q` contains only grid points above interior sites. -/
structure PinModel (d : ℕ) where
  /-- The pictures. -/
  Ω : Type
  [measΩ : MeasurableSpace Ω]
  /-- The law of the picture. With weight one it is the same for all sets of pins. -/
  law : Measure Ω
  /-- The interior grid points. -/
  Q : Type
  [finQ : Fintype Q]
  [decQ : DecidableEq Q]
  /-- The site of a grid point. -/
  site : Q → Fin d → ℤ
  /-- The time of a grid point. -/
  time : Q → ℝ
  /-- The period `β`. -/
  period : ℝ
  /-- The mesh of the time grid. -/
  mesh : ℝ
  /-- `miss D ω` are the grid points on cycles of `ω` that meet neither the boundary nor `D`. -/
  miss : Finset Q → Ω → Set Q
  /-- `returns E T i` is the event that the line started at `i` comes back to `T`, at positive
  elapsed time, before it meets the boundary or `E`. -/
  returns : Finset Q → Finset Q → Q → Set Ω

attribute [instance] PinModel.measΩ PinModel.finQ PinModel.decQ

/-- Sparse growth, (5.2) and (7.1): a ball of radius `h` in the maximum norm contains at most
`L (1 + h) ^ (1/100)` of the points. -/
def Sparse {d : ℕ} {Q : Type} (L : ℝ) (site : Q → Fin d → ℤ) (T : Finset Q) : Prop :=
  ∀ (z : Fin d → ℤ) (h : ℝ), 0 ≤ h →
    (({q : Q | q ∈ T ∧ ∀ k, |((site q k - z k : ℤ) : ℝ)| ≤ h}.ncard : ℕ) : ℝ)
      ≤ L * (1 + h) ^ (1 / 100 : ℝ)

namespace PinModel

variable {d : ℕ} (M : PinModel d)

/-- The return fraction `r(E, T)` of (3.1). -/
noncomputable def ret (E T : Finset M.Q) : ℝ :=
  (∑ i ∈ T, M.law.real (M.returns E T i)) / T.card

/-- The tests of the induction: nonempty, at a single time, sparse. -/
structure IsTest (L : ℝ) (T : Finset M.Q) : Prop where
  nonempty : T.Nonempty
  oneTime : ∃ θ : ℝ, ∀ q ∈ T, M.time q = θ
  sparse : Sparse L M.site T

/-- The assertion `I_p(D)` of (5.4). -/
def Small (L p : ℝ) (D : Finset M.Q) : Prop :=
  ∀ A : Finset M.Q, M.IsTest L A → Disjoint D A →
    M.law.real {ω | ∀ q ∈ A, q ∈ M.miss D ω} ≤ p ^ A.card

/-- The period is long and the grid is fine enough for the parameter `p`. -/
def Fits (p : ℝ) : Prop := 5 * timeScale p ≤ M.period ∧ M.mesh ≤ p ^ (4 * d)

/-- **The pin test in the cube.** The probability that all points of `T` lie on cycles that miss the
boundary and `E` is at most the `m`-th power of the return fraction, `m` the number of points of `T`.
This is a hypothesis of the final theorem. It is not proved in this development. -/
def PinTest : Prop :=
  ∀ E T : Finset M.Q, T.Nonempty → (∃ θ : ℝ, ∀ q ∈ T, M.time q = θ) → Disjoint E T →
    M.law.real {ω | ∀ q ∈ T, q ∈ M.miss E ω} ≤ M.ret E T ^ T.card

end PinModel

/-- **Theorem 7.5, the finite downward induction.** `𝒦` is the class of models that come from cubes.
Suppose the pin test holds in them, and suppose that `I_p(E ∪ T)` bounds the return fraction of
`(E, T)` by `ε(p)`, with constants that do not depend on the model. Then there is one threshold `pst`
such that `I_p(E)` holds for all `p ≤ pst`, all models and all sets `E` of grid pins, the empty set
included. The last clause is the case of one point and `E = ∅`. -/
def UniformPinEstimate (d : ℕ) : Prop :=
  ∀ (𝒦 : Set (PinModel d)) (Cst L p₀ C c ξ : ℝ) (R₀ : ℕ),
    1 ≤ Cst → 1 ≤ L → 0 < p₀ → 0 < C → 0 < c → 0 < ξ →
    (∀ M ∈ 𝒦, M.PinTest) →
    (∀ p : ℝ, 0 < p → p ≤ p₀ → R₀ ≤ ballRadius Cst p →
      ∀ M ∈ 𝒦, M.Fits p → ∀ E T : Finset M.Q, M.IsTest L T → Disjoint E T →
        M.Small L p (E ∪ T) → M.ret E T ≤ leakageAt d C c ξ Cst p) →
    ∃ pst : ℝ, 0 < pst ∧ pst < 1 / 4 ∧ pst ≤ p₀ ∧
      ∀ p : ℝ, 0 < p → p ≤ pst → ∀ M ∈ 𝒦, M.Fits p →
        (∀ E : Finset M.Q, M.Small L p E) ∧
        ∀ q : M.Q, M.law.real {ω | q ∈ M.miss ∅ ω} ≤ p

/-- From leakage at both ends of a period to the return fraction: Lemma 7.1 is `hquad`, Lemma 4.5 is
`hret`, Proposition 7.4 for the two directions is `hfwd` and `hrev`. -/
def ReturnFractionBound : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (m r ε : ℝ) (quad fwd rev : Ω → ℝ),
    0 < m → Integrable quad μ → Integrable fwd μ → Integrable rev μ →
    (_hquad : ∀ᵐ ω ∂μ, (fwd ω + rev ω) / 2 ≤ quad ω) →
    (_hret : ∫ ω, quad ω ∂μ ≤ m * (1 - r)) →
    (_hfwd : m * (1 - ε) ≤ ∫ ω, fwd ω ∂μ) →
    (_hrev : m * (1 - ε) ≤ ∫ ω, rev ω ∂μ) → r ≤ ε

/-! ## Expected leakage (Proposition 7.4) -/

/-- What is known for one fixed exposure and one direction of propagation, at the elapsed times
between `s` and `2 s`. Here `ι` is the test set, `V` the set of holes of the cube, `heat` is the
propagated indicator of the test set, `rest` the propagated remainder of the hitting function, `loc`
the localized propagation from single anchors, `energy u` the Dirichlet energy of `rest u` in the time
slice reached at `u`, and `bad i` the set of elapsed times whose slice is not regular for `i`. -/
structure Propagation {ι V : Type} [Fintype ι] [Fintype V] (s A : ℝ) (loss energy : ℝ → ℝ)
    (heat rest : ℝ → V → ℝ) (loc : ℝ → ι → V → ℝ) (bad : ι → Set ℝ) (esc : ℝ) : Prop where
  /-- The loss of squared norm does not decrease. -/
  loss_le : ∀ u ∈ Icc s (2 * s), loss u ≤ loss (2 * s)
  energy_nonneg : ∀ u ∈ Icc 0 (2 * s), 0 ≤ energy u
  energy_int : IntervalIntegrable energy volume 0 (2 * s)
  /-- The inequality (7.8). -/
  loss_ge : ∀ u ∈ Icc s (2 * s),
    (Fintype.card ι : ℝ) - ∑ k, heat u k ^ 2 - 2 * ∑ k, heat u k * rest u k
      + 2 * ∫ v in (0 : ℝ)..u, energy v ≤ loss u
  /-- Contraction. -/
  heat_le : ∀ u ∈ Icc s (2 * s), ∑ k, heat u k ^ 2 ≤ ∑ k, heat s k ^ 2
  rest_le_one : ∀ u ∈ Icc s (2 * s), ∀ k, rest u k ≤ 1
  /-- The next three are (7.9). -/
  loc_nonneg : ∀ u ∈ Icc s (2 * s), ∀ i k, 0 ≤ loc u i k
  loc_mass : ∀ u ∈ Icc s (2 * s), ∀ i, ∑ k, loc u i k ≤ 1
  loc_le : ∀ u ∈ Icc s (2 * s), ∀ k, ∑ i, loc u i k ≤ heat u k
  /-- The mass that localization loses, see `Localization`. -/
  escape : ∀ u ∈ Icc s (2 * s), ∑ k, (heat u k - ∑ i, loc u i k) ≤ esc
  /-- (7.21), the flow estimate in the same time slice, for the anchors that are regular there; see
  `PairingFromFlow` for the step from a flow to this inequality. -/
  pairing : ∀ u ∈ Icc s (2 * s),
    ∑ k, (∑ i, (bad i)ᶜ.indicator (fun _ => loc u i k) u) * rest u k ≤ √(A * energy u)

/-- **Proposition 7.4.** `e₁` is the localization error per anchor (Lemma 7.2), `e₂` the mean squared
norm per anchor at time `s` (Lemma 7.3), `δ` the probability of an irregular time (7.12), and `A` the
bound for the energy of the flows, a constant times `m R ^ (1/100)`. -/
def ExpectedLeakage : Prop :=
  ∀ (Ω ι V : Type) [MeasurableSpace Ω] [Fintype ι] [Fintype V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s A e₁ e₂ δ : ℝ) (loss energy : Ω → ℝ → ℝ)
    (heat rest : Ω → ℝ → V → ℝ) (loc : Ω → ℝ → ι → V → ℝ) (bad : ι → Set (Ω × ℝ)) (esc : Ω → ℝ),
    0 < s → 0 ≤ A →
    (∀ᵐ ω ∂μ, Propagation s A (loss ω) (energy ω) (heat ω) (rest ω) (loc ω)
      (fun i => {u | (ω, u) ∈ bad i}) (esc ω)) →
    (∀ i, MeasurableSet (bad i)) →
    Integrable (fun ω => loss ω (2 * s)) μ → Integrable esc μ →
    Integrable (fun ω => ∑ k, heat ω s k ^ 2) μ →
    ∫ ω, esc ω ∂μ ≤ Fintype.card ι * e₁ →
    ∫ ω, ∑ k, heat ω s k ^ 2 ∂μ ≤ Fintype.card ι * e₂ →
    (∀ i, ∀ u ∈ Icc s (2 * s), μ.real {ω | (ω, u) ∈ bad i} ≤ δ) →
    (Fintype.card ι : ℝ) * (1 - (e₂ + 2 * e₁ + 2 * δ)) - 2 * A / s ≤ ∫ ω, loss ω (2 * s) ∂μ

/-- The four errors of Proposition 7.4 fit into one `leakage`, with one constant for all. -/
def ErrorsFit (d : ℕ) : Prop :=
  ∀ (C₁ C₂ C₃ c c₁ c₂ s δ m : ℝ) (R : ℕ), 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ → c ≤ c₁ → c ≤ c₂ → 0 < s →
    0 ≤ δ → 0 < m → 1 ≤ R →
    m * (1 - leakage d (C₂ + 2 * C₁ + 2 * C₃ + 2) c s R δ) ≤
      m * (1 - (C₂ * (Real.exp (-(c₂ * s)) + (R : ℝ) ^ (1 / 100 : ℝ) * (s ^ (-(d : ℝ) / 2) + δ))
        + 2 * (C₁ * Real.exp (-(c₁ * s))) + 2 * δ))
        - 2 * (C₃ * m * (R : ℝ) ^ (1 / 100 : ℝ)) / s

/-- Summation by parts and Cauchy-Schwarz, the step from (7.14) to (7.21). `S₀` contains the support
of `g`, `S` contains `S₀` and all its neighbours, `J` is a flow along the available edges with
divergence `src` on `S₀`. The two double sums run over ordered pairs, hence the factors `1/2`; the
second one is twice the Dirichlet energy of the source. -/
def PairingFromFlow : Prop :=
  ∀ (V : Type) (S₀ S : Finset V) (edge : V → V → Prop) (J : V → V → ℝ) (src g : V → ℝ) (K : ℝ),
    S₀ ⊆ S → (∀ x y, J x y = -J y x) → (∀ x y, ¬edge x y → J x y = 0) →
    (∀ x ∈ S₀, ∑ y ∈ S, J x y = src x) → (∀ x, x ∉ S₀ → g x = 0) →
    1 / 2 * ∑ x ∈ S, ∑ y ∈ S, J x y ^ 2 ≤ K →
    |∑ x ∈ S₀, src x * g x| ≤
      √(K * (1 / 2 * ∑ x ∈ S, ∑ y ∈ S, {y | edge x y}.indicator (fun y => (g x - g y) ^ 2) y))

/-! ## Localization (Lemma 7.2) -/

/-- Increasing lists of `n` times in `[0, u]`. -/
def chronSimplex (n : ℕ) (u : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictMono t ∧ ∀ j, t j ∈ Icc 0 u}

/-- Among the marks `M` (label, elapsed time) there is a chronological list with the labels `e`. -/
def HasList {ι : Type} (M : Set (ι × ℝ)) (u : ℝ) {n : ℕ} (e : Fin n → ι) : Prop :=
  ∃ t ∈ chronSimplex n u, ∀ j, (e j, t j) ∈ M

/-- A path of `n` steps from `x` whose steps are taken at marks, in chronological order. `lab x y b`
is the label of the clock on the edge from `x` to `y` in the actual family (`b = true`) or in the fresh
family (`b = false`). -/
def HasPath {V ι : Type} (nbr : V → Finset V) (lab : V → V → Bool → ι) (M : Set (ι × ℝ)) (u : ℝ)
    (n : ℕ) (x : V) : Prop :=
  ∃ (y : Fin (n + 1) → V) (b : Fin n → Bool), y 0 = x ∧
    (∀ j : Fin n, y j.succ ∈ nbr (y j.castSucc)) ∧
    HasList M u (fun j => lab (y j.castSucc) (y j.succ) (b j))

/-- The volume of the ordered simplex is at most `u ^ n / n!`. -/
def SimplexVolume : Prop :=
  ∀ (n : ℕ) (u : ℝ), (n.factorial : ENNReal) * volume (chronSimplex n u) ≤ ENNReal.ofReal u ^ n

/-- **Lemma 7.2.** `μ₁` is the law of the actual picture, `μ₂` the law of the fresh clocks. The actual
and the fresh clocks together are one family of independent clocks of rate `1/2` with labels in `ι`,
so the mean number of chronological lists with prescribed labels is `(1/2) ^ n` times the volume of the
simplex: this is Lemma 2.4 for one list, the last hypothesis. `left i` is the event that the walk from
the anchor `i` leaves its ball before the elapsed time `u`; it then has made `n` steps at marks. The
conclusion bounds the mass lost by localization, averaged over the actual picture. For propagation
backwards in time `M` consists of the same marks, with elapsed time counted backwards. -/
def Localization : Prop :=
  ∀ (V ι κ Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁)
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (nbr : V → Finset V) (D : ℕ) (lab : V → V → Bool → ι) (T : Finset κ) (start : κ → V)
    (M : Ω₁ × Ω₂ → Set (ι × ℝ)) (left : κ → Set (Ω₁ × Ω₂)) (s u : ℝ) (n : ℕ),
    (∀ x, (nbr x).card ≤ D) → 0 ≤ s → 0 ≤ u → u ≤ 2 * s →
    (4 * Real.exp 1 * D + 1) * s ≤ n →
    (∀ i ∈ T, MeasurableSet (left i)) →
    (∀ i ∈ T, ∀ ω ∈ left i, HasPath nbr lab (M ω) u n (start i)) →
    (∀ e : Fin n → ι, (μ₁.prod μ₂) {ω | HasList (M ω) u e} ≤
      ENNReal.ofReal (1 / 2) ^ n * volume (chronSimplex n u)) →
    Integrable (fun ω₁ => ∑ i ∈ T, μ₂.real {ω₂ | (ω₁, ω₂) ∈ left i}) μ₁ ∧
      ∫ ω₁, ∑ i ∈ T, μ₂.real {ω₂ | (ω₁, ω₂) ∈ left i} ∂μ₁ ≤
        T.card * Real.exp (-(Real.log 2 * s))

end GroupApproximation.Stirring.Close
