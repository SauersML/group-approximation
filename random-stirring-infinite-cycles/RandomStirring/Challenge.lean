/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Random stirring has infinite cycles from dimension three on

A particle sits on every point of `ℤ^d`, and neighbours exchange places at the rings of independent
clocks of rate `1/2`. The question of B. Tóth (printed as his conjecture by Elboim and Sly, and asked
for `ℤ^d` by O. Angel): does the permutation at a large time have an infinite cycle when `d ≥ 3`?

Three theorems. `first_returns_negatively_dependent` and `pin_test` are unconditional.
`infinite_cycles` is **conditional** on `ReturnEstimate d`, the return estimate of the OpenAI paper on
the quantum Heisenberg ferromagnet (24 September 2026), taken at weight one.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Challenge` and `Defs`)

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open Equiv (Perm)

namespace RandomStirring

/-! ### Products of independent random swaps -/

section Yard

variable {V : Type*} [DecidableEq V] {M : ℕ}

/-- The product of `M` factors. Factor `j` first exchanges `a j` and `b j` if the coin `ω j` shows
`true`, then applies the fixed permutation `g j`. Factor `0` acts first. -/
def yardPerm (g : Fin M → Perm V) (a b : Fin M → V) (ω : Fin M → Bool) : Perm V :=
  (List.finRange M).foldl (fun σ j => (g j * if ω j then Equiv.swap (a j) (b j) else 1) * σ) 1

/-- The probability of the picture `ω` when coin `j` shows `true` with probability `w j`. -/
def coinProb (w : Fin M → ℝ) (ω : Fin M → Bool) : ℝ :=
  ∏ j, if ω j then w j else 1 - w j

open Classical in
/-- The next point of `S` on the cycle of `i` under `σ`. -/
noncomputable def firstReturn (σ : Perm V) (S : Finset V) (i : V) : V :=
  if h : ∃ n, 0 < n ∧ (σ ^ n) i ∈ S then (σ ^ Nat.find h) i else i

end Yard

/-! ### Random stirring on `ℤ^d` -/

/-- A point of the grid. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The edge from `e.1` to `e.1 + (unit vector e.2)`. -/
abbrev Edge (d : ℕ) := Site d × Fin d

/-- The other end of an edge. -/
def edgeHead {d : ℕ} (e : Edge d) : Site d := e.1 + Pi.single e.2 1

/-- The clock of one edge up to time `β`: the number of rings, and their times divided by `β`
(only the first `number` entries are used). -/
abbrev Clock := ℕ × (ℕ → ℝ)

/-- All clocks. -/
abbrev Rings (d : ℕ) := Edge d → Clock

/-- A Poisson process of rate `1/2` on `[0, β]`, with time rescaled to `[0, 1]`: a Poisson number
of rings of mean `β / 2`, at independent uniform times. -/
noncomputable def clockLaw (β : ℝ) : Measure Clock :=
  (poissonMeasure (β / 2).toNNReal).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure ℝ).restrict (Set.Icc 0 1))

/-- Independent clocks on all edges. -/
noncomputable def stirLaw (d : ℕ) (β : ℝ) : Measure (Rings d) :=
  Measure.infinitePi fun _ : Edge d => clockLaw β

/-! ### The stirring in a finite cube, with time on a circle -/

/-- The cube `[-N, N]^d`. -/
def box (d N : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

/-- The points of the cube. -/
abbrev Box (d N : ℕ) := {x : Site d // x ∈ box d N}

/-- The edges with both ends in the cube. -/
abbrev BoxEdge (d N : ℕ) := {p : Box d N × Fin d // edgeHead (p.1.1, p.2) ∈ box d N}

variable {d N : ℕ}

/-- The edge of the grid under an edge of the cube. -/
def BoxEdge.edge (e : BoxEdge d N) : Edge d := (e.1.1.1, e.1.2)

/-- The exchange made by one ring on the edge `e`. -/
def BoxEdge.swap (e : BoxEdge d N) : Perm (Box d N) :=
  Equiv.swap e.1.1 ⟨edgeHead e.edge, e.2⟩

/-- The time of ring number `r.2` of the edge `r.1`. -/
def ringTime (ω : Rings d) (r : Σ _ : BoxEdge d N, ℕ) : ℝ := (ω r.1.edge).2 r.2

/-- The rings in the cube at times in `(0, u]`. -/
noncomputable def boxRings (ω : Rings d) (N : ℕ) (u : ℝ) : Finset (Σ _ : BoxEdge d N, ℕ) :=
  (Finset.univ.sigma fun e : BoxEdge d N => Finset.range (ω e.edge).1).filter
    fun r => 0 < ringTime ω r ∧ ringTime ω r ≤ u

/-- Where the particle that was at `x` at time `0` is at time `u`: the exchanges of all rings in
`(0, u]`, in the order of their times. -/
noncomputable def flow (ω : Rings d) (N : ℕ) (u : ℝ) : Perm (Box d N) :=
  ((boxRings ω N u).toList.mergeSort fun r s => decide (ringTime ω r ≤ ringTime ω s)).foldl
    (fun σ r => r.1.swap * σ) 1

/-- The line through the space-time point `q = (x, u)` passes at time `0` through this point. -/
noncomputable def label (ω : Rings d) (N : ℕ) (q : Box d N × ℝ) : Box d N :=
  (flow ω N q.2)⁻¹ q.1

/-- The line through `q` misses all pins in `E`: no point of `E` is on the same cycle. -/
def Misses (ω : Rings d) (N : ℕ) (E : Set (Box d N × ℝ)) (q : Box d N × ℝ) : Prop :=
  ∀ e ∈ E, ¬ (flow ω N 1).SameCycle (label ω N q) (label ω N e)

/-- The boundary of the cube, at all times. -/
def boundary (d N : ℕ) : Set (Box d N × ℝ) :=
  {q | (∃ k, |q.1.1 k| = (N : ℤ)) ∧ q.2 ∈ Set.Icc (0 : ℝ) 1}

/-- The line that starts at `x` at time `τ` comes back to the set `X` at time `τ` (modulo the
period) after some number `k ≥ 1` of rounds, and meets no pin of `E` before. -/
def ReturnsFirst (ω : Rings d) (N : ℕ) (E : Set (Box d N × ℝ)) (τ : ℝ) (X : Finset (Box d N))
    (x : Box d N) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (∃ y ∈ X, (flow ω N 1 ^ k) (label ω N (x, τ)) = label ω N (y, τ)) ∧
    ∀ e ∈ E, ∀ j : ℕ, τ < j + e.2 → (j : ℝ) + e.2 < τ + k →
      (flow ω N 1 ^ j) (label ω N (x, τ)) ≠ label ω N e

/-- The mean over `x ∈ X` of the probability that the line from `(x, τ)` returns to `X` before it
meets `E`. -/
noncomputable def meanReturn (d : ℕ) (β : ℝ) (N : ℕ) (E : Set (Box d N × ℝ)) (τ : ℝ) (X : Finset (Box d N)) :
    ℝ :=
  (∑ x ∈ X, (stirLaw d β).real {ω | ReturnsFirst ω N E τ X x}) / X.card

/-! ### Sparse sets, chosen times and the hypothesis -/

/-- Every ball of radius `ρ` in the maximum norm contains at most `L (1 + ρ)^(1/100)` points of
`X`. -/
def Sparse (L : ℝ) (X : Finset (Box d N)) : Prop :=
  ∀ c : Site d, ∀ ρ : ℝ, 0 ≤ ρ →
    ((X.filter fun x => ∀ k, |((x.1 k - c k : ℤ) : ℝ)| ≤ ρ).card : ℝ) ≤
      L * (1 + ρ) ^ ((1 : ℝ) / 100)

/-- Finitely many times on the circle `[0, 1)`, among them `0`, with gaps of at most `δ`. -/
def ChosenTimes (Θ : Finset ℝ) (δ : ℝ) : Prop :=
  (∀ θ ∈ Θ, θ ∈ Set.Ico (0 : ℝ) 1) ∧ (0 : ℝ) ∈ Θ ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ θ ∈ Θ, θ ≤ u ∧ u - θ ≤ δ

/-- Sparse sets at chosen times miss the pins `E` with probability at most `p` to the size. -/
def PinBound (d N : ℕ) (β L p : ℝ) (Θ : Finset ℝ) (E : Set (Box d N × ℝ)) : Prop :=
  ∀ τ ∈ Θ, ∀ A : Finset (Box d N), A.Nonempty → Sparse L A → (∀ x ∈ A, (x, τ) ∉ E) →
    (stirLaw d β).real {ω | ∀ x ∈ A, Misses ω N E (x, τ)} ≤ p ^ A.card

open Classical in
/-- **The hypothesis.** The return estimate of the OpenAI paper *Spontaneous magnetization in the
quantum Heisenberg ferromagnet* (2026), Sections 4 to 7, for cycles of weight one: if sparse sets
miss the pins `E ∪ T` only with probability `p` to their size, then the mean probability that a
line from the sparse set `T` returns to `T` before it meets `E` is at most `p`.

The paper states and proves its estimates for cycles of weight two. That they hold for weight one,
in this form, is **not** a theorem printed there. It is not proved in Lean here. -/
def ReturnEstimate (d : ℕ) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 / 4 ∧
    ∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ β : ℝ, 5 * p ^ (-(11 : ℝ) / 10) ≤ β →
    ∀ (N : ℕ) (Θ : Finset ℝ), ChosenTimes Θ (p ^ (4 * d) / β) →
    ∀ F : Finset (Box d N × ℝ), (∀ q ∈ F, q.2 ∈ Θ) →
    ∀ τ ∈ Θ, ∀ X : Finset (Box d N), X.Nonempty → Sparse L X →
      (∀ x ∈ X, (x, τ) ∉ boundary d N ∪ ↑F) →
      PinBound d N β L p Θ (boundary d N ∪ ↑(F ∪ X.image fun x => (x, τ))) →
      meanReturn d β N (boundary d N ∪ ↑F) τ X ≤ p

/-! ### The stirring on the whole grid -/

/-- A clock on an edge between `x` and `y` rings at time `u`. -/
def RingsAt (ω : Rings d) (x y : Site d) (u : ℝ) : Prop :=
  ∃ e : Edge d, ((e.1 = x ∧ edgeHead e = y) ∨ (e.1 = y ∧ edgeHead e = x)) ∧
    ∃ i < (ω e).1, (ω e).2 i = u

/-- The particle that is at `x` at time `t` is at `y` at time `1`: it jumps at each ring at the
place where it is, and there are finitely many such jumps. -/
inductive Carries (ω : Rings d) : Site d → ℝ → Site d → Prop
  | stay {x : Site d} {t : ℝ} (h : ∀ z u, t < u → u ≤ 1 → ¬ RingsAt ω x z u) : Carries ω x t x
  | jump {x z y : Site d} {t u : ℝ} (hr : RingsAt ω x z u) (htu : t < u) (hu : u ≤ 1)
      (hfirst : ∀ z' v, t < v → v < u → ¬ RingsAt ω x z' v) (h : Carries ω z u y) : Carries ω x t y

/-- The points reached from `x` by going again and again to where the particle of the point is
at time `β`. -/
def cycleOf (ω : Rings d) (x : Site d) : Set (Site d) :=
  {y | Relation.ReflTransGen (fun a b => Carries ω a 0 b) x y}

end RandomStirring

-- END SHARED BLOCK

namespace RandomStirring

/-- **Many points do not help each other to come back.** For a product of fixed permutations and
independent random swaps, `S` a set of points and `σ` the first return map to `S`: for every
`T ⊆ S` and `h ≥ 0`, `E ∏_{t ∈ T} h(σ t) ≤ ∏_{t ∈ T} E h(σ t)`. -/
theorem first_returns_negatively_dependent {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (g : Fin M → Perm V) (a b : Fin M → V) (w : Fin M → ℝ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1)
    (S T : Finset V) (hTS : T ⊆ S) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ∑ ω, coinProb w ω * ∏ t ∈ T, h (firstReturn (yardPerm g a b ω) S t) ≤
      ∏ t ∈ T, ∑ ω, coinProb w ω * h (firstReturn (yardPerm g a b ω) S t) := by
  sorry

/-- **Pin test.** In the stirring in a cube, let `E` be a finite set of pins, possibly together with
the whole boundary, and `X` a set of points at time `τ` off the pins. The probability that all lines
from `X` miss `E` is at most `r ^ |X|`, where `r` is the mean probability that one line from `X`
returns to `X` before it meets `E`. -/
theorem pin_test (d : ℕ) (β : ℝ) (N : ℕ) (F : Finset (Box d N × ℝ))
    (hF : ∀ q ∈ F, q.2 ∈ Set.Ico (0 : ℝ) 1) (E : Set (Box d N × ℝ))
    (hE : E = ↑F ∨ E = boundary d N ∪ ↑F) (τ : ℝ) (hτ : τ ∈ Set.Ico (0 : ℝ) 1)
    (X : Finset (Box d N)) (hX : X.Nonempty) (hXE : ∀ x ∈ X, (x, τ) ∉ E) :
    (stirLaw d β).real {ω | ∀ x ∈ X, Misses ω N E (x, τ)} ≤
      meanReturn d β N E τ X ^ X.card := by
  sorry

/-- **Infinite cycles from dimension three, given the return estimate.** For all large times `β` the
stirring on `ℤ^d` defines a permutation, the cycle of the origin is finite with probability at most
`(5 / β)^(10/11) < 1/4`, and almost surely there is an infinite cycle. -/
theorem infinite_cycles (d : ℕ) (hd : 3 ≤ d) (H : ReturnEstimate d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (∀ᵐ ω ∂stirLaw d β, ∃ σ : Perm (Site d), ∀ x y, Carries ω x 0 y ↔ y = σ x) ∧
      (stirLaw d β).real {ω | (cycleOf ω 0).Finite} ≤ (5 / β) ^ ((10 : ℝ) / 11) ∧
      (5 / β) ^ ((10 : ℝ) / 11) < 1 / 4 ∧
      ∀ᵐ ω ∂stirLaw d β, ∃ x : Site d, (cycleOf ω x).Infinite := by
  sorry

end RandomStirring
