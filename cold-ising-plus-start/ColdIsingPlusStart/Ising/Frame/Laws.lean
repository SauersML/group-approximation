/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Bubbles
public import ColdIsingPlusStart.Ising.Frame.Theorems

/-!
# The frame: the order of the constants, finite laws, and spins

The files `Ising/Frame/*` contain the definitions that the parts of the proof share and the
statements that they use from each other.  The statements are propositions, not theorems.

## The order of the constants

1. Absolute constants `c`, the exponents.  They depend on the dimension only.
2. `C`.  The spins at a distance of at least `C * log L` from the level may be frozen, and contours
   with up to `C * log L` plaquettes are treated one by one.
3. `β`, large for this `C`; and `L`, large for these two.

`AtScales P` says that `P C β L` holds if the numbers are chosen in this order.  A statement has the
form `∃ c, AtScales fun C β L ↦ ...`.  So a number that must not depend on `C` or `β` stands in
front of `AtScales`.  Two such statements hold together (`AtScales.and`).

## The statements

The bubbles are treated in `Ising/Bubbles`, which also contains the definitions of `prob`,
`massOf`, `meanOf`, `varOf` and `flipEnergy`.  A configuration is `spins η W`, with the set `W ⊆ Λ`
of the sites at which it differs from `η`; the value `1` is minus and `0` is plus.

The conditional means, given two interfaces, are compared in `Ising/ConditionalMeans`.

* `Relaxes`: the weak Poincaré inequality in this language.
* `WeightAgrees`: the weight of `Ising/Frame/Theorems` is a constant times `exp (-β * cost)`.
* `SpinsAgree`: it is the one of `Ising/Frame/Theorems`, for spins `true` and `false`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours Bubbles

/-! ## 1. The order of the constants -/

/-- `P C β L` holds if `C` is large, `β` is large for this `C`, and `L` is large for these two. -/
def AtScales (P : ℝ → ℝ → ℕ → Prop) : Prop :=
  ∀ᶠ C : ℝ in Filter.atTop, ∀ᶠ β : ℝ in Filter.atTop, ∀ᶠ L : ℕ in Filter.atTop, P C β L

theorem AtScales.mono {P Q : ℝ → ℝ → ℕ → Prop} (hP : AtScales P)
    (h : ∀ C β L, P C β L → Q C β L) : AtScales Q :=
  Filter.Eventually.mono hP fun C h₁ ↦ Filter.Eventually.mono h₁ fun β h₂ ↦
    Filter.Eventually.mono h₂ fun L h₃ ↦ h C β L h₃

theorem AtScales.and {P Q : ℝ → ℝ → ℕ → Prop} (hP : AtScales P) (hQ : AtScales Q) :
    AtScales fun C β L ↦ P C β L ∧ Q C β L :=
  Filter.Eventually.mono (Filter.Eventually.and hP hQ) fun _ h₁ ↦
    Filter.Eventually.mono (Filter.Eventually.and h₁.1 h₁.2) fun _ h₂ ↦
      Filter.Eventually.and h₂.1 h₂.2

/-! ## 2. Finite laws given by weights

The law on the finite set `F` in which `x` has a probability proportional to `w x`. -/

section Laws

variable {Ω : Type*}

/-- The mean of `f`. -/
noncomputable def avg (F : Finset Ω) (w f : Ω → ℝ) : ℝ :=
  (∑ x ∈ F, w x * f x) / ∑ x ∈ F, w x

/-- The variance of `f`. -/
noncomputable def vari (F : Finset Ω) (w f : Ω → ℝ) : ℝ :=
  avg F w fun x ↦ (f x - avg F w f) ^ 2

open scoped Classical in
/-- The probability of `p`. -/
noncomputable def chance (F : Finset Ω) (w : Ω → ℝ) (p : Ω → Prop) : ℝ :=
  avg F w fun x ↦ if p x then 1 else 0

/-- All values of `f` lie between `a` and `b`. -/
def Within (f : Ω → ℝ) (a b : ℝ) : Prop :=
  ∀ x, a ≤ f x ∧ f x ≤ b

end Laws

/-! ## 3. The spins -/

section Spins

variable {d : ℕ}

/-- **The weak Poincaré inequality** for the dynamics in which the spins in `Λ` are drawn anew at
rate one and the spins outside are those of `η`. -/
def Relaxes (β : ℝ) (η : Site d → ZMod 2) (Λ : Finset (Site d)) (α δ : ℝ) : Prop :=
  ∀ (f : Finset (Site d) → ℝ) (a b : ℝ), Within f a b →
    vari Λ.powerset (prob β η Λ) f ≤ α * flipEnergy β η Λ f + δ * (b - a) ^ 2

/-- **The two weights agree.**  The weight of a configuration `σ` in `Λ` is `exp (-β * n)` times
a number that does not depend on `σ`.  Here `n` is the number of pairs of neighbours with at least
one site in `Λ` and with unequal spins.  It is the `cost` of the set of the sites at which `σ`
differs from `η`. -/
def WeightAgrees (d : ℕ) : Prop :=
  ∀ (β : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)), ∃ A : ℝ, 0 < A ∧ ∀ σ : Λ → Bool,
    spinWeight β η Λ σ = A * Real.exp (-β * cost (fun x ↦ if η x then 0 else 1) Λ
      ((Finset.univ.filter fun x : Λ ↦ σ x ≠ η x).image Subtype.val))

/-- **The two languages agree.**  Plus is `true` in one of them and `0` in the other. -/
def SpinsAgree (d : ℕ) : Prop :=
  ∀ (β : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) (α δ : ℝ),
    Relaxes β (fun x ↦ if η x then 0 else 1) Λ α δ →
      FiniteMarkov.WeakPoincare (gibbs β η Λ) (glauber β η Λ) α δ

end Spins

end ColdIsing.Frame
