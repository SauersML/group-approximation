import Mathlib

/-!
# Two increasing sequences of finite equivalence relations that cannot be matched at a given rate

A *dyadic hierarchy* on a standard probability space is an increasing sequence `F 0 ≤ F 1 ≤ ...`
of measurable equivalence relations that preserve the measure, and the classes of `F n` have
`2 ^ n` points.  The standard one lives on the space `{0,1}^ℕ` of coin tosses: `x` and `y` are
equivalent for `standard n` if they agree from the coordinate `n` on.  By a theorem of H. Dye (1959)
all ergodic dyadic hierarchies can be matched: an isomorphism of the measure spaces carries the
union of the one onto the union of the other.  A *rate* of such a match is a function `f` such that
classes of level `n` are carried into classes of level `f n`, in both directions, for almost every
point and all large `n`.

`NoRate` says that no rate works for all: for every `f : ℕ → ℕ` there is a dyadic hierarchy `F` on
`{0,1}^ℕ` with the same union as the standard one, even equal to it at infinitely many levels, that
cannot be matched with the standard one at the rate `f`.

That an ergodic dyadic hierarchy need not be isomorphic to the standard one, level by level, is due
to A. M. Vershik (1970).  In his survey on filtrations (arXiv:1705.06619, Section 6.4) he states
that "standardness can be violated along an arbitrary sequence", without a proof there; for
nonstandard dyadic sequences with various scales he refers to his paper of 1995 and to S. Laurent
(2013).  That no rate works for all hierarchies follows from his example: slow it down, fill it up
with independent coin tosses, and carry its union over to the standard one by Dye's theorem.

The proof in this folder takes another way and uses neither his results nor Dye's theorem.  It gives
`F` by an explicit map of `{0,1}^ℕ` (`psi` in the file `Blocks`), and `F` is equal to the standard
hierarchy at infinitely many levels.

This file contains the definitions and the statement only, everything from Mathlib.
-/

open Filter MeasureTheory

namespace NoRateForHierarchies

/-- The space `{0,1}^ℕ`.  The letters are the elements of `ZMod 2`, so two sequences can be added
letter by letter. -/
abbrev Cantor : Type := ℕ → ZMod 2

/-- The fair coin measure on `{0,1}^ℕ`: all letters are independent, `0` and `1` have probability
`1/2`. -/
noncomputable def coin : Measure Cantor :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.uniformOn Set.univ

/-- The standard hierarchy on `{0,1}^ℕ`: two sequences are in the same class of level `n` if they
agree from the coordinate `n` on. -/
def standard (n : ℕ) : Setoid Cantor where
  r x y := ∀ m, n ≤ m → x m = y m
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h m hm ↦ (h m hm).symm,
    fun h h' m hm ↦ (h m hm).trans (h' m hm)⟩

/-- `F` is a dyadic hierarchy on the measure space `(X, μ)`. -/
structure IsDyadicHierarchy {X : Type} [MeasurableSpace X] (μ : Measure X) (F : ℕ → Setoid X) :
    Prop where
  /-- `F 0` is equality -/
  eq_of_zero : ∀ x y, F 0 x y → x = y
  /-- the relations increase -/
  mono : Monotone F
  /-- the classes of `F n` have `2 ^ n` points -/
  card_class : ∀ n x, {y | F n x y}.ncard = 2 ^ n
  /-- `F n` is a measurable subset of `X × X` -/
  measurableSet : ∀ n, MeasurableSet {p : X × X | F n p.1 p.2}
  /-- `F n` preserves the measure: so does every measurable bijection that moves each point inside
  its class -/
  measurePreserving : ∀ n (g : X ≃ᵐ X), (∀ x, F n x (g x)) → MeasurePreserving g μ μ

/-- `F` on `(X, μ)` and `E` on `(Y, ν)` can be *matched at the rate `f`*.

There is an isomorphism of measure spaces up to null sets, `θ : X → Y` with inverse `η`, such that
for almost every `x` and all large `n`

* the image of the class of `x` for `F n` lies in the class of `θ x` for `E (f n)`,
* the class of `θ x` for `E n` lies in the image of the class of `x` for `F (f n)`.

For dyadic hierarchies on standard probability spaces it follows that, up to null sets, `θ` carries
the union of the `F n` onto the union of the `E n`, and that the two conditions are exchanged if `θ`
is replaced by `η`. -/
def MatchedAtRate (f : ℕ → ℕ) {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (F : ℕ → Setoid X) (ν : Measure Y) (E : ℕ → Setoid Y) : Prop :=
  ∃ (θ : X → Y) (η : Y → X), MeasurePreserving θ μ ν ∧ MeasurePreserving η ν μ ∧
    (∀ᵐ x ∂μ, η (θ x) = x) ∧ (∀ᵐ y ∂ν, θ (η y) = y) ∧
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (∀ x', F n x x' → E (f n) (θ x) (θ x')) ∧
      ∀ y, E n (θ x) y → ∃ x', F (f n) x x' ∧ θ x' = y

/-- **No rate for hierarchies.**  For every function `f` there is a dyadic hierarchy `F` on
`{0,1}^ℕ` with the same union as the standard hierarchy, and equal to it at infinitely many levels,
that cannot be matched with the standard hierarchy at the rate `f`.  The standard hierarchy is
dyadic. -/
def NoRate : Prop :=
  IsDyadicHierarchy coin standard ∧
  ∀ f : ℕ → ℕ, ∃ F : ℕ → Setoid Cantor, IsDyadicHierarchy coin F ∧
    (∀ x y, (∃ n, F n x y) ↔ ∃ n, standard n x y) ∧
    (∃ᶠ n in atTop, F n = standard n) ∧
    ¬ MatchedAtRate f coin F coin standard

end NoRateForHierarchies
