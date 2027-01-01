/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Lattice
public import Mathlib.Algebra.BigOperators.Field

/-!
# Order gives every added reversible move a sign: statements

A growth rule moves a height function `h`.  Let `X` be the set of height functions; `h` has the weight
`ν h`, which may be zero, and integrals are sums over `X`.  A rule is given by
its generator, a linear map `R` on the functions on `X`.  Let `a` be a reference function, for heights
the indicator of `h(0) ≥ 0`.  For functions `F, G` that differ from `a` by something summable, put

  `J(R) = ∑ h, ν h * (F h * (e^(T R) G) h - a h)`.

The series converges absolutely (`Statement.summable`).  If operators `A i` are added to the rule at
rates `r i`, then `J` is differentiable in all rates together, and the partial derivatives are given by
Duhamel's formula (`Statement.duhamel`).  If `A i` replaces the height function by a uniform one in a
finite class that is closed under minimum and maximum, then the partial derivative is minus an integral
of covariances (`Statement.windows`).  For increasing functions these are not negative, by the
inequality of Fortuin, Kasteleyn and Ginibre, so `J` falls when such moves are added
(`Statement.sign`, `Statement.antitone`).

All of this is written for finitely many times at once: `chain R [(F, T)] G` is `F * e^(T R) G`, and
`chain R [(F, t₁), (G₁, t₂)] G₂` is `F * e^(t₁ R) (G₁ * e^(t₂ R) G₂)`.

`X` is any type, or any distributive lattice where order plays a role.
-/

@[expose] public section

set_option autoImplicit false

open scoped Nat

namespace FiniteRangeExclusion.Growth.Sign

variable {X : Type*}

/-- Linear maps on the real functions on `X`. -/
abbrev Op (X : Type*) := Module.End ℝ (X → ℝ)

/-- `f` is a bounded function. -/
def Bdd (f : X → ℝ) : Prop := ∃ M, ∀ h, |f h| ≤ M

/-- The function `e^(t R) f`, as a power series in `t`, value by value. -/
noncomputable def flow (R : Op X) (t : ℝ) (f : X → ℝ) (h : X) : ℝ :=
  ∑' n : ℕ, t ^ n / n ! * (R ^ n) f h

/-- `A` acts on summable functions, `A'` on bounded ones, both with a finite norm, and they are
adjoint to each other for the weights `ν`. -/
structure Dual (ν : X → ℝ) (A A' : Op X) : Prop where
  sum : ∃ C, ∀ f, (Summable fun h => ν h * f h) →
    (Summable fun h => ν h * A f h) ∧ ∑' h, |ν h * A f h| ≤ C * ∑' h, |ν h * f h|
  bdd : ∃ C, ∀ g M, (∀ h, |g h| ≤ M) → ∀ h, |A' g h| ≤ C * M
  pairing : ∀ f g, (Summable fun h => ν h * f h) → Bdd g →
    ∑' h, ν h * (g h * A f h) = ∑' h, ν h * (A' g h * f h)

/-- A bounded function that is near `1` where `a` is not `0`, up to something summable. -/
def Factor (ν a H : X → ℝ) : Prop := Bdd H ∧ Summable fun h => ν h * ((H h - 1) * a h)

/-- `F * e^(t₁ R) (G₁ * e^(t₂ R) (G₂ * ...))`: the mean of a product of functions, each at its own
time, for the process with generator `R` that starts from `h`. -/
noncomputable def chain (R : Op X) : List ((X → ℝ) × ℝ) → (X → ℝ) → X → ℝ
  | [], G => G
  | (H, t) :: l, G => H * flow R t (chain R l G)

/-- The quantity `J`. For one time it is
`J ν a R [(F, T)] G = ∑ h, ν h * (F h * (e^(T R) G) h - a h)`. -/
noncomputable def J (ν a : X → ℝ) (R : Op X) (l : List ((X → ℝ) × ℝ)) (G : X → ℝ) : ℝ :=
  ∑' h, ν h * (chain R l G h - a h)

/-- Duhamel's formula: for each interval of time, the integral over `s` of the sum of `(P' F) * A (P G)`.
The function `B` collects what lies before the interval and is moved by the adjoint rule `R'`; `chain`
collects what lies after it and is moved by `R`. -/
noncomputable def response (ν : X → ℝ) (R R' A : Op X) :
    (X → ℝ) → List ((X → ℝ) × ℝ) → (X → ℝ) → ℝ
  | _, [], _ => 0
  | B, (H, t) :: l, G =>
      (∫ s in (0 : ℝ)..t,
        ∑' h, ν h * (flow R' (t - s) (B * H) h * A (flow R s (chain R l G)) h)) +
        response ν R R' A (flow R' t (B * H)) l G

/-- The semigroup of `R` keeps bounds, order and signs. -/
structure KeepsOrder [Preorder X] (R : Op X) : Prop where
  bdd : ∀ t, 0 ≤ t → ∀ G, Bdd G → Bdd (flow R t G)
  mono : ∀ t, 0 ≤ t → ∀ G, Bdd G → Monotone G → Monotone (flow R t G)
  nonneg : ∀ t, 0 ≤ t → ∀ G, Bdd G → (∀ h, 0 ≤ G h) → ∀ h, 0 ≤ flow R t G h

/-- A partition of a lattice into finite classes that are closed under minimum and maximum. For heights:
the paths that agree with `h` outside a window; or `h` and `h` with one site flipped. -/
structure Classes (X : Type*) [Lattice X] where
  cls : X → Finset X
  self_mem : ∀ h, h ∈ cls h
  eq_of_mem : ∀ h g, g ∈ cls h → cls g = cls h
  inf_mem : ∀ h g g', g ∈ cls h → g' ∈ cls h → g ⊓ g' ∈ cls h
  sup_mem : ∀ h g g', g ∈ cls h → g' ∈ cls h → g ⊔ g' ∈ cls h

namespace Classes

variable [Lattice X] (W : Classes X)

/-- The weights are constant on every class. -/
def Fits (ν : X → ℝ) : Prop := ∀ h, ∀ g ∈ W.cls h, ν g = ν h

/-- The uniform mean over the class of `h`. -/
noncomputable def avg (G : X → ℝ) (h : X) : ℝ := (∑ g ∈ W.cls h, G g) / (W.cls h).card

/-- The covariance under the uniform law in the class of `h`. -/
noncomputable def cov (F G : X → ℝ) (h : X) : ℝ :=
  W.avg (fun g => F g * G g) h - W.avg F h * W.avg G h

/-- The generator of the move: at rate one, take a uniform element of the class. -/
noncomputable def move : Op X where
  toFun G h := W.avg G h - G h
  map_add' F G := by
    funext h
    simp only [avg, Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c G := by
    funext h
    simp only [avg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

end Classes

/-- For each interval of time the integral `∫ ∑ h, ν h * Cov(F_(t-s), G_s)(h) ds` of the covariance in
the classes of `W`; `B`, `chain` and the adjoint rule `R'` are as in `response`. -/
noncomputable def covariance [Lattice X] (ν : X → ℝ) (W : Classes X) (R R' : Op X) :
    (X → ℝ) → List ((X → ℝ) × ℝ) → (X → ℝ) → ℝ
  | _, [], _ => 0
  | B, (H, t) :: l, G =>
      (∫ s in (0 : ℝ)..t,
        ∑' h, ν h * W.cov (flow R' (t - s) (B * H)) (flow R s (chain R l G)) h) +
        covariance ν W R R' (flow R' t (B * H)) l G

namespace Statement

/-- Along the even shifts of one height function the increments of `F` add up to one. Here `f u` is the
value at the shift by `2 u`, and `c` is the first `u` for which the height at `0` is not negative. -/
def telescope : Prop :=
  ∀ (f : ℤ → ℝ) (c : ℤ), Summable (fun u => f u - if c ≤ u then (1 : ℝ) else 0) →
    HasSum (fun u => f (u + 1) - f u) 1

/-- `J` converges absolutely. Order plays no role. -/
def summable : Prop :=
  ∀ (X : Type) (ν a : X → ℝ) (R R' : Op X) (l : List ((X → ℝ) × ℝ)) (G : X → ℝ),
    Dual ν R R' → (Summable fun h => ν h * R a h) → (∀ p ∈ l, Factor ν a p.1) →
    (Summable fun h => ν h * (G h - a h)) → Summable fun h => ν h * (chain R l G h - a h)

/-- Duhamel's formula for `J`, for arbitrary added operators `A i` with adjoints `A' i`. -/
def duhamel : Prop :=
  ∀ (X ι : Type) [Fintype ι] (ν a : X → ℝ) (R R' : Op X) (A A' : ι → Op X)
    (l : List ((X → ℝ) × ℝ)) (G : X → ℝ) (r : ι → ℝ),
    Dual ν R R' → (∀ i, Dual ν (A i) (A' i)) →
    (Summable fun h => ν h * R a h) → (∀ i, Summable fun h => ν h * A i a h) →
    (∀ p ∈ l, Factor ν a p.1) → (Summable fun h => ν h * (G h - a h)) →
    HasFDerivAt (fun r : ι → ℝ => J ν a (R + ∑ i, r i • A i) l G)
      (∑ i, response ν (R + ∑ i, r i • A i) (R' + ∑ i, r i • A' i) (A i) 1 l G •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) r

/-- The inequality of Fortuin, Kasteleyn and Ginibre in a class. -/
def fkg : Prop :=
  ∀ (X : Type) [DistribLattice X] (W : Classes X) (F G : X → ℝ),
    Monotone F → Monotone G → ∀ h, 0 ≤ W.cov F G h

/-- The partial derivative of `J` in the rate of one move is minus the integral of the covariance in its
classes. For the flips at one site the class is a pair, and four times the covariance is the product of
the two differences. -/
def windows : Prop :=
  ∀ (X ι : Type) [DistribLattice X] [Fintype ι] (W : ι → Classes X) (ν a : X → ℝ) (R R' : Op X)
    (l : List ((X → ℝ) × ℝ)) (G : X → ℝ) (r : ι → ℝ),
    (∀ i, (W i).Fits ν) → Dual ν R R' →
    (Summable fun h => ν h * R a h) → (∀ i, Summable fun h => ν h * (W i).move a h) →
    (∀ p ∈ l, Factor ν a p.1) → (Summable fun h => ν h * (G h - a h)) →
    HasFDerivAt (fun r : ι → ℝ => J ν a (R + ∑ i, r i • (W i).move) l G)
      (∑ i, (-covariance ν (W i) (R + ∑ i, r i • (W i).move) (R' + ∑ i, r i • (W i).move) 1 l G) •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) r

/-- The sign: if a rule and its adjoint keep order, the integral of the covariances of increasing
nonnegative functions is not negative. -/
def sign : Prop :=
  ∀ (X : Type) [DistribLattice X] (W : Classes X) (ν : X → ℝ) (R R' : Op X)
    (l : List ((X → ℝ) × ℝ)) (G : X → ℝ),
    (∀ h, 0 ≤ ν h) → KeepsOrder R → KeepsOrder R' →
    (∀ p ∈ l, Bdd p.1 ∧ Monotone p.1 ∧ (∀ h, 0 ≤ p.1 h) ∧ 0 ≤ p.2) →
    Bdd G → Monotone G → (∀ h, 0 ≤ G h) → 0 ≤ covariance ν W R R' 1 l G

/-- `J` falls when moves are added, as long as the rules and their adjoints keep order. `D` is a convex
set of rates where this is so. -/
def antitone : Prop :=
  ∀ (X ι : Type) [DistribLattice X] [Fintype ι] (W : ι → Classes X) (ν a : X → ℝ) (R R' : Op X)
    (l : List ((X → ℝ) × ℝ)) (G : X → ℝ) (D : Set (ι → ℝ)),
    (∀ h, 0 ≤ ν h) → (∀ i, (W i).Fits ν) → Dual ν R R' →
    (Summable fun h => ν h * R a h) → (∀ i, Summable fun h => ν h * (W i).move a h) →
    Convex ℝ D →
    (∀ r ∈ D, KeepsOrder (R + ∑ i, r i • (W i).move) ∧ KeepsOrder (R' + ∑ i, r i • (W i).move)) →
    (∀ p ∈ l, Factor ν a p.1 ∧ Monotone p.1 ∧ (∀ h, 0 ≤ p.1 h) ∧ 0 ≤ p.2) →
    Bdd G → Monotone G → (∀ h, 0 ≤ G h) → (Summable fun h => ν h * (G h - a h)) →
    AntitoneOn (fun r : ι → ℝ => J ν a (R + ∑ i, r i • (W i).move) l G) D

end Statement

end FiniteRangeExclusion.Growth.Sign
