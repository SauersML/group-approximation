import Mathlib

/-!
# Prime spaces: holes with addresses

Some infinite groups behave like prime numbers among products: such a group is a coarse retract of a
product only if it is one of a factor, products of such groups have only one factorization up to
quasi-isometry, and such a group can be cancelled.  The reason are *holes with addresses*: for every
scale `s` there is a cycle of dimension `k`, of a fixed scale `s₀`, that cannot be filled at the
scale `s`, together with a counter that sees it, but sees no cycle of bounded size elsewhere.

This file contains the definitions and the statements, as propositions.  It proves nothing.  The
proofs are in the other files of this folder; the source is the page
`research/holes-with-addresses-make-a-group-prime.md`.

* **Coarse maps.** `CoarseLip`, `Close`, `IsQuasiIsometry`, `CoarseRetract`, `CoarselyConnected`,
  `UnboundedSpace`.
* **Chains.** A simplex of dimension `j` is a list of `j + 1` points, repetitions allowed.
  `Chain R X` is the free `R`-module on all lists, and `bd` is the usual boundary.  The empty list
  is the one simplex of dimension `-1`, so this is the augmented complex.  `rips R X s n` are the
  chains of lists of length `n` whose points have pairwise distances at most `s`; `cycles R X s k`
  and `bounds R X s k` are the cycles and the boundaries of dimension `k` in the Rips complex at
  scale `s`.
* **Finiteness.** `CoarselyAcyclic R X k`: cycles of dimension less than `k` can be filled at a
  larger scale that depends only on the scale of the cycle.  For a finitely generated group this is
  type `FP_k` over `R`, by Brown's criterion.  This is not used here; it is our definition.
* **Addresses.** `IsAddress` and `HasAddresses`, for metric spaces, and `GroupHasAddresses` for
  groups with a left invariant metric, where it is enough to look at the point `1`.
* **Statements.** `OnePersonDecides`, `EuclidsLemma`, `UniqueFactorization`, `Cancels`.

Products have the maximum metric, as in Mathlib.  It is equivalent to the sum of the metrics.

**Not in this file.**  The core (Lemma 3 of the proof) and invariance under quasi-isometries are in
`Core.lean`, part 5 of the page (the centre) is in `Groups.lean`, part 6 (addresses from the top
dimension) in `TopDimension.lean`, part 7 (lamplighter groups) in `Lamps.lean`, and part 8
(addresses from pieces) in `Pieces.lean`.

**Earlier work.**  For lamplighter groups over `ℤ`, the central argument, and the cancellation of a
factor `ℤ ^ k` beside such a group, are due to Z. He, *Euclidean cancellation and cardinality
rigidity for stabilised lamplighters*, 2026, doi:10.5281/zenodo.25038293.  See "Known before" on
the page.

No human expert has reviewed this.
-/

universe u v w

namespace GroupApproximation.PrimeGroups

noncomputable section

/-! ## 1. Coarse maps -/

section Maps

variable {S : Type*} {X : Type*} {Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- `f` is coarsely Lipschitz with the constant `L`. -/
def LipBy (L : ℝ) (f : X → Y) : Prop := ∀ x y, dist (f x) (f y) ≤ L * dist x y + L

/-- `f` is coarsely Lipschitz. -/
def CoarseLip (f : X → Y) : Prop := ∃ L : ℝ, LipBy L f

/-- `f` and `g` have bounded distance. -/
def Close (f g : S → Y) : Prop := ∃ C : ℝ, ∀ x, dist (f x) (g x) ≤ C

/-- `f` is coarsely Lipschitz and has a coarsely Lipschitz inverse up to bounded distance.  This is
the same as a quasi-isometry in the usual sense. -/
def IsQuasiIsometry (f : X → Y) : Prop :=
  CoarseLip f ∧ ∃ g : Y → X, CoarseLip g ∧ Close (g ∘ f) id ∧ Close (f ∘ g) id

variable (X Y) in
def QuasiIsometric : Prop := ∃ f : X → Y, IsQuasiIsometry f

variable (X Y) in
/-- `X` is a coarse retract of `Y`. -/
def CoarseRetract : Prop :=
  ∃ (i : X → Y) (r : Y → X), CoarseLip i ∧ CoarseLip r ∧ Close (r ∘ i) id

variable (X) in
/-- Any two points are joined by a path of steps of bounded length. -/
def CoarselyConnected : Prop :=
  ∃ c : ℝ, ∀ x y : X, Relation.ReflTransGen (fun a b ↦ dist a b ≤ c) x y

variable (X) in
/-- There are points at arbitrarily large distances.  For a finitely generated group with a word
metric this means that the group is infinite. -/
def UnboundedSpace : Prop := ∀ c : ℝ, ∃ x y : X, c < dist x y

end Maps

/-! ## 2. Chains -/

section Chains

variable (R : Type u) [CommRing R] (X : Type v)

/-- Formal `R`-linear combinations of lists of points. -/
abbrev Chain : Type (max u v) := List X →₀ R

variable {R X}

/-- A list as a chain. -/
def simplex (l : List X) : Chain R X := Finsupp.single l 1

/-- The cone with top `x`: it puts `x` in front of every list. -/
def cone (x : X) : Chain R X →ₗ[R] Chain R X := Finsupp.lmapDomain R R (List.cons x)

/-- The boundary of a list.  The recursion is `∂(x₀, …, xₙ) = (x₁, …, xₙ) - x₀ * ∂(x₁, …, xₙ)`,
which is the usual alternating sum of the lists with one entry left out. -/
def bdList : List X → Chain R X
  | [] => 0
  | x :: l => simplex l - cone x (bdList l)

/-- The boundary. -/
def bd : Chain R X →ₗ[R] Chain R X := Finsupp.linearCombination R bdList

/-- The points that occur in a chain. -/
def verts (c : Chain R X) : Set X := {x | ∃ l ∈ c.support, x ∈ l}

variable (R X) [PseudoMetricSpace X]

/-- The chains of lists of length `n` whose points have pairwise distances at most `s`. -/
def rips (s : ℝ) (n : ℕ) : Submodule R (Chain R X) :=
  Finsupp.supported R R {l | l.length = n ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ s}

/-- The cycles of dimension `k` at scale `s`.  For `k = 0` the sum of the coefficients is `0`. -/
def cycles (s : ℝ) (k : ℕ) : Submodule R (Chain R X) := rips R X s (k + 1) ⊓ LinearMap.ker bd

/-- The boundaries of dimension `k` at scale `s`. -/
def bounds (s : ℝ) (k : ℕ) : Submodule R (Chain R X) := (rips R X s (k + 2)).map bd

/-- For every scale `s` there is a scale `t` at which all cycles of dimension less than `k` and of
scale `s` are boundaries. -/
def CoarselyAcyclic (k : ℕ) : Prop := ∀ s : ℝ, ∃ t : ℝ, ∀ j < k, cycles R X s j ≤ bounds R X t j

end Chains

/-! ## 3. Addresses -/

section Addresses

variable {R : Type u} [CommRing R] {X : Type v} [PseudoMetricSpace X]

/-- The counter `φ` on the cycles of dimension `k` at scale `s` is an *address* near the point `g`,
with the bounds `D`: it is `0` on boundaries, and it is `0` on every cycle whose points have
pairwise distances at most `r` and are all farther than `D r` from `g`. -/
structure IsAddress {s : ℝ} {k : ℕ} {A : Type*} [AddCommGroup A] (φ : cycles R X s k →+ A) (g : X)
    (D : ℝ → ℝ) : Prop where
  boundary : ∀ w : cycles R X s k, (w : Chain R X) ∈ bounds R X s k → φ w = 0
  elsewhere : ∀ (r : ℝ) (w : cycles R X s k),
    (∀ x ∈ verts (w : Chain R X), ∀ y ∈ verts (w : Chain R X), dist x y ≤ r) →
      (∀ x ∈ verts (w : Chain R X), D r < dist x g) → φ w = 0

variable (R X)

/-- **The holes of `X` have addresses**, in dimension `k ≥ 1` and over `R`.  Cycles of smaller
dimension can be filled, and there is a scale `s₀` such that for every larger scale `s` there are
bounds `ρ` and `D` with this property: for every point `g` there are an address near `g` at scale
`s`, and a cycle of scale `s₀` within distance `ρ` of `g`, on which the address is not `0`.

The bounds do not depend on `g`.  The values of the counter may lie in any abelian group; the
universe is large enough for all quotients of the group of cycles. -/
def HasAddresses (k : ℕ) : Prop :=
  1 ≤ k ∧ Nonempty X ∧ CoarselyAcyclic R X k ∧ ∃ s₀ : ℝ, ∀ s ≥ s₀, ∃ (ρ : ℝ) (D : ℝ → ℝ), ∀ g : X,
    ∃ (A : Type (max u v)) (_ : AddCommGroup A) (φ : cycles R X s k →+ A) (z : cycles R X s k),
      IsAddress φ g D ∧ (z : Chain R X) ∈ cycles R X s₀ k ∧
        (∀ x ∈ verts (z : Chain R X), dist x g ≤ ρ) ∧ φ z ≠ 0

/-- The same for a group with a left invariant metric, only at the point `1`. -/
def GroupHasAddresses (G : Type v) [Group G] [PseudoMetricSpace G] (k : ℕ) : Prop :=
  1 ≤ k ∧ CoarselyAcyclic R G k ∧ ∃ s₀ : ℝ, ∀ s ≥ s₀,
    ∃ (A : Type (max u v)) (_ : AddCommGroup A) (φ : cycles R G s k →+ A) (D : ℝ → ℝ)
      (z : cycles R G s k), IsAddress φ 1 D ∧ (z : Chain R G) ∈ cycles R G s₀ k ∧ φ z ≠ 0

end Addresses

/-! ## 4. The statements

They are proved in this form in `OneDecides.lean`, `Factorization.lean` and `Cancellation.lean`, for
a space `X` with `HasAddresses R X k`, and for `UniqueFactorization` for a finite family of spaces
that have addresses, each with a ring and a dimension of its own. -/

section Statements

/-- **One person decides.**  Every rule that computes a point of `X` from the places of `n` people,
such that a small change of the places changes the result only a little, and such that the result is
near `x` if all are at `x`, is close to the place of one of them. -/
def OnePersonDecides (X : Type v) [PseudoMetricSpace X] : Prop :=
  ∀ (n : ℕ) (m : (Fin n → X) → X), CoarseLip m → Close (fun x ↦ m fun _ ↦ x) id →
    ∃ i, Close m fun x ↦ x i

/-- **Euclid's lemma.**  If `X` is a coarse retract of a product of two metric spaces, then it is
one of a factor. -/
def EuclidsLemma (X : Type v) [PseudoMetricSpace X] : Prop :=
  ∀ (Y Z : Type w) [PseudoMetricSpace Y] [PseudoMetricSpace Z],
    CoarseRetract X (Y × Z) → CoarseRetract X Y ∨ CoarseRetract X Z

/-- **Unique factorization.**  Every quasi-isometry `F` from a finite product of unbounded coarsely
connected spaces `P l` to the product of the `X j` is close to a product of quasi-isometries: there
is a map `σ` onto the set of the indices `l`, and `F` is close to a map whose coordinate `j` depends
only on the coordinate `σ j`, such that for each `l` these coordinates together are a quasi-isometry
from `P l` to the product of the `X j` with `σ j = l`. -/
def UniqueFactorization {n : ℕ} (X : Fin n → Type v) [∀ j, PseudoMetricSpace (X j)] : Prop :=
  ∀ (m : ℕ) (P : Fin m → Type w) [∀ l, PseudoMetricSpace (P l)],
    (∀ l, CoarselyConnected (P l)) → (∀ l, UnboundedSpace (P l)) →
      ∀ F : (∀ l, P l) → ∀ j, X j, IsQuasiIsometry F →
        ∃ σ : Fin n → Fin m, Function.Surjective σ ∧ ∃ f : ∀ j, P (σ j) → X j,
          Close F (fun p j ↦ f j (p (σ j))) ∧
            ∀ l, IsQuasiIsometry fun (x : P l) (j : {j // σ j = l}) ↦
              f j.1 (cast (congrArg P j.2.symm) x)

/-- **Cancellation.** -/
def Cancels (X : Type v) [PseudoMetricSpace X] : Prop :=
  ∀ (Y Z : Type w) [PseudoMetricSpace Y] [PseudoMetricSpace Z], Nonempty Y → Nonempty Z →
    CoarselyConnected Y → CoarselyConnected Z →
      QuasiIsometric (X × Y) (X × Z) → QuasiIsometric Y Z

end Statements

end

end GroupApproximation.PrimeGroups
