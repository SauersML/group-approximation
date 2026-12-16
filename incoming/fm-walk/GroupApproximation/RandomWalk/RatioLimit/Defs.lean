import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Subsemigroup.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The strong ratio limit property: the printed question

A. Dor-On, *Toeplitz quotient C*-algebras and ratio limits for random walks*, Doc. Math. 26 (2021),
arXiv:2104.11565v2, Section 1 (p. 2): "In general, it is unknown whether or not aperiodic random
walks automatically satisfy SRLP."

The words used there, as defined in the same paper:

* Definition of a random walk (Section 2): "Let `G` be a countable discrete group, and
  `μ : G → [0,1]` a finitely supported probability measure such that `supp(μ)` generates `G` as a
  semigroup. The stochastic matrix `P` on `G` given by `P_{x,y} = μ(x⁻¹y)` is called the random walk
  on `G` induced by `μ`."
* Section 1: "we denote by `P^{(n)}_{x,y} := (P^n)_{x,y}` the `n`-step transition probability from
  `x` to `y`".
* Definition of SRLP (Section 3): "We say that `P` has the strong ratio limit property (SRLP) if for
  all `x, y, z ∈ G` we have that `lim_{m → ∞} P^{(m)}_{x,y} / P^{(m)}_{z,y}` exists."
* Section 2 (p. 5): "We also say that `P` is aperiodic if the greatest common divisor of lengths of
  all cycles in `Gr(P)` is `1`." Here `Gr(P)` is the directed graph on `G` with an edge from `x` to
  `y` whenever `P_{x,y} > 0`. A cycle of length `n` through `x` exists if and only if
  `P^{(n)}_{x,x} > 0`, and all points of a random walk on a group look alike.
-/

open Filter Topology

namespace RatioLimit

variable {G : Type*} [Group G]

/-- `μ` is a finitely supported probability measure on `G` whose support generates `G` as a
semigroup. (Such a group is finitely generated, hence countable.) -/
structure IsStepLaw (μ : G → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ μ g
  finite_support : (Function.support μ).Finite
  sum_eq_one : ∑ᶠ g, μ g = 1
  generates : Subsemigroup.closure (Function.support μ) = ⊤

/-- The random walk induced by `μ`: the stochastic matrix `P_{x,y} = μ (x⁻¹ y)`. -/
def transition (μ : G → ℝ) (x y : G) : ℝ := μ (x⁻¹ * y)

open Classical in
/-- The `n`-step transition probabilities, that is, the entries of the matrix power `P^n`:
`P^0` is the identity matrix, and `P^(n+1)_{x,y} = ∑_z P^n_{x,z} P_{z,y}`. (If `μ` has finite
support, only finitely many `z` contribute.) -/
noncomputable def stepProb (μ : G → ℝ) : ℕ → G → G → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => ∑ᶠ z, stepProb μ n x z * transition μ z y

/-- The walk is aperiodic: the only common divisor of all times `n ≥ 1` with `P^n_{x,x} > 0`
is `1`. -/
def IsAperiodic (μ : G → ℝ) : Prop :=
  ∀ x : G, ∀ d : ℕ, (∀ n : ℕ, 1 ≤ n → 0 < stepProb μ n x x → d ∣ n) → d = 1

/-- The strong ratio limit property (SRLP): for all `x, y, z` the quotients
`P^m_{x,y} / P^m_{z,y}` converge as `m → ∞`. -/
def StrongRatioLimitProperty (μ : G → ℝ) : Prop :=
  ∀ x y z : G, ∃ L : ℝ, Tendsto (fun m : ℕ => stepProb μ m x y / stepProb μ m z y) atTop (𝓝 L)

end RatioLimit
