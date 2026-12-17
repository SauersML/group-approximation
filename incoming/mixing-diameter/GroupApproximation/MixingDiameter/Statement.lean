import Mathlib

/-!
# Mixing time and diameter of a transitive graph: the question

D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
second edition (2017), Chapter 26, page 361, Question 8:

> For lazy simple random walk on a transitive graph `G` with vertex degree `Δ`, does there exist a
> universal constant `c` such that the mixing time is at most `c · Δ · diam²(G)`?

This file contains only the definitions that are needed to state the question, as close to the book
as possible, and two statements. In `Main.lean` the first one, `QuestionHasPositiveAnswer`, is
refuted, and the second one, `CayleyGraphsExceed`, is proved.

* `lazyWalk G`: the transition matrix of the lazy simple random walk.
* `stationary G`: its stationary distribution `deg(x) / (2 |E|)`.
* `totalVariation μ ν`: the largest difference of the probabilities of an event.
* `distance G t`: the distance from stationarity at time `t`, for the worst starting point.
* `mixingTime G`: the first time at which this distance is at most `1/4`.
* `QuestionHasPositiveAnswer`: the question, as a statement.
* `CayleyGraphsExceed`: Cayley graphs of degree `4` whose mixing time is larger than any given
  multiple of the square of the diameter.

Nothing is stated here about how fast the mixing time can grow: only that no constant is enough.

K. Jin answered Question 8 with no on 3 December 2026, before this proof, by transitive graphs of
degree `2 ^ r` and diameter at most `5` (*Slow Mixing on Vertex-Transitive Graphs of Bounded
Diameter*, https://github.com/MColbrook/AIM/pull/206). There the degree grows. `CayleyGraphsExceed`
is about the fixed degree `4`. For bounded degree, slides of Y. Peres (*Mixing time and diameter in
random graphs*, 5 October 2009) say that the mixing time is "conjectured to be at most O(diam)^2".

All graphs are finite and connected; the book does not say it here, but the diameter and the
convergence to `π` need it. They have at least two vertices, because the simple random walk is not
defined on a single vertex without edges.
-/

noncomputable section

namespace MixingDiameter

universe u

variable {V : Type u}

/-- A graph is **transitive** if for any two vertices there is an automorphism of the graph that
maps the first one to the second one. -/
def IsTransitive (G : SimpleGraph V) : Prop := ∀ x y : V, ∃ φ : G ≃g G, φ x = y

variable [Fintype V]

open scoped Classical in
/-- The transition matrix of the **simple random walk**: from `x` the walk goes to each neighbour
of `x` with probability `1 / deg(x)`. -/
def simpleWalk (G : SimpleGraph V) : Matrix V V ℝ := fun x y =>
  if G.Adj x y then 1 / (G.degree x : ℝ) else 0

open scoped Classical in
/-- The transition matrix of the **lazy simple random walk**, `(I + P) / 2`: with probability `1/2`
the walk stays where it is, otherwise it makes a step of the simple random walk `P`. -/
def lazyWalk (G : SimpleGraph V) : Matrix V V ℝ := (1 / 2 : ℝ) • (1 + simpleWalk G)

open scoped Classical in
/-- The **stationary distribution** `π(x) = deg(x) / (2 |E|)`. For a transitive graph this is the
uniform distribution. -/
def stationary (G : SimpleGraph V) (x : V) : ℝ :=
  (G.degree x : ℝ) / (2 * (G.edgeFinset.card : ℝ))

/-- The **total variation distance** `max |μ(A) - ν(A)|`, over all events `A`. -/
def totalVariation (μ ν : V → ℝ) : ℝ := ⨆ A : Finset V, |∑ x ∈ A, μ x - ∑ x ∈ A, ν x|

open scoped Classical in
/-- The **distance from stationarity** `d(t) = max ‖P^t(x, ·) - π‖`, over all starting points `x`,
for the lazy walk `P`. -/
def distance (G : SimpleGraph V) (t : ℕ) : ℝ :=
  ⨆ x : V, totalVariation (fun y => (lazyWalk G ^ t) x y) (stationary G)

/-- The **mixing time** `min {t : d(t) ≤ 1/4}`. For a connected graph with at least two vertices
there is such a `t`; this is the theorem `exists_distance_le` in `Walk.lean`. -/
def mixingTime (G : SimpleGraph V) : ℕ := sInf {t : ℕ | distance G t ≤ 1 / 4}

open scoped Classical in
/-- **The question as a statement**: there is one constant `c` such that the mixing time of the lazy
simple random walk is at most `c Δ diam²(G)`, for all finite connected transitive graphs `G` with
vertex degree `Δ` and at least two vertices. -/
def QuestionHasPositiveAnswer : Prop :=
  ∃ c : ℝ, ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V) (Δ : ℕ),
    G.Connected → IsTransitive G → G.IsRegularOfDegree Δ →
      (mixingTime G : ℝ) ≤ c * Δ * (G.diam : ℝ) ^ 2

open scoped Classical in
/-- **The counterexamples**: for every constant `c` there are a finite group and a set `S` of
generators such that the Cayley graph is connected and has degree `4`, and its mixing time is larger
than `c` times the square of its diameter. In Mathlib's `SimpleGraph.mulCayley S` two different
elements `x` and `y` are neighbours if `x * s = y` or `y * s = x` for some `s` in `S`. -/
def CayleyGraphsExceed : Prop :=
  ∀ c : ℝ, ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (S : Set Γ),
    (SimpleGraph.mulCayley S).Connected ∧ (SimpleGraph.mulCayley S).IsRegularOfDegree 4 ∧
      c * ((SimpleGraph.mulCayley S).diam : ℝ) ^ 2 < (mixingTime (SimpleGraph.mulCayley S) : ℝ)

end MixingDiameter
