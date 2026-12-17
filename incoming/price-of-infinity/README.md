# The price of sending everything to infinity: the lower bound in Lean

Not built yet, nothing here is a claim.

A random flow on the edges of a Cayley graph can be stationary and still have divergence 1 at every vertex: every vertex sends out one unit more than it receives, and nothing stays anywhere. B. Weiss (*Measurable entire functions*, 1997) found this phenomenon, and B. Tsirelson ([arXiv:0709.1270](https://arxiv.org/abs/0709.1270), 2007) constructed such a flow on `ℤ²`. The files here are about the price: if balls of radius `n` have at most `C n^D` elements, then the flow has an infinite moment of order `1 - 1/D`, and of every larger order, on the edges of at least one generator.

For `ℤ²` this is Tsirelson's Question 1, whether `E √|v| < ∞` is compatible with `div v = 1`. The answer is no, if the condition is asked for all edges.

The written proof, the other half of the theorem (every smaller moment is possible, for free actions) and what was known before are in `research/growth-is-the-price-of-moving-everything-to-infinity.md`. We found no earlier answer to the question; that page says where we looked and where not.

Namespace `GroupApproximation.StationaryFlow`:

- `Statement`: stationary flows, their divergence, and the statements `LowerBound`, `LowerBoundAction` and `TsirelsonQuestionOne`. It proves nothing.
- `Estimates`: what does not speak of groups. A sequence of polynomial growth has small steps, a power `p ≤ 1` of a sum is at most the sum of the powers, and the part of a finite moment above a threshold tends to 0.
- `LowerBound`: `lowerBound` for stationary flows, `lowerBoundAction` for measure-preserving actions. Both follow from `not_integrable`, which needs only that all edges of one generator have the same law.
- `Tsirelson`: `not_tsirelsonQuestionOne`.

The proof takes a ball with a thin sphere and adds up the divergence over it, so the edges at its boundary carry at least as much as the ball has elements. The edges with little traffic carry at most half of that. For the others the power `p = 1 - 1/D` of the sum is at most the sum of the powers, and so the part of the moment above a multiple of `n` stays above a positive constant.

The other half of the theorem is not here. No published theorem is assumed as a hypothesis. No human expert has reviewed this.
