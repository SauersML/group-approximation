# The fifteen problems of Borcherds's "Problems in moonshine"

R. E. Borcherds wrote [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf) about the year 2000, after a talk at the International Congress of Chinese Mathematicians. It is a list of what was not known. This table says what has happened since. Status looked up on 17 December 2026; each page has the sources and says what was read.

| | Question | Status | Page (in `research/`) |
|---|---|---|---|
| 1 | A natural construction of the monster vertex algebra, in one piece | open; the "naive question" at its end has the answer no for conformal vertex algebras (`monster-lorentz-vertex-algebra-not-lattice`); a presentation by generators and relations is known (`moonshine-module-presented-by-griess-algebra`) | `moonshine-problem-1-one-piece` |
| 2 | A self-dual integral form of it | **yes**, Carnahan (2017, published 2019) | `moonshine-problem-2-integral-form` |
| 3 | A group scheme over the integers for the monster Lie algebra | open; groups over the complex numbers exist | `moonshine-problem-3-group-over-the-integers` |
| 4 | Norton's generalized moonshine | **proved**, Carnahan, with Carnahan and Miyamoto, and Dong, Li and Mason (1997 to 2016) | `moonshine-problem-4-generalized-moonshine` |
| 5 | The Y-shaped presentation of the monster and moonshine | open | `moonshine-problem-5-y-presentation` |
| 6 | All generalized Kac-Moody algebras with automorphic denominators | partly; singular weight on lattices `2U + L` is complete, Sun, Wang and Williams (2026) | `moonshine-problem-6-algebras-with-automorphic-products` |
| 7 | All interesting hyperbolic reflection groups | partly; finiteness (2006), rank 3 complete, Allcock (2010) | `moonshine-problem-7-hyperbolic-reflection-groups` |
| 8 | Natural constructions of these algebras | partly; ten by Möller (2021), others; eight types without any | `moonshine-problem-8-natural-constructions` |
| 9 | Moonshine for the six groups outside the monster | partly; `Ru`, `O'N` and with it `J1`; nothing for `J3`, `J4`, `Ly`; at central charge 24 no for all but `J3` (`six-sporadic-groups-central-charge-24`) | `moonshine-problem-9-the-six-other-groups` |
| 10 | McKay's observation on `E8`, `E7`, `E6` | partly; matched inside vertex algebras, without one reason for all | `moonshine-problem-10-mckay-e8` |
| 11 | The monster and K3 surfaces | partly; the mirror maps are explained for certain families, Doran (1998) | `moonshine-problem-11-k3-mirror-maps` |
| 12 | A 24-dimensional spin manifold with `Â(M) = 1`, `Â(M; T) = 0` and an action of the monster | **no**, Gettig (November 2026, preprint); in dimensions 48 and 72 no under a condition at the prime 7 (`monster-manifold-dims-24-48-72`) | `moonshine-problem-12-monster-manifold` |
| 13 | Complex hyperbolic reflection groups | partly; Allcock's conjecture up to one alternative, Allcock and Basak (2025) | `moonshine-problem-13-complex-hyperbolic` |
| 14 | A moduli space for the lattice `II_{2,26}` | open | `moonshine-problem-14-moduli-space-of-ii-2-26` |
| 15 | `L`-functions for modular forms with poles at cusps | **yes** in the main, Bringmann, Fricke and Kent (2014), Diamantis, Lee, Raji and Rolen (2021) | `moonshine-problem-15-l-functions` |

## Three questions next to the list

| Question | Status | Page (in `research/`) |
|---|---|---|
| A mass formula for all holomorphic vertex algebras of central charge 24, in which the monster counts | open; known inside each genus, Moriwaki (2020), Möller and Rayhaun (2024) | `mass-formula-holomorphic-vertex-algebras-c24` |
| What takes the place of the Weyl vector for even unimodular Lorentzian lattices beyond rank 26 | open | `what-replaces-the-weyl-vector-beyond-rank-26` |
| Is the number of groups of order `p^n` tame (Higman, 1960) or does it contain the arithmetic of arbitrary varieties? | open; tame for `n ≤ 7` | `number-of-p-groups-tame-or-arithmetic` |

**How to read "open".** Several questions are vague on purpose ("find a natural construction", "explain"). For those the page gives a precise statement that would count as an answer, and says that the wording is ours. A search that finds nothing is not a proof that nothing exists.
