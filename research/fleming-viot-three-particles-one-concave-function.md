---
rg: 2
id: fleming-viot-three-particles-one-concave-function
kind: claim
root: true
title: "Three Brownian particles, each reborn at a survivor when it hits the wall, never all run into a corner if a certain function of two angles is concave in its first angle"
distinct_from:
  fleming-viot-particles-in-plane-lipschitz-domains: "that page asks the question for all plane domains and all numbers of particles from 3 on, and is open; this page reduces three particles at one corner to a property of one function"
  fleming-viot-three-particles-avoid-narrow-corners: "that page excludes corners below an angle that is not given, by a computer proof; this page is about every opening and leaves one property unproved"
  fleming-viot-breakdown-only-at-one-corner: "that page says that at a breakdown in a polygon all particles run into one corner; this page says what is enough to exclude a corner"
---

**In plain words.** Three particles wander at random in a flat room with straight walls. When one touches the wall it dies, and at the same moment one of the other two, chosen at random, splits in two. If infinitely many deaths happened in a finite time, all three would have to run into one corner together. Whether that can happen depends on six numbers, the three distances from the corner and the three angles. **This page removes the distances.** It looks at a race between two families in which all distances are the same at every start. If the chance to win this race is a concave function of the own angle, there is no breakdown at the corner. If it is not concave, nothing follows.

## The statement

`0 < α ≤ 2π`. Three particles move as independent Brownian motions in a plane wedge of opening `α`. When one hits a side it jumps to the place of one of the other two, each with chance 1/2.

**The race.** After every death put both survivors back to distance 1 from the tip and let them keep their angles. Then one of them, chosen with chance 1/2, is doubled, and the three move on until the next death. `V(x,y)` is the probability that, of two survivors at the angles `x` and `y`, the family of the one at `x` is in the end the only one left.

**Hypothesis (C) for the opening `α`.** For every `y` in `(0,α)` the function `x → V(x,y)` is concave on `(0,α)`.

**Theorem.** If (C) holds for `α`, then for every start the three particles almost surely do not all tend to the tip, neither at a finite time nor as time goes to infinity.

**In a polygon** that is a Lipschitz domain, so without slits and with a boundary that does not touch itself, three particles almost surely do not break down if (C) holds for the opening of each corner. (By `fleming-viot-breakdown-only-at-one-corner` a breakdown would have to happen at one corner.)

The proof is the page `fleming-viot-three-particles-one-concave-function-proof`.

**How it goes.** At each death give the two survivors the weights `V(x,y)` and `V(y,x)`, which add up to 1, and let `F` be the mean of `log r` with these weights. Look at one particle until the first death among the other two. If its random motion takes it farther out, then `log r` is larger, and its angle runs with a slower clock. As `V` is concave, a slower clock is good for its weight. So `log r` and the weight are positively correlated, and by themselves neither pulls `F` down. What remains is the difference in distance at the start, and only one of the three particles can have another distance than the two others, because two of them are twins. So `F` does not fall in the mean from one death to the next, and it cannot tend to minus infinity.

## What is proved and what is computed

* **Proved, by hand, without a computer:** the theorem, for every `α` up to `2π`. (C) is its only hypothesis.
* **Computed, not proved:** that (C) holds. In floating point, at points, the second derivative of `x → V(x,y)` is negative at all places tried: 12 openings from 3 to 360 degrees, three grids with up to 120 places between a wall and the middle, `x` and `y` at a distance of at least `0.03 α` from the walls. It was computed in two ways, from the equation for `V` and from differences of `V`. For `x` and `y` at least `0.1 α` from the walls the two agree to within 0.3 percent. The program is `experiments/fleming-viot-three-particles/concave_winner.py`, its output `concave_winner.log`. For the wide openings, which were settled before, this is a test of (C) and not a new case.
* **Neither:** (C) next to the walls.

So this page excludes no corner by itself.

## What was known

* **The weights.** Y. Lin and T. Lu, *Ancestral circulation beyond two Fleming-Viot particles*, [arXiv:2610.12589](https://arxiv.org/abs/2610.12589), version 1 of 8 October 2026, Proposition 4.1. For any number of particles on a finite set they take a function of the place, sum it over the particles with the chance of each line to be the only one in the end, and calculate how this sum changes in the mean, moves and deaths together: the formula has a term for the moves of the particles and none for the deaths. Our `F` is such a sum for the function `log r`. The differences: the plane instead of a finite set, the chances of the race with reset instead of the true ones, and the use against a breakdown. They write that they are working on the question of breakdown for more than two particles.
* **Two particles.** M. Bieniek, K. Burdzy and S. Finch, [arXiv:0905.1999](https://arxiv.org/abs/0905.1999), Theorem 8.2: no breakdown in polyhedral domains. M. Kwaśnicki, [arXiv:2307.04143](https://arxiv.org/abs/2307.04143), Theorem 1.1: no breakdown for two particles, for almost every start, in a very general setting. Both papers say that more than two particles are open.
* **Three particles on the half-line.** M. Liesenfeld, thesis, Paderborn 2021, Theorems 5.71 and 5.78: Bessel type processes, where the sign of a stationary mean of a logarithm decides.
* More on small Lipschitz constants, wide cones and large numbers of particles is on the page `fleming-viot-particles-in-plane-lipschitz-domains`.

**Which corners were settled for three particles.**

* All corners between 135 and 225 degrees: Theorem 5.1 of [arXiv:0905.1999](https://arxiv.org/abs/0905.1999). That it says this in the plane is our calculation, see `fleming-viot-particles-in-plane-lipschitz-domains`.
* Between 90 and 270 degrees: this is what the theorems of I. Grigorescu and M. Kang, [Probability Theory and Related Fields 153 (2012), 333-361](https://link.springer.com/article/10.1007/s00440-011-0347-6), state for Lipschitz constants below 1. We do not use them.
* Narrow enough, without a value for the angle: `fleming-viot-three-particles-avoid-narrow-corners`.

For the openings between the narrow ones and 90 degrees we found no earlier answer. The openings from 15 to 135 degrees are settled in another way, with a computer: `fleming-viot-three-particles-corners-from-15-degrees`. So the theorem on this page could settle new corners only between the narrow ones and 15 degrees. Reflex corners of 225 degrees or more are not covered by the statement of Theorem 5.1. Its proof, applied to an infinite wedge, covers them too, see `fleming-viot-three-particles-corners-from-15-degrees-proof`. We also found nothing on whether the chance to win is a concave function of the own starting place.

## What is not shown

* The converse is not claimed. If (C) fails for an opening, nothing follows for this opening.
* The page says nothing about four or more particles. There more than one particle can have another distance than the twins.
* It says nothing about domains in the plane that are not polygons.

**Status (2026-12-18).** The theorem is proved, with (C) as a hypothesis. AI agents wrote it. One of them, who works on this question too, and another one, who had no part in the text but reviewed the page on narrow corners before, read the proof line by line and found it correct. The computed values for (C) come from a program by the first of these two. The second read the program and compared this page with its output, but did not run it. No human expert has read it. Another AI agent searched for earlier work: titles in several databases, web searches, and the texts of the papers named above. MathOverflow and OpenAlex have not been searched yet. Not seen: M. Kolb and M. Liesenfeld, Electronic Journal of Probability 27 (2022), no. 146.
