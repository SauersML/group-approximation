---
rg: 2
id: efficient-markov-couplings-in-every-triangle
kind: claim
root: true
title: "In every triangle there is one Markovian rule by which two reflected Brownian motions meet at the exact rate of the spectral gap, from any two starting points"
---

**Proved** (17 December 2026): `efficient-markov-couplings-in-every-triangle-proof`. Two readers who did not write it went through the proof, by hand and independently of each other, and found no error. It strengthens `efficient-couplings-in-every-triangle-from-all-points`: there the coupling uses a hidden third point and a memory; here the pair of points alone is a Markov process. **For every rate below `m`, and for triangles with an angle of at least 90 degrees and isosceles triangles, this was proved before by Yitzchak Shmalo** (8 December 2026, see below), and one step of the proof is Shmalo's. What this page adds are acute triangles with three different angles, and the exact rate `m` from all starting points. In triangles with an angle of at least 90 degrees Shmalo has the exact rate too for points that are already in order. From all starting points Shmalo's proofs lose only a power of `t`: they give `C (1+t)² exp(-mt)` in isosceles triangles (said there in the proof on nearly isosceles ones) and `C (1+t) exp(-mt)` in triangles with an angle of at least 90 degrees (if one combines two lemmas; this line is not written there). So for these triangles this page only removes the factor in front. There is no computer check.

## In plain words

Two particles move at random in a triangular room and bounce off the walls. We want a rule that makes them meet as fast as possible, without looking into the future. The rule may use only the present positions of the two particles: no memory, and no hidden helper. The answer is that such a rule exists in every triangle, and that it reaches the best possible exponential rate, from any two starting points.

## Precise statement

Let `D` be a closed triangle and `m > 0` the smallest positive eigenvalue of `-Δ/2` on `D` with Neumann boundary conditions. A *co-adapted coupling* is a pair `(X, Y)` of processes adapted to one filtration, each of them a normally reflected Brownian motion in `D` with respect to that filtration. Let `τ` be the first time with `X = Y`. **Theorem.** *There are a constant `C` and a co-adapted coupling, given for all starting pairs, such that `(X, Y)` is a time-homogeneous strong Markov process and `P(τ > t) ≤ C exp(-mt)` for all `t ≥ 0` and all starting pairs.*

This is the notion of Burdzy and Kendall (2000), who ask, after their Theorem 3.7, whether there are no efficient Markovian couplings in generic acute triangles.

**What is not claimed.** In acute triangles the rule is not explicit: inside the ordered region it is found by a selection argument. In triangles with an angle of at least 90 degrees it is explicit: independent motions until the points are in order, then the mirror coupling. This is Shmalo's recipe, with a larger set of ordered pairs.

## The idea

1. **Outside the ordered region, let the points move independently.** The earlier proof has a closed set `K` of ordered pairs in which one can stay until the meeting. If both points are at the same distance from the corner `R` with a largest angle, the pair is in `K` or in its mirror image `K'`, where the points are exchanged. So the region outside splits into two parts that are exchanged when the points are exchanged.
2. **This forces a fast exit.** A function on one part, minus its copy on the other part, has mean zero. So its energy is at least that of the spectral gap, and the exit rate is at least `m` (Shmalo's argument). It is larger than `m`, because otherwise an eigenfunction would vanish on the whole set `K`, which has inner points. This strict inequality is the addition; without it a factor `1+t` would remain.
3. **Inside the ordered region, select.** Among all couplings that stay in `K`, take those that minimize a suitable cost, and then go on minimizing until one law is left for each pair. What is left is a Markov process. The exact rate survives, because the order argument of the earlier proof works for every coupling that stays in `K`.

## What is known

- **Right, obtuse and isosceles triangles, all starting pairs, every rate below `m`, with a Markov pair: yes.** Yitzchak Shmalo, *Efficient Markovian couplings of reflected Brownian motion in right and isosceles triangles*, https://doi.org/10.5281/zenodo.24958425. Three of the five open problems at the end of the paper are answered: whether acute triangles with three different angles have efficient co-adapted couplings (already by `efficient-couplings-in-every-triangle-from-all-points`); whether the best rate near an isosceles triangle is off by at most a constant times the distance to it (it is, since the best rate is now the spectral gap of the triangle itself, and Shmalo shows that this changes at most linearly); and whether triangles close to an isosceles one have a time-homogeneous Markovian coupling that is efficient from all starting pairs. It states that its proofs were produced by AI systems. We read it, but have not refereed it.
- **Obtuse triangles, some starting pairs; and the mirror coupling fails in acute triangles with three different angles:** Burdzy and Kendall, *Efficient Markovian couplings: examples and counterexamples*, Ann. Appl. Probab. 10 (2000), 362-409, Theorem 3.7.

The searches for earlier answers are described on `efficient-couplings-in-every-triangle-from-all-points`. On 17 December 2026 an AI agent that did not take part in the proof searched for this statement and read the main parts of Shmalo's source. It searched the web (two searches), the DataCite records (five), arXiv and MathOverflow, and found no earlier proof for acute triangles with three different angles. On arXiv it went through the titles of 19 papers on couplings of reflected Brownian motions, of the 91 papers by Burdzy, and of the results of three narrower searches (43, 46 and 11); of one broad search with 287 results it saw only the newest 60. On MathOverflow it made five short searches, with 2, 2, 4, 4 and 0 hits. On both sites it judged by the titles, so an answer under a title that does not show it would have been missed. Not searched: MathSciNet and Zenodo's own search. This cannot exclude an earlier proof.

## Attempts

1. **Rate `m - ε` by selection alone.** Minimize the expected value of `exp(lt)` summed over the time before the meeting, with `l < m`. This gives a Markov pair for every rate below `m`. *Where it stopped:* at `l = m` the cost is infinite.
2. **With a hidden third point.** As long as neither of the two points has met the third one, a certain martingale loses a fixed share per unit of time, so the pair comes into order faster than `exp(-mt)`. We wrote this out in two ways, one of them for acute triangles only. A second reader found no error in the other one, which covers every triangle. *Why it was dropped:* it needs a long steering argument and, for isosceles triangles with an angle below 60 degrees at the apex, the theorem of Siudeja (Math. Z. 280 (2015), 783-806) that the second Neumann eigenvalue is simple for all non-equilateral triangles. The independent motions do the same in a few lines.
3. **Independent motions, then selection.** This is the proof named at the top.
